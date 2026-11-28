#include <stdio.h>
#include <stdlib.h>
#include <limits.h>
#include <string.h>
#include "process.h"
#include "util.h"


// Lightweight sorting structure.
// Preserve original input order for deterministic tie-breaking.
typedef struct
{
    int art;
    int pri;
    int index;
} RankedProcess;


// Compare processes by arrival time.
static int arrival_compare(const void *a, const void *b)
{
    const RankedProcess *x = a;
    const RankedProcess *y = b;

    if (x->art < y->art)
    {
        return -1;
    }

    if (x->art > y->art)
    {
        return 1;
    }

    // Break ties using original input order.
    return (x->index > y->index) -
           (x->index < y->index);
}


// Compare processes by descending priority.
int my_comparer(const void *a, const void *b)
{
    const RankedProcess *x = a;
    const RankedProcess *y = b;

    if (x->pri > y->pri)
    {
        return -1;
    }

    if (x->pri < y->pri)
    {
        return 1;
    }

    // Equal priorities follow FCFS ordering.
    return arrival_compare(a, b);
}


// Allocate memory with error checking.
static void *allocate(size_t count, size_t size)
{
    void *p = calloc(count, size);

    if (p == NULL)
    {
        perror("calloc");
        exit(EXIT_FAILURE);
    }

    return p;
}


// Create lightweight sorting records instead of
// copying entire process structures.
static RankedProcess *rank_processes(
    ProcessType plist[], int n)
{
    RankedProcess *order = allocate(n, sizeof(*order));

    for (int i = 0; i < n; i++)
    {
        order[i].art = plist[i].art;
        order[i].pri = plist[i].pri;
        order[i].index = i;
    }

    return order;
}


// ====================================================
// FIRST COME FIRST SERVE (FCFS)
// ====================================================

void findWaitingTime(ProcessType plist[], int n)
{
    if (n <= 0)
    {
        return;
    }

    RankedProcess *order = rank_processes(plist, n);

    // Sort by arrival time and original input order.
    qsort(order, n, sizeof(*order), arrival_compare);

    int t = 0;

    for (int i = 0; i < n; i++)
    {
        int k = order[i].index;

        // Zero-burst processes require no CPU time.
        if (plist[k].bt == 0)
        {
            plist[k].wt = 0;
            continue;
        }

        // CPU remains idle until the next arrival.
        if (t < plist[k].art)
        {
            t = plist[k].art;
        }

        // Waiting time = Start time - Arrival time.
        plist[k].wt = t - plist[k].art;

        // Execute the process until completion.
        t += plist[k].bt;
    }

    free(order);
}


// ====================================================
// MIN-HEAP HELPERS FOR SRTF
// ====================================================

// Compare two processes using:
//
// 1. Shortest remaining burst time.
// 2. Earliest arrival time.
// 3. Original input order.
//
// This guarantees deterministic FCFS tie-breaking.
static int earlier(
    int a,
    int b,
    const int remaining[],
    const ProcessType plist[])
{
    if (remaining[a] != remaining[b])
    {
        return remaining[a] < remaining[b];
    }

    if (plist[a].art != plist[b].art)
    {
        return plist[a].art < plist[b].art;
    }

    return a < b;
}


// Insert a process into the min-heap.
// Time complexity: O(log n).
static void push(
    int heap[],
    int *size,
    int k,
    const int remaining[],
    const ProcessType plist[])
{
    int i = (*size)++;

    // Move the inserted process upward until
    // the min-heap property is restored.
    while (i > 0)
    {
        int parent = (i - 1) / 2;

        if (!earlier(
                k,
                heap[parent],
                remaining,
                plist))
        {
            break;
        }

        heap[i] = heap[parent];

        i = parent;
    }

    heap[i] = k;
}


// Remove the process with the shortest remaining time.
// Time complexity: O(log n).
static int pop(
    int heap[],
    int *size,
    const int remaining[],
    const ProcessType plist[])
{
    int result = heap[0];

    (*size)--;

    int last = heap[*size];

    int i = 0;

    // Restore the min-heap property.
    while (i < *size / 2)
    {
        int child = 2 * i + 1;

        // Select the smaller of the two children.
        if (child + 1 < *size &&
            earlier(
                heap[child + 1],
                heap[child],
                remaining,
                plist))
        {
            child++;
        }

        if (!earlier(
                heap[child],
                last,
                remaining,
                plist))
        {
            break;
        }

        heap[i] = heap[child];

        i = child;
    }

    if (*size > 0)
    {
        heap[i] = last;
    }

    return result;
}


// ====================================================
// SHORTEST JOB FIRST (PREEMPTIVE / SRTF)
// ====================================================

// Event-driven SRTF using a min-heap.
//
// Instead of scanning all processes every time unit,
// reconsider the running process only when:
//
// 1. A new process arrives.
// 2. The running process completes.
//
// Time complexity: O(n log n).
void findWaitingTimeSJF(ProcessType plist[], int n)
{
    if (n <= 0)
    {
        return;
    }

    RankedProcess *order = rank_processes(plist, n);

    qsort(order, n, sizeof(*order), arrival_compare);

    int *remaining = allocate(n, sizeof(*remaining));

    int *heap = allocate(n, sizeof(*heap));

    int size = 0;
    int next = 0;
    int t = 0;

    // Initialize remaining burst and waiting times.
    for (int i = 0; i < n; i++)
    {
        remaining[i] = plist[i].bt;

        plist[i].wt = 0;
    }

    // Continue while processes remain in the heap
    // or have not arrived yet.
    while (next < n || size > 0)
    {
        // If the CPU is idle, jump directly
        // to the next arrival time.
        if (size == 0 &&
            next < n &&
            t < order[next].art)
        {
            t = order[next].art;
        }

        // Admit all processes that have arrived.
        while (next < n &&
               order[next].art <= t)
        {
            int k = order[next].index;

            next++;

            // Zero-burst processes do not need scheduling.
            if (remaining[k] > 0)
            {
                push(
                    heap,
                    &size,
                    k,
                    remaining,
                    plist
                );
            }
        }

        // Continue if no process requires CPU time.
        if (size == 0)
        {
            continue;
        }

        // Extract the shortest remaining process.
        int k = pop(
            heap,
            &size,
            remaining,
            plist
        );

        int slice = remaining[k];

        // Execute until completion or the next arrival,
        // whichever occurs first.
        if (next < n)
        {
            int until_arrival = order[next].art - t;

            if (until_arrival < slice)
            {
                slice = until_arrival;
            }
        }

        // Advance the simulation clock.
        t += slice;

        remaining[k] -= slice;

        // Check whether the process has completed.
        if (remaining[k] == 0)
        {
            // Waiting time =
            // Completion time - Arrival time - Burst time.
            plist[k].wt =
                t - plist[k].art - plist[k].bt;
        }
        else
        {
            // The process may be preempted by a newly
            // arrived process with a shorter burst time.
            push(
                heap,
                &size,
                k,
                remaining,
                plist
            );
        }
    }

    free(heap);
    free(remaining);
    free(order);
}


// ====================================================
// ROUND ROBIN READY QUEUE HELPER
// ====================================================

// Admit all newly arrived processes into the FIFO
// ready queue in chronological order.
static void admit(
    ProcessType plist[],
    RankedProcess order[],
    int n,
    int t,
    int *next,
    int queue[],
    int *tail,
    int *count)
{
    while (*next < n &&
           order[*next].art <= t)
    {
        int k = order[*next].index;

        (*next)++;

        // Zero-burst processes require no CPU time.
        if (plist[k].bt == 0)
        {
            continue;
        }

        // Insert the process at the back of the queue.
        queue[*tail] = k;

        *tail = (*tail + 1) % n;

        (*count)++;
    }
}


// ====================================================
// ROUND ROBIN (RR)
// ====================================================

void findWaitingTimeRR(
    ProcessType plist[],
    int n,
    int quantum)
{
    if (n <= 0 || quantum <= 0)
    {
        return;
    }

    RankedProcess *order = rank_processes(plist, n);

    // Admit processes in arrival order.
    qsort(order, n, sizeof(*order), arrival_compare);

    int *remaining = allocate(n, sizeof(*remaining));

    int *queue = allocate(n, sizeof(*queue));

    // Circular FIFO ready queue.
    int head = 0;
    int tail = 0;
    int count = 0;

    // Next process that has not arrived.
    int next = 0;

    int t = 0;

    // Initialize remaining burst times.
    for (int i = 0; i < n; i++)
    {
        remaining[i] = plist[i].bt;

        plist[i].wt = 0;
    }

    // Continue while processes remain waiting
    // or have not arrived.
    while (next < n || count > 0)
    {
        // Advance directly to the next arrival
        // if the ready queue is empty.
        if (count == 0 &&
            next < n &&
            t < order[next].art)
        {
            t = order[next].art;
        }

        // Admit all processes currently available.
        admit(
            plist,
            order,
            n,
            t,
            &next,
            queue,
            &tail,
            &count
        );

        if (count == 0)
        {
            continue;
        }

        // Remove the first process from the queue.
        int k = queue[head];

        head = (head + 1) % n;

        count--;

        // Execute for at most one time quantum.
        int slice;

        if (remaining[k] < quantum)
        {
            slice = remaining[k];
        }
        else
        {
            slice = quantum;
        }

        remaining[k] -= slice;

        t += slice;

        // Admit processes that arrived during
        // the current execution slice.
        //
        // Newly arrived processes enter the queue
        // before the current process is requeued.
        admit(
            plist,
            order,
            n,
            t,
            &next,
            queue,
            &tail,
            &count
        );

        if (remaining[k] == 0)
        {
            // The process has completed.
            plist[k].wt =
                t - plist[k].art - plist[k].bt;
        }
        else
        {
            // Return unfinished process to the
            // back of the FIFO ready queue.
            queue[tail] = k;

            tail = (tail + 1) % n;

            count++;
        }
    }

    free(queue);
    free(remaining);
    free(order);
}


// ====================================================
// TURNAROUND TIME
// ====================================================

void findTurnAroundTime(ProcessType plist[], int n)
{
    for (int i = 0; i < n; i++)
    {
        // Turnaround time = Burst time + Waiting time.
        plist[i].tat = plist[i].bt + plist[i].wt;
    }
}


// ====================================================
// FCFS SIMULATION
// ====================================================

void findavgTimeFCFS(ProcessType plist[], int n)
{
    findWaitingTime(plist, n);

    findTurnAroundTime(plist, n);

    printf("\n*********\nFCFS\n");
}


// ====================================================
// SJF SIMULATION
// ====================================================

void findavgTimeSJF(ProcessType plist[], int n)
{
    findWaitingTimeSJF(plist, n);

    findTurnAroundTime(plist, n);

    printf("\n*********\nSJF\n");
}


// ====================================================
// ROUND ROBIN SIMULATION
// ====================================================

void findavgTimeRR(
    ProcessType plist[],
    int n,
    int quantum)
{
    findWaitingTimeRR(plist, n, quantum);

    findTurnAroundTime(plist, n);

    printf("\n*********\nRR Quantum = %d\n", quantum);
}


// ====================================================
// NON-PREEMPTIVE PRIORITY SCHEDULING
// ====================================================

void findavgTimePriority(ProcessType plist[], int n)
{
    if (n > 0)
    {
        RankedProcess *order = rank_processes(plist, n);

        // Sort lightweight records instead of
        // copying or rearranging entire processes.
        qsort(order, n, sizeof(*order), my_comparer);

        int *done = allocate(n, sizeof(*done));

        int completed = 0;
        int t = 0;

        // Initialize waiting times and completion flags.
        for (int i = 0; i < n; i++)
        {
            plist[i].wt = 0;

            if (plist[i].bt == 0)
            {
                done[i] = 1;

                completed++;
            }
        }

        // Continue until all processes finish.
        while (completed < n)
        {
            int selected = -1;

            int next_arrival = INT_MAX;

            // Records are sorted by descending priority.
            // Select the first available unfinished process.
            for (int i = 0; i < n; i++)
            {
                int k = order[i].index;

                if (done[k])
                {
                    continue;
                }

                // Schedule only processes that have arrived.
                if (plist[k].art <= t)
                {
                    selected = k;

                    break;
                }

                // Track the next future arrival.
                if (plist[k].art < next_arrival)
                {
                    next_arrival = plist[k].art;
                }
            }

            // CPU is idle until another process arrives.
            if (selected == -1)
            {
                t = next_arrival;

                continue;
            }

            // Waiting time = Start time - Arrival time.
            plist[selected].wt =
                t - plist[selected].art;

            // Non-preemptive execution.
            t += plist[selected].bt;

            done[selected] = 1;

            completed++;
        }

        free(done);
        free(order);
    }

    findTurnAroundTime(plist, n);

    printf("\n*********\nPriority\n");
}


// ====================================================
// PRINT SCHEDULING METRICS
// ====================================================

// Print using an optional sorted index array.
// This avoids physically rearranging process structures.
static void print_ordered_metrics(
    ProcessType plist[],
    int n,
    const RankedProcess *order)
{
    long long total_wt = 0;

    long long total_tat = 0;

    printf(
        "\tProcesses\tBurst time\tWaiting time"
        "\tTurn around time\n"
    );

    for (int i = 0; i < n; i++)
    {
        int k;

        // Use sorted order when one is provided.
        if (order != NULL)
        {
            k = order[i].index;
        }
        else
        {
            k = i;
        }

        total_wt += plist[k].wt;

        total_tat += plist[k].tat;

        printf(
            "\t%d\t\t%d\t\t%d\t\t%d\n",
            plist[k].pid,
            plist[k].bt,
            plist[k].wt,
            plist[k].tat
        );
    }

    double avg_wt = 0.0;

    double avg_tat = 0.0;

    // Prevent division by zero.
    if (n > 0)
    {
        avg_wt = (double)total_wt / n;

        avg_tat = (double)total_tat / n;
    }

    printf(
        "\nAverage waiting time = %.2f",
        avg_wt
    );

    printf(
        "\nAverage turn around time = %.2f\n",
        avg_tat
    );
}


// Print processes in their original input order.
void printMetrics(ProcessType plist[], int n)
{
    print_ordered_metrics(plist, n, NULL);
}


// ====================================================
// INITIALIZE PROCESS LIST
// ====================================================

ProcessType *initProc(char *filename, int *n)
{
    FILE *input_file = fopen(filename, "r");

    if (input_file == NULL)
    {
        perror("Error: Invalid filepath");

        exit(EXIT_FAILURE);
    }

    ProcessType *plist = parse_file(input_file, n);

    fclose(input_file);

    // Validate that the input contains processes.
    if (plist == NULL || *n <= 0)
    {
        fprintf(
            stderr,
            "Error: No processes found.\n"
        );

        free(plist);

        exit(EXIT_FAILURE);
    }

    long long total_burst = 0;

    int latest_arrival = 0;

    // Validate input and calculate an upper bound
    // on simulation time.
    for (int i = 0; i < *n; i++)
    {
        // Negative burst and arrival times are invalid.
        if (plist[i].bt < 0 || plist[i].art < 0)
        {
            fprintf(
                stderr,
                "Error: Negative burst or arrival time.\n"
            );

            free(plist);

            exit(EXIT_FAILURE);
        }

        total_burst += plist[i].bt;

        if (plist[i].art > latest_arrival)
        {
            latest_arrival = plist[i].art;
        }
    }

    // Protect the simulation clock and timing
    // calculations from integer overflow.
    if (total_burst + latest_arrival > INT_MAX)
    {
        fprintf(
            stderr,
            "Error: Simulation time exceeds integer range.\n"
        );

        free(plist);

        exit(EXIT_FAILURE);
    }

    return plist;
}


// ====================================================
// MAIN
// ====================================================

int main(int argc, char *argv[])
{
    // Validate command-line arguments.
    if (argc != 2)
    {
        fprintf(
            stderr,
            "Usage: ./schedsim <input-file-path>\n"
        );

        return EXIT_FAILURE;
    }

    int n = 0;

    int quantum = 2;

    // Parse the input file exactly once.
    ProcessType *original = initProc(argv[1], &n);

    // Allocate one reusable working array.
    ProcessType *work = allocate(n, sizeof(*work));

    size_t bytes = (size_t)n * sizeof(*work);


    // ---------------- FCFS ----------------

    memcpy(work, original, bytes);

    findavgTimeFCFS(work, n);

    printMetrics(work, n);


    // ---------------- SJF -----------------

    memcpy(work, original, bytes);

    findavgTimeSJF(work, n);

    printMetrics(work, n);


    // --------------- Priority -------------

    memcpy(work, original, bytes);

    findavgTimePriority(work, n);

    // Display priority results in descending priority
    // order without copying entire process structures.
    RankedProcess *order = rank_processes(work, n);

    qsort(order, n, sizeof(*order), my_comparer);

    print_ordered_metrics(work, n, order);

    free(order);


    // -------------- Round Robin -----------

    memcpy(work, original, bytes);

    findavgTimeRR(work, n, quantum);

    printMetrics(work, n);


    // Release both process arrays.
    free(work);

    free(original);

    return EXIT_SUCCESS;
}