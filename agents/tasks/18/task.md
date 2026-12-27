# Process scheduler

A computer with one processor runs six processes. Each process first needs the processor for its first burst, then it waits for a disk, and then it needs the processor for its second burst. After the second burst it is finished.

| Process | Arrival | Base priority | First burst | Disk time | Second burst |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 2 | 7 | 4 | 3 |
| 1 | 1 | 1 | 4 | 6 | 5 |
| 2 | 2 | 0 | 2 | 3 | 2 |
| 3 | 3 | 1 | 6 | 2 | 1 |
| 4 | 10 | 0 | 3 | 5 | 4 |
| 5 | 12 | 2 | 2 | 9 | 6 |

Priority 0 is the highest and 2 is the lowest. There is one queue of ready processes for each priority. A process always joins a queue at its end. For each process in a queue, the join time is the time at which it joined this queue.

Time goes in ticks t = 0, 1, 2 and so on. Each tick has these steps in this order:

1. Every process whose arrival time is t, and every process whose disk wait ends at t, joins the queue of its base priority. If there are several, they join in the order of their process numbers.
2. Every process in the queue of priority 1 or 2 whose join time is exactly t - 8 is raised: it leaves its queue and joins the queue of the next higher priority, with the join time t. If there are several, they are raised in the order of their process numbers. A process is raised at most once in one tick.
3. If a process is running and a queue with a higher priority than its current one is not empty, the running process is stopped. It joins the queue of its current priority with the join time t.
4. If no process is running and a queue is not empty, the first process of the highest priority queue that is not empty leaves its queue and starts to run. It may use the processor for at most 3 ticks before step 5 stops it. This is one start.
5. If a process is running, it works for one tick. After this work:
   - If its burst is complete, it stops running. After the first burst, its disk wait ends at t + 1 + its disk time. After the second burst, it is finished, and its finish time is t + 1.
   - If its burst is not complete and it worked for 3 ticks since its last start, it stops running and joins the queue of its current priority with the join time t + 1. This happens before step 1 of the next tick.
   
   If no process is running, this is an idle tick.

The current priority of a process is the priority of the queue it was in last. So a raised process keeps its higher priority until its burst is complete. After the disk wait it has its base priority again.

The simulation ends when all processes are finished. Ticks after that do not count.

Print ten whole numbers, each on its own line:

- Lines 1 to 6: the finish times of the processes 0 to 5.
- Line 7: the number of starts (step 4).
- Line 8: the number of idle ticks.
- Line 9: how often a process was raised (step 2).
- Line 10: how often a running process was stopped in step 3.
