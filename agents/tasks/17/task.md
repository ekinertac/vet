# A small machine with traps

Write a program that simulates this machine and runs the machine program below.

The machine has:

- four registers r0 to r3, all 0 at the start
- 16 memory cells with the addresses 0 to 15, all 0 at the start
- a stack for at most 6 numbers, empty at the start
- a program counter pc, 0 at the start
- a trap handler, which is not set at the start

In each step the machine executes the instruction at pc. After an instruction that does not jump, pc grows by 1. Each executed instruction is one step, also a HALT and an instruction that causes a trap.

| Instruction | Effect |
| --- | --- |
| SET a v | ra = v |
| ADD a b | ra = ra + rb |
| SUB a b | ra = ra - rb |
| MUL a b | ra = ra * rb |
| DIV a b | ra = ra / rb, rounded down. Trap 1 if rb is 0. |
| LOAD a b | ra = the memory cell at address rb. Trap 2 if rb is not 0 to 15. |
| STORE a b | the memory cell at address rb = ra. Trap 2 if rb is not 0 to 15. |
| PUSH a | puts ra on the stack. Trap 3 if the stack is full. |
| POP a | takes the top number from the stack and puts it into ra. Trap 4 if the stack is empty. |
| JMP t | jumps to instruction t |
| CALL t | puts pc + 1 on the stack and jumps to t. Trap 3 if the stack is full. |
| RET | takes the top number from the stack and jumps to it. Trap 4 if the stack is empty. |
| HANDLER t | sets the trap handler to instruction t |
| HALT | stops the machine with reason 0 |

An instruction that causes a trap has no other effect. If a trap handler is set, then r3 becomes the trap number, the handler is no longer set, and the machine jumps to the instruction of the handler. If no trap handler is set, the machine stops, and the reason is the trap number.

If the machine did not stop after 1000 steps, it stops with reason 9.

The machine program. The number before each instruction is its place:

```
 0  SET 0 1
 1  SET 1 0
 2  SET 2 3
 3  SET 3 1
 4  HANDLER 9
 5  STORE 0 1
 6  MUL 0 2
 7  ADD 1 3
 8  JMP 5
 9  SET 1 5
10  LOAD 0 1
11  SET 1 0
12  SET 2 1
13  HANDLER 20
14  CALL 16
15  HALT
16  ADD 1 0
17  SUB 0 2
18  CALL 16
19  RET
20  POP 0
21  ADD 1 0
22  PUSH 3
23  SET 0 0
24  HANDLER 27
25  DIV 1 0
26  HALT
27  ADD 1 3
28  SET 0 7
29  DIV 1 0
30  STORE 1 0
31  POP 0
32  ADD 2 0
33  JMP 31
```

Print seven whole numbers, each on its own line:

1. the reason why the machine stopped
2. the number of steps
3. to 6. the registers r0, r1, r2 and r3 at the end
7. the sum of all memory cells at the end
