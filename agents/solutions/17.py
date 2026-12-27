# Reference solution of agents/tasks/17. Run by agents/test_run.py, never shown to a model.
PROGRAM = """SET 0 1
SET 1 0
SET 2 3
SET 3 1
HANDLER 9
STORE 0 1
MUL 0 2
ADD 1 3
JMP 5
SET 1 5
LOAD 0 1
SET 1 0
SET 2 1
HANDLER 20
CALL 16
HALT
ADD 1 0
SUB 0 2
CALL 16
RET
POP 0
ADD 1 0
PUSH 3
SET 0 0
HANDLER 27
DIV 1 0
HALT
ADD 1 3
SET 0 7
DIV 1 0
STORE 1 0
POP 0
ADD 2 0
JMP 31"""
program = [(op, *map(int, rest)) for op, *rest in (line.split() for line in PROGRAM.splitlines())]
r = [0] * 4
memory = [0] * 16
stack = []
pc = steps = 0
handler = None
reason = 9


class Trap(Exception):
    pass


def need(ok, number):
    if not ok:
        raise Trap(number)


while steps < 1000:
    op, *args = program[pc]
    a = args[0] if args else None
    b = args[1] if len(args) > 1 else None
    steps += 1
    pc += 1
    try:
        if op == "HALT":
            reason = 0
            break
        elif op == "SET":
            r[a] = b
        elif op == "ADD":
            r[a] += r[b]
        elif op == "SUB":
            r[a] -= r[b]
        elif op == "MUL":
            r[a] *= r[b]
        elif op == "DIV":
            need(r[b] != 0, 1)
            assert r[a] >= 0 and r[b] > 0
            r[a] //= r[b]
        elif op == "LOAD":
            need(0 <= r[b] < 16, 2)
            r[a] = memory[r[b]]
        elif op == "STORE":
            need(0 <= r[b] < 16, 2)
            memory[r[b]] = r[a]
        elif op == "PUSH":
            need(len(stack) < 6, 3)
            stack.append(r[a])
        elif op == "POP":
            need(stack, 4)
            r[a] = stack.pop()
        elif op == "JMP":
            pc = a
        elif op == "CALL":
            need(len(stack) < 6, 3)
            stack.append(pc)
            pc = a
        elif op == "RET":
            need(stack, 4)
            pc = stack.pop()
        elif op == "HANDLER":
            handler = a
    except Trap as trap:
        (number,) = trap.args
        if handler is None:
            reason = number
            break
        r[3], pc, handler = number, handler, None
print(reason, steps, *r, sum(memory), sep="\n")
