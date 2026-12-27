# Reference solution of agents/tasks/07. Run by agents/test_run.py, never shown to a model.
balance = [500, 120, 0, 900]
limit = [0, 50, 0, 200]
frozen = set()
failed = [0, 0, 0, 0]
fees = 0
OPS = """deposit 0 200
withdraw 1 160
withdraw 1 20
transfer 3 2 1000
freeze 2
transfer 2 0 100
deposit 2 50
withdraw 4 10
deposit 1 0
transfer 0 5 -5
fee 3 150
unfreeze 2
transfer 2 3 400
freeze 0
transfer 3 0 1
withdraw 0 0
fee 1 100
fee 1 5
unfreeze 0
transfer 1 0 1
withdraw 2 600
withdraw 2 1
freeze 7
transfer 0 1 75"""
for line in OPS.splitlines():
    op, *numbers = line.split()
    numbers = [int(n) for n in numbers]
    accounts = numbers[:2] if op == "transfer" else numbers[:1]
    n = numbers[-1]
    a = accounts[0]
    moves = op in ("deposit", "withdraw", "transfer")
    if any(x not in range(4) for x in accounts):
        failed[0] += 1
    elif moves and n <= 0:
        failed[1] += 1
    elif moves and frozen & set(accounts):
        failed[2] += 1
    elif op in ("withdraw", "transfer") and balance[a] - n < -limit[a]:
        failed[3] += 1
    elif op == "deposit":
        balance[a] += n
    elif op == "withdraw":
        balance[a] -= n
    elif op == "transfer":
        balance[a] -= n
        balance[accounts[1]] += n
    elif op == "fee":
        taken = min(n, balance[a] + limit[a])
        balance[a] -= taken
        fees += taken
    elif op == "freeze":
        frozen.add(a)
    elif op == "unfreeze":
        frozen.discard(a)
print(*balance, *failed, fees, sep="\n")
