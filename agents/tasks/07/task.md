# Bank accounts

A bank has four accounts with the numbers 0 to 3.

| Account | Balance at the start | Credit limit |
| --- | --- | --- |
| 0 | 500 | 0 |
| 1 | 120 | 50 |
| 2 | 0 | 0 |
| 3 | 900 | 200 |

The balance of an account can go below zero, but never below minus its credit limit. No account is frozen at the start.

Operations:

- deposit A N: adds N to account A
- withdraw A N: takes N from account A
- transfer A B N: takes N from account A and adds it to account B
- fee A N: takes N from account A. If this would bring the balance below minus the credit limit, it takes only as much as is possible, which can be 0. A fee always succeeds if the account exists.
- freeze A and unfreeze A: these always succeed if the account exists.

An operation can fail. Then it changes nothing. The checks have this order, and the first one that fits gives the reason:

1. Unknown account: an account number in the operation is not 0 to 3.
2. Bad amount: for deposit, withdraw and transfer, N is 0 or less.
3. Frozen: for deposit, withdraw and transfer, one of the accounts in the operation is frozen. A fee does not have this check.
4. No money: for withdraw and transfer, the balance of account A would go below minus its credit limit.

Run these operations in order:

1. deposit 0 200
2. withdraw 1 160
3. withdraw 1 20
4. transfer 3 2 1000
5. freeze 2
6. transfer 2 0 100
7. deposit 2 50
8. withdraw 4 10
9. deposit 1 0
10. transfer 0 5 -5
11. fee 3 150
12. unfreeze 2
13. transfer 2 3 400
14. freeze 0
15. transfer 3 0 1
16. withdraw 0 0
17. fee 1 100
18. fee 1 5
19. unfreeze 0
20. transfer 1 0 1
21. withdraw 2 600
22. withdraw 2 1
23. freeze 7
24. transfer 0 1 75

Print nine whole numbers, each on its own line:

- Lines 1 to 4: the final balances of the accounts 0, 1, 2 and 3.
- Lines 5 to 8: how many operations failed because of an unknown account, a bad amount, a frozen account and no money, in this order.
- Line 9: the sum of the money that all fees took.
