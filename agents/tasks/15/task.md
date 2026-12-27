# Card hands with a joker

A hand has five cards. A card has a rank from 2 to 14 (11 is the jack, 12 the queen, 13 the king, 14 the ace) and a suit from 0 to 3. One card of a hand can be the joker.

The categories of a hand without a joker, from best to worst:

| Number | Category |
| --- | --- |
| 9 | five of a kind: five cards of the same rank |
| 8 | straight flush: a straight in which all cards have the same suit |
| 7 | four of a kind |
| 6 | full house: three cards of one rank and two of another |
| 5 | flush: all cards have the same suit |
| 4 | straight: five ranks that follow each other. The ace can also be the lowest card: 14, 2, 3, 4, 5 |
| 3 | three of a kind |
| 2 | two pairs |
| 1 | one pair |
| 0 | nothing of the above |

A hand has the best category that fits. To compare two hands:

- The hand with the higher category number is better.
- If both are a straight or both are a straight flush, the one with the higher top card is better. The straight 14, 2, 3, 4, 5 has the top card 5.
- For all other equal categories, write the five ranks of each hand in this order: ranks that occur more often in the hand come first, and among ranks that occur equally often the higher one comes first. Compare the two lists from left to right. The first difference decides, and the higher rank is better. Example: a hand with 8, 5, 8, 14, 5 gives the list 8, 8, 5, 5, 14.
- If there is no difference, the hands are equal. Suits are not compared.

The joker stands for the one card, with any rank from 2 to 14 and any suit, that makes the hand as good as possible. It can also stand for a card that the hand already has.

These are ten hands. Each card is written as (rank, suit):

1. (10,0) (11,0) (12,0) (13,0) joker
2. (2,1) (3,0) (4,2) (5,3) joker
3. (9,0) (9,1) (13,2) (13,3) joker
4. (14,0) (14,1) (14,2) (14,3) joker
5. (14,1) (2,2) (3,3) (4,0) (5,0)
6. (13,0) (9,2) (13,1) (9,3) (13,2)
7. (14,1) (10,1) (7,1) (4,1) joker
8. (14,2) (13,2) (9,2) (6,2) (3,2)
9. (14,2) (8,3) (14,3) (5,0) (8,1)
10. (12,0) (9,1) (6,2) (3,3) joker

Print twenty whole numbers, each on its own line:

- Lines 1 to 10: the category numbers of the hands 1 to 10.
- Lines 11 to 20: the numbers of the hands from the best to the worst. If hands are equal, the hand with the lower number comes first.
