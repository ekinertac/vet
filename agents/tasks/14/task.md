# Invoice

An invoice has six lines. All prices are whole cents.

| Line | Quantity | Price of one piece | Discount in percent | Tax class |
| --- | --- | --- | --- | --- |
| 1 | 3 | 1999 | 0 | A |
| 2 | 7 | 333 | 15 | B |
| 3 | 1 | 25050 | 8 | A |
| 4 | 2 | 551 | 0 | C |
| 5 | 2 | 4575 | 33 | B |
| 6 | 5 | 1010 | 5 | C |

The tax rates are 21.0 percent for class A, 8.5 percent for class B and 5.5 percent for class C.

Use exact arithmetic with whole numbers for these steps:

1. The net amount of a line is quantity times price, reduced by its discount. Round it once to a whole cent. A half cent is rounded up.
2. The tax of a class is the sum of the net amounts of its lines times its tax rate. Round it once to a whole cent. A half cent is rounded to the even cent: 12.5 becomes 12, and 13.5 becomes 14.
3. The shipping costs are exactly 1000 cents and have no tax. They are divided between the lines in proportion to the net amounts. First each line gets its exact share, rounded down to a whole cent. The cents that are left are given out one by one, to the lines with the largest cut-off fractions. If two fractions are equal, the line with the lower number comes first.
4. The total is the sum of all net amounts, all taxes and the shipping costs. It is rounded to a multiple of 5 cents: to the nearest one, which is never ambiguous for whole cents.

Print eleven whole numbers, each on its own line:

- Line 1: the sum of all net amounts.
- Lines 2 to 4: the taxes of the classes A, B and C.
- Line 5: the rounded total.
- Lines 6 to 11: the shipping costs of the lines 1 to 6.
