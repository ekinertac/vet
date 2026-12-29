# Web order

A shop sells goods on the web and takes back pieces that a customer does not want. Write two functions: `line_totals` finds what the customer paid for each line of an order, and `refund` finds how much money goes back to the customer for one return. All amounts are whole cents.

## The order

An `Order` has these fields:

- `lines`: 5 entries of the type `Line`.
- `voucher`: the value of a voucher that the customer used, from 0 to 10000000 cents.
- `shipping_fee`: from 0 to 5000 cents.
- `free_from`: from 0 to 1000000 cents. Shipping is free from this amount.

A `Line` has these fields:

- `price`: the price of one piece, from 0 to 100000 cents.
- `quantity`: how many pieces the customer bought, from 0 to 100.
- `returned`: how many of these pieces came back in earlier returns, from 0 to `quantity`.
- `reduced`: true if the goods had a reduced price already.

The value of a line is `price` times `quantity`.

## line_totals

Parameter: `order` (an `Order`). Result: 5 whole numbers, the total of each line after the voucher. Earlier returns make no difference here.

The voucher lowers only the lines that are not reduced. The total of a reduced line is its value. If the voucher is greater than the value of all lines that are not reduced together, only that value is used, and the rest of the voucher is lost.

The used amount of the voucher is divided between the lines that are not reduced, in proportion to their values. Each part is rounded down to a whole cent. The cents that remain after this go to the lines that are not reduced, one cent for each line, first to the line with the greatest value. Between lines with the same value, the one with the lower place comes first. The total of a line is its value minus its part of the voucher.

The parts together are always exactly the used amount.

## refund

Parameters: `order` (an `Order`) and `pieces` (5 whole numbers from 0 to 200: how many pieces of each line come back now). Result: a whole number, the cents that the customer gets for this return.

If `pieces` asks for more pieces of a line than the customer still has, only the pieces that the customer still has come back. The customer still has `quantity` minus `returned` pieces.

Goods: when `k` of the `n` pieces of a line have come back, in all returns together, the customer must have received `k/n` of the total of that line, rounded down to a whole cent, for all these returns together. Earlier returns were paid by the same rule. This return pays the difference.

Shipping: the customer paid the `shipping_fee` with the order if all line totals together were less than `free_from`. Otherwise shipping was free. The kept amount is all line totals together minus all the money for goods that the customer has received so far, without any shipping. The first of these cases that fits gives the result:

1. No piece comes back in this return. The result is 0.
2. After this return the customer has no pieces of any line. If the customer paid the `shipping_fee` with the order, the result is the money for the goods plus the `shipping_fee`. If shipping was free, the result is only the money for the goods.
3. Shipping was free, the kept amount was at least `free_from` before this return, and it is less than `free_from` after this return. The result is the money for the goods minus the `shipping_fee`, but never less than 0.
4. In all other cases the result is only the money for the goods.

A `shipping_fee` that was subtracted in an earlier return makes no difference for later returns.

## Example

An order has a line with 3 pieces for 100 cents each and a line with 1 piece for 200 cents. Neither is reduced, nothing was returned, and the other lines have a quantity of 0. The voucher is 101 cents, the `shipping_fee` is 50 cents and `free_from` is 300 cents.

The values are 300 and 200. The parts of the voucher are 60 and 40, and the remaining cent goes to the first line. The line totals are 239, 160, 0, 0, 0. Together this is 399, so shipping was free.

One piece of the first line comes back. The money for the goods is 79 cents, and the kept amount goes from 399 to 320. The result is 79.
