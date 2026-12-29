# A basket

A basket has room for 3 lines. The first `used` lines are filled, and `used` is 0 to 3. The other lines have no meaning.

`total` gives the price of the filled lines in cents, where each line costs `cents` times `count`. Food gets a discount of `percent_off` percent on the price of the line, and the discount is rounded down to a whole cent. Books never get a discount.

`add` puts one more line into the basket. If a filled line has the same kind and the same `cents`, its `count` grows by the count of the new line. If there is no such line, the new line goes into the first free place. If there is no free place, the basket does not change.

`has_kind` says if a filled line has this kind.

Allowed inputs: `cents` is 0 to 1,000,000, `count` is 0 to 1,000 and `percent_off` is 0 to 100.
