# Cache

A small memory cache has 4 sets with 2 places each. Every place is empty or holds one block. A memory block has 4 addresses:

- The block of an address is address / 4, rounded down.
- The set of a block is block modulo 4. A block can only be in its own set.

A program makes 300 accesses, numbered i = 0 to 299. Access i uses the address (i * i * 7 + i * 13) modulo 128. It is a write if i is divisible by 3, and a read if not.

Each access works like this:

- If the block is in its set, the access is a hit.
- If not, it is a miss, and the block is loaded into the set. An empty place is used if there is one. If there is none, the block of this set whose last access is the longest time ago is removed first. If the removed block is dirty, this is one write-back.
- A loaded block is clean at first. A write makes the block dirty, after a hit and after a miss.

Print six whole numbers, each on its own line:

1. the number of read hits
2. the number of read misses
3. the number of write hits
4. the number of write misses
5. the number of write-backs
6. the number of dirty blocks in the cache after the last access
