# Numerical checks for the no-return argument

Run python3 check.py from this folder on Linux with g++ and signed 128-bit integers. No external data, network or nonstandard Python package is required. The program compiles a local temporary executable, recomputes the bounds and compares its output against prefix.csv. Keep assertions enabled. The successful run took about 21 seconds on the original machine.

## What the calculation verifies

For 10000 ≤ k ≤ 3594641, it encloses θ(k) between 19k/20 and 21k/20. The paper uses Dusart's estimate separately for larger k. A sieve marks primes. The logarithm series uses scale 10^36 and rounds both ends outward, including the remainder. No floating point logarithm is used.

For starts 1 through 10000, let j in prefix.cpp denote the candidate length, one greater than j in §8m of Moving References 1.1 (p. 14) and on p. 45 of study 022. Let n = a+j−1. The four state entries d,e,r,s bound the latest step and the accumulated score at scales 10^16 and 10^32 respectively. For each n test a candidate log n, then carry forward only the zero-weight update. The retained state starts with the actual history. The reset state starts at zero. The interval product takes the minimum and maximum of all four corners. A sign is accepted only when the full enclosure suffices. The compiler traps signed overflow.

The reset step uses the weighted sum of i times (weight minus one) divided by a+i−1, divided again by 2j(j+1). This is the expanded step recurrence in the paper. Both updates concern the same endpoint and use the original weights.

Each row reports the inclusive passing lengths within the checked prefix, its last tested length, whether that last length passed and whether the negative cap ended the scan. A zero first length means no pass. The last passing length in a prefix need not be the final upper boundary. The count must equal the span length for each nonempty row. The stopping tests at the inclusive cut are given in §§8h and 8n of the paper (pp. 12 and 15) and on pp. 40–43 of the earlier study. Six starts use the negative cap. Others use the combined late and settled test. These finite certificates are outside Lean. No primality forecast is made.
