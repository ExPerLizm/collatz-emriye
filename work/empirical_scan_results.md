# Q3 Empirical P1 scan — results

- Seeds scanned: 1..1048576 (target 2^20 = 1048576)
- Runtime: 37.4s
- Mean total stopping time (to drop below seed): 2.26
- Max stopping time: 15000 at seed 1
- Max peak value: 1572860 at seed 1048573
- Seeds exceeding 10000 steps without dropping below seed: 1 -> [1]

## Parity-word windows (first 64 T-iterates)

- Global distinct 8-bit windows seen: 256 / 256
- Global distinct 12-bit windows seen: 4096 / 4096
- Max distinct 8-bit windows in one seed's prefix: 57 (seed 2415)
- Max distinct 12-bit windows in one seed's prefix: 53 (seed 27)

## Drift / resistance

Resistance metric: r = C_final / stopping_time (mean v2 per step; expected ~ 2 for random parity; lower = resisted descent longer).

Top-20 resistant seeds (smallest r):

| rank | seed | r | stopping time | C_final | odd count |
|---|---|---|---|---|---|
| 1 | 1 | 0.6667 | 15000 | 10000 | 5000 |
| 2 | 3 | 0.6667 | 3 | 2 | 1 |
| 3 | 5 | 0.6667 | 3 | 2 | 1 |
| 4 | 9 | 0.6667 | 3 | 2 | 1 |
| 5 | 11 | 0.6667 | 3 | 2 | 1 |
| 6 | 13 | 0.6667 | 3 | 2 | 1 |
| 7 | 17 | 0.6667 | 3 | 2 | 1 |
| 8 | 19 | 0.6667 | 3 | 2 | 1 |
| 9 | 21 | 0.6667 | 3 | 2 | 1 |
| 10 | 25 | 0.6667 | 3 | 2 | 1 |
| 11 | 27 | 0.6667 | 3 | 2 | 1 |
| 12 | 29 | 0.6667 | 3 | 2 | 1 |
| 13 | 33 | 0.6667 | 3 | 2 | 1 |
| 14 | 35 | 0.6667 | 3 | 2 | 1 |
| 15 | 37 | 0.6667 | 3 | 2 | 1 |
| 16 | 41 | 0.6667 | 3 | 2 | 1 |
| 17 | 43 | 0.6667 | 3 | 2 | 1 |
| 18 | 45 | 0.6667 | 3 | 2 | 1 |
| 19 | 49 | 0.6667 | 3 | 2 | 1 |
| 20 | 51 | 0.6667 | 3 | 2 | 1 |

## Sample C_j trajectories (block records)

- seed 27: 1 blocks; first 10 (A,C,L): [(1, 2, 1)]; last: (1, 2, 1)
- seed 97: 0 blocks; first 10 (A,C,L): []; last: -
- seed 255: 1 blocks; first 10 (A,C,L): [(1, 8, 7)]; last: (1, 8, 7)
- seed 703: 1 blocks; first 10 (A,C,L): [(1, 6, 5)]; last: (1, 6, 5)
- seed 6171: 1 blocks; first 10 (A,C,L): [(1, 2, 1)]; last: (1, 2, 1)
- seed 837799: 1 blocks; first 10 (A,C,L): [(1, 3, 2)]; last: (1, 3, 2)
