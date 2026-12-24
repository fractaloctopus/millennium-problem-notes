# The cost of a fifth question
## P versus NP
Abstract. Does it pay to look at one more variable before I choose which bit to read? Across 100 twelve-variable formulas, a fifth candidate saved 1,344 reads. Three formulas account for the entire saving. I compare the two sets of trees on every assignment, then ask how often I would have to use them to pay for the extra planning.
### 01 | Evaluation on a supplied input
Let f be a conjunction of clauses on twelve bits. At a node the evaluator reads one bit and follows the corresponding branch. A leaf gives the formula value. For an assignment x let d_T(x) count reads on its path through tree T. Define
= C(T) = Σ_{x ∈ X} d_T(x),       X = {0,1}¹².
This cost weights every assignment equally. It excludes construction time. Satisfiability asks whether any assignment makes f true. Here x is already supplied. A faster evaluation plan for this task cannot by itself decide P versus NP [1].
### 02 | The exact reference cost
For a restricted function g on m free bits, write C*(g) for the least total cost over those 2^m completions. A constant function costs zero. Otherwise,
= C*(g) = 2^m + min_i [ C*(g_{i=0}) + C*(g_{i=1}) ].
The first read charges every completion once. Each resulting subcube requires its own tree. Optimal subtrees attain the lower bound, and querying an already fixed bit cannot improve it. Even an irrelevant remaining bit counts toward the number of completions. The recurrence respects that multiplicity.
@ reads
: Figure 1. Cases 030, 056 and 093 account for all 1,344 reads saved. The other 97 tied in total. The figure counts reads across each entire assignment cube.
---
# Comparing two search budgets
### 03 | Design and replay
Each fresh formula contains twelve distinct clauses. Lengths 2, 3, 4 have sampling probabilities 1/4, 1/2, 1/4. Variables are sampled without replacement inside a clause and signs are fair. The retained formula list fixes the cohort. Seventeen previously difficult formulas were excluded from this comparison.
For each residual formula the planner scores a variable by adding 2^{−ℓ} for each surviving clause of length ℓ containing it. It tries higher scores first, breaking ties by index. If all clauses share a signed literal it uses the lowest indexed shared variable. Both searches have a budget of 4,096 residual formulas per build. The extended search retains the earlier plan unless a completed alternative improves it.
The initial search considers up to four ranked choices per residual. The fifth pass can use only spare capacity. In 54 cases no capacity remained. Of 46 attempts, 33 exhausted the remaining capacity and 13 finished. The fifth choice changes search breadth, not the maximum permitted depth.
| Fresh cohort | Four choices | Fifth allowed
| Total reads | 1,649,520 | 1,648,176
| Cases at recorded minimum | 90 | 93
| Residuals across formulas | 349,843 | 395,332
| Edge rescoring operations | 1,107,862 | 1,765,360
| Planning time, original run | 25.14 s | 30.67 s
: Table 1. The archived reference optima come from two earlier dynamic programs. The present replay checks both stored plans against the clauses at all inputs. It does not rerun the search or timing benchmark.
### 04 | Which assignments became more expensive?
Across 409,600 formula-assignment pairs, the revised trees read fewer bits on 3,576 inputs, the same number on 403,144 and more on 2,880. Planning used 657,498 extra edge rescoring operations. The total read count hides both that cost and the longer paths. The average saving is about 0.00328 reads per evaluation. A deployment that evaluates each formula only once would have little reason to pay a large setup cost for that difference.
---
# A price at which the choice reverses
### 05 | A reproducible witness
Case 030 is the first fresh improvement by identifier. Each row below gives two clauses. A negative index means a negated variable. Take the disjunction within every parenthesis, then conjoin the twelve results.
| Pair | First clause | Second clause
| 1 | (7, −9) | (−1, 4, −9)
| 2 | (−3, −4, −6) | (2, −4, 7)
| 3 | (1, −5, −6) | (−2, −4, −11)
| 4 | (−4, −6, 7, 9) | (−4, −6, −8, 12)
| 5 | (−1, 5) | (2, −4, −9, 12)
| 6 | (−5, 6, −9) | (−2, −7, −10)
The two trees have the same maximum depth, eleven. Their total costs are 17,320 and 16,872. The revised tree reads variable five 4,096 times instead of 2,592 times across the cube. Suppose this read costs 1 + λ while all others cost one. Holding both trees fixed, the difference in their costs is
= C_{four} − C_{five} = 448 − 1,504λ.
At λ = 14/47 the two prices coincide. A greater surcharge reverses the preferred plan. A fresh optimization with the new prices could produce a different tree.
### 06 | The cost of planning
For R complete repetitions of the cohort, with extra construction cost B expressed in the same units as one ordinary read, the net saving is 1,344R − B. If only additional edge rescoring is charged at one read each, B = 657,498 and the first positive integer choice is R = 490. This is a conditional accounting example. At 489 repetitions I am still 282 reads short. At 490 I am ahead by 1,062. I have no measured exchange rate between the two operations.
The results concern fixed-size formulas, supplied assignments and two stored plans. They provide neither an asymptotic lower bound for all algorithms nor a polynomial-time procedure for deciding satisfiability.
~ [1] S. Cook, The P versus NP Problem, Clay Mathematics Institute, §§1-2. | https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf
~ [2] J. Ward, PNP 325, design, assignment records and corrected case 030, December 2026. The study-wide counts are computational results. The formal example concerns one formula.
~ [3] J. Ward, Decision timing across 200 archived proof roots. Different inputs and stopping decisions. | https://doi.org/10.5281/zenodo.25223063
~ [4] Anthropic, formal mathematics. The ETH and VP versus VNP entries concern asymptotic counting and circuit size. | https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/README.md
