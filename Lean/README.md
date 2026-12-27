# A six-party obstruction to simultaneous threshold and house monotonicity

Jaewoo Lee · v0.1.0 · 27 December 2026 · Lean 4.19.0 and mathlib v4.19.0

For every fixed number of parties at least six there is no apportionment rule on all nonnegative real vote profiles of positive total and all positive integer house sizes that satisfies all of the following.

- The seats are nonnegative integers summing to the house size.
- Each party always receives its lower or upper quota. Its expected number of seats is its exact quota.
- At a fixed house size, if all the quotas in a three-party coalition weakly rise and all outside it weakly fall, the probability that its total reaches any fixed threshold weakly rises.
- At fixed votes, as the house grows, the same probability weakly rises for every pair and every complement of a pair.

The last condition follows from a monotone coupling for each adjacent pair of house sizes. The proof never couples different vote profiles. It allows the lottery to depend on all the votes and the house size. The vote domain includes zero, the comparison allows ties, and the probabilities are arbitrary real numbers.

## Run the proof

In this directory, using Bash on Linux or macOS with elan, Git and a working Internet connection for toolchain and dependency downloads, run

```bash
bash verify.sh --fetch
```

The project pins the package revisions. No Python, external solver or prebuilt local project object is needed. The verifier builds the eleven project modules in a fresh temporary directory, runs checks and removes its own temporary output on exit. The last line for a successful run is `FC07_ALL_CHECKS_PASSED`. A download error leaves the verification incomplete. For editor use, one can also run `lake build F07` after obtaining the mathlib cache.

For an existing checkout with the required mathlib object files and nested package directories use the following command, substituting the local absolute path. With dependencies installed as siblings, also set `F07_DEPS` to their parent directory.

```bash
F07_MATHLIB=/absolute/path/to/mathlib bash verify.sh --local
```

The local option uses the supplied Mathlib build. The fetch option runs the pinned cache client through the Lean interpreter to avoid native linker incompatibilities. To compare the packaged files with their recorded hashes on macOS, run `shasum -a 256 -c SHA256SUMS` before building. On Linux use `sha256sum -c SHA256SUMS`.

## Read the formal statements first

1. `F07/Table.lean` imports mathlib only. It expresses probability as a nonnegative mass for each candidate row, including zeros. Read `Conditions`, `groupOrder`, `adjacent`, `QuestionG` and `QuestionHM`. The joint mass matrix has both marginals explicitly prescribed.
2. `F07/Spec.lean` gives a second presentation, via positive-weight tickets. `F07/Bridge.lean` converts any qualifying table to a ticket rule, deleting zero masses. Every allocation with total h fits the row type by `Apportion.row_complete`. This direction suffices for impossibility. No independence or full support is assumed. Dummy laws at invalid inputs have no constraints. Nonpositive thresholds below zero are automatic.
3. `F07.lean` proves `Apportion.no_table_G`, `Apportion.no_table_HM`, `F07.fC07`, `F07.fC07_house` and `F07.no_paths`. The last formulation requires a common monotone path on each finite horizon. Restricting a common random trajectory to any finite horizon produces a distribution on finitely many possible histories. The formal proofs start at the level of finite laws. They do not formalize a general measure space of infinite trajectories.
4. `F07/Inputs.lean` defines `Fourteen` and `Laws`. The first asks for exactly six fixed-house and seven cross-house comparisons. The second drops all thirteen comparisons. In `F07/Witness.lean`, `extract` proves the first system follows from the abstract requirements. `weighted_gap` proves a quantitative inequality for the second. `finite_impossible` refutes the first.
5. `F07/Basic.lean` proves the expectation laws, rounding inequalities, the separate integer shortfall bound and the passage from adjacent couplings to all coalition tails. `F07/Reduction.lean` pads by zero votes, then restricts a rule to fewer parties. In the complement case it proves equality in seats, without identifying two unequal sets.

6. The extension in `F07/Triples.lean` weakens the vote comparison to triples. Read `TripleTM`, `F07.triples_G` and `F07.triples_HM` for Theorem 1. The file reuses `Fourteen`, with a new extraction proof and a restriction argument that preserves cardinality. The earlier unrestricted TM statements remain available in both representations.

## Proof in brief

Number the parties 0, 1, 2, D, E, F with D, E, F at indices 3, 4, 5. At votes (1,1,1,399,359,39) and 400 seats the three small parties receive a total Y of mean 3/2. For S the complement of D and E, a pointwise bound on Y is one plus twice the indicator of S reaching 22 seats plus the six indicators of two small parties together with D or E reaching 202 or 182 seats respectively. The proof uses integer inequalities in `F07/Base.lean`.

Keep 22 fixed at 401 seats. The implied cap on the sum of D and E is now 379. The indicator is bounded by 380 minus the seats of D and E, with expectation 42/800. For each triple, move the remaining small party's one vote to the named large party. At 400 seats the triple event then requires both small parties to win a seat. Compare that pair at 410 seats for D and 409 seats for E. The affine bounds in `F07/Transfers.lean` give 20/800 and 58/800.

For each comparison take the old probability minus the new one. Count the comparison on S twice and the others once. Their signed sum is at least 82/800 under total seats, quota and the prescribed means alone. All terms would be nonpositive under the stated monotonicities. Equivalently the disputed upper bound on the mean of Y would be 559/400, strictly below 3/2.

## Audit boundary

The original Spec and Table files were frozen before the final proof of the unrestricted statements. The new triples statements were added later and are included in the kernel replay. The two original statement hashes are checked after stripping line-initial noncomputability annotations. The audit files are never imported by the proof. `verify/Replay.lean` checks every project declaration against a fresh environment containing only the indicated Lean and mathlib dependencies. It compares types and proof terms and checks the transitive axiom set. Only propositional extensionality, classical choice and quotient soundness are allowed. The controls reject an incorrect proof term, a new axiom in a disposable module, and an incorrect threshold. The replay uses the same Lean kernel. It is not an independent theorem prover.

These statements do not determine the four- or five-party cases, or the problem after dropping the quota or expected-seat requirements. The code and proofs were prepared with AI assistance. Scholarly priority and interpretation of natural-language questions require separate review.

## Context

The general negative answer for at least eight parties already appears in [Aziz, Mackenzie and Suzuki, extended manuscript, Theorem 3](https://cgi.cse.unsw.edu.au/~haziz/Sampford-journal.pdf). The comparison with the six-party result is on page 1 of the note.


- [Aziz, Mackenzie and Suzuki, §§3.1, 3.3, 6](https://arxiv.org/html/2609.27956v1) for the quota model, Definition 3.4 and the motivating question.
- [Gölz, Peters and Procaccia, §2](https://arxiv.org/pdf/2202.11061) for ex-post house monotonicity.
