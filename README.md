# A six-party obstruction in randomized apportionment

Jaewoo Lee · 27 December 2026 · Research note v0.1.0

[Read the paper](Apportionment.pdf) · [TeX source](Apportionment.tex) · [Formal statements](Lean/F07/Triples.lean) · [Verification guide](Lean/README.md)

Suppose each party wins either its lower or upper quota and receives exactly its proportional share in expectation. Can a lottery protect coalitions when they gain votes and protect parties when the house grows?

**For every fixed number of parties from six onward, the answer is no.** The proof allows zero votes. At a fixed house size, it suffices to test triples whose members' shares weakly increase while all outside shares weakly decrease. Across house sizes, it suffices to test pairs and their complements at fixed votes. In each test the probability that the group reaches a fixed seat threshold must never decrease. A coupling in which nobody loses seats as the house grows implies the second test.

## The obstruction in numbers

Consider votes (1, 1, 1, 399, 359, 39). At 400 seats, the first three parties together have an expected 1.5 seats. After transferring one small party's vote to either of the two largest parties, the recipient has an integer quota. That turns a threshold test for three parties into a test for the remaining two small parties alone.

The proof uses 14 inputs with house sizes 400, 401, 409 and 410. Thirteen comparisons would force the expectation down to at most 559/400. Even if both monotonicity conditions are dropped, the weighted sum of the signed probability drops is at least 82/800. At least one drop is at least 41/5600.

[Aziz, Mackenzie and Suzuki, extended manuscript, Theorem 3](https://cgi.cse.unsw.edu.au/~haziz/Sampford-journal.pdf) already prove incompatibility for eight or more parties. This construction covers six and seven as well, at the cost of using larger houses. It uses the same underlying transfer idea. It does not establish minimality or settle the four- or five-party cases.

## Reproduce the checks

From the repository root on macOS or Linux, with Python 3.9 or later, Git, Bash and elan installed, run the following commands. On Linux, replace the checksum command with `sha256sum -c SHA256SUMS.txt` if needed.

```sh
set -e
shasum -a 256 -c SHA256SUMS.txt
python3 -I check.py
bash Lean/verify.sh --fetch
```

The [arithmetic check](check.py) enumerates 113 quota allocations at the 14 inputs. Its [expected output](arithmetic.log) ends with `POINTWISE_CHECKS_PASSED`. The Lean script downloads pinned dependencies and checks all eleven project modules, axiom dependencies and negative controls. Its final line should be `FC07_ALL_CHECKS_PASSED`. The [verification guide](Lean/README.md) explains how to use a local Mathlib checkout.

Theorem 1 corresponds to [triples_G and triples_HM](Lean/F07/Triples.lean). Proposition 1 corresponds to [weighted_gap](Lean/F07/Witness.lean). The formal statements concern finite laws at each house size and adjacent couplings. The note explains how a common monotone trajectory implies these couplings. An arbitrary probability space of infinite trajectories is outside the formalization.

## Contributions

Jaewoo Lee selected the problem and directed the research and review. ChatGPT developed the example, proof, formalization, manuscript and checks. Claude separately analyzed the inputs and reviewed an earlier proof. This is a research draft. The computational checks do not establish scholarly priority or peer review.
