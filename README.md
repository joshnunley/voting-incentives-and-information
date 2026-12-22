# The cost of incentives and information in utilitarian voting

Verification companion to Joshua Nunley's December 2026 manuscript. The manuscript is distributed separately. Start with the [verification guide](VERIFY.md) for definitions, proof dependencies, examples and replay instructions.

* [Paper.lean](lean/Paper.lean) gives the main three-candidate implication. The two external mathematical inputs are [Tests](lean/ChartData.lean) and [Subdivision](lean/Subdivision.lean). The proof derives the minimizing contacts and feasibility from these inputs.
* [Results for any number of candidates](VERIFY.md#7-results-for-any-number-of-candidates) are proved in Lean for lotteries on labeled ballots. They cover Sections 3 to 9 of the paper, except the running-time statements. The guide lists the Lean name of each theorem and what is still only in the written proofs.
* [Finite rules](tests/finite.json) and [the checker](tests/finite.py) give exact primal and dual certificates for 1 through 24 voters. [rule.py](tests/rule.py) instead implements one near-optimal rule for all sizes.
* [Proof reports](records/lean.log), [independent polynomial checks](records/second.log) and [a second box cover](records/cover.log) are recorded outputs. They can be reproduced with the command below after [setup](VERIFY.md#run-the-verification).

```sh
python3 -B verify.py all --workers 3
```

This is a partial formalization. Sections 10 and 11 of the paper, the running-time statements, and the identification of the real polynomial and cover inequalities with executable checks require the written proofs. The exact strategyproof constant for three candidates is therefore conditional in Lean on the two inputs above. No computer calculation enters Lean as an axiom. The information model uses individual rank marginals and comparison totals. It does not assume a table of simultaneous ranks for pairs of names.

OpenAI Codex developed version 1.0.0 of the companion with substantial AI assistance in the mathematical work. The manuscript describes attribution in Section 13.
