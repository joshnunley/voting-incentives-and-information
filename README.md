# The cost of incentives and information in utilitarian voting

Verification companion to Joshua Nunley's December 2026 manuscript. The manuscript is distributed separately. Start with the [verification guide](VERIFY.md) for definitions, proof dependencies, examples and replay instructions.

* [Paper.lean](lean/Paper.lean) gives the main three-candidate implication. Its two hypotheses are [Tests](lean/ChartData.lean) and [Subdivision](lean/Subdivision.lean). [CoverMain.lean](lean/CoverMain.lean) proves both by calculations inside the Lean kernel and states the exact strategyproof constant without hypotheses.
* [Results for any number of candidates](VERIFY.md#7-results-for-any-number-of-candidates) are proved in Lean for lotteries on labeled ballots. They cover Sections 2 to 11 of the paper, except the running-time statements. [Explicit.lean](lean/Explicit.lean) and [GridSolve.lean](lean/GridSolve.lean) cover the explicit rule and the grid error bounds of Appendix A. The guide lists the Lean name of each theorem and what is still only in the written proofs.
* [Finite rules](tests/finite.json) and [the checker](tests/finite.py) give exact primal and dual certificates for 1 through 24 voters. [rule.py](tests/rule.py) instead implements one near-optimal rule for all sizes.
* [Proof reports](records/lean.log), [independent polynomial checks](records/second.log) and [a second box cover](records/cover.log) are recorded outputs. They can be reproduced with the command below after [setup](VERIFY.md#run-the-verification).

```sh
python3 -B verify.py all --workers 3
```

The running-time statements are not formalized and require the written proofs. No computer calculation enters Lean as an axiom. The information model uses individual rank marginals and comparison totals. It does not assume a table of simultaneous ranks for pairs of names.

OpenAI Codex developed version 1.0.0 of the companion with substantial AI assistance in the mathematical work. The manuscript describes attribution in Section 13.
