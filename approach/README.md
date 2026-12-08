# Verifying a library with language-semantics

## Philosophy

1. **Extend the fragment when needed.** If the code uses a language construct the fragment does not yet support, extend the shared fragment so other projects can use it too.
2. **State the arithmetic model explicitly.** Exact arithmetic is fine for most projects. The shared library is designed to support other arithmetic models as projects need them.
3. **Prove properties directly from the source.** Point the proof at the source file of the function being verified. A parallel implementation in pseudocode, a hand-written Lean AST, or a Python string can drift out of sync when the source changes.
4. **Prove general properties.** State the property for every input covered by its hypotheses. If a particular example motivates the proof, identify the property that explains the whole class of cases.
5. **Discuss changes that would help the proof.** Tell the user when a refactor or interface change would make the property easier to prove, and explain why. Make the change only if you expect it to add little or no runtime overhead.
6. **Fix bugs found during verification.** Fix the production code, add a regression test that fails on the original code and passes with the fix, and prove the general property in Lean for the corrected implementation.

## Possible prompt

> Please review my library, identify its core behavior, and use BioDisCo/language-semantics to prove in Lean the properties that matter most for its correctness. Follow the [verification philosophy](https://github.com/BioDisCo/language-semantics/blob/main/approach/README.md#philosophy).
>
> For Python proofs, pin the shared `pythonLean` Lake dependency to `python-lean-v0.2.0` and commit the generated `lake-manifest.json` with the lakefile. [Dependency declaration](https://github.com/BioDisCo/language-semantics/tree/python-lean-v0.2.0/python-lean#using-the-package)
>
> Look at MobsPy for examples of how to apply this workflow. Its population conversion proof reads the Python functions directly, and its regression tests exercise those conversions through the simulation API. [Lean proof](https://github.com/ROBACON/mobspy/blob/06ae8a590b68bb2cefd9d737eebe3390b11aff04/lean/MobsPySource/PopulationUnits.lean) · [Regression tests](https://github.com/ROBACON/mobspy/blob/06ae8a590b68bb2cefd9d737eebe3390b11aff04/tests/test_population_units.py)
>
> 1. Extend the shared language fragment if my code needs a construct it does not yet support.
> 2. State explicitly which arithmetic model the proof uses. Use exact arithmetic when it fits the property being proved.
> 3. Point the proof directly at my source file. Avoid duplicating the implementation as pseudocode, a hand-written Lean AST, or a Python string.
> 4. Aim for a theorem that covers every input satisfying its hypotheses. If I give you a particular example, look for the general property behind it.
> 5. Tell me if a refactor or interface change would make the property easier to prove, and explain how. Only make that change if you expect little or no runtime overhead.
> 6. If you find a bug, fix it, add a regression test that reproduces it on the original code, and prove the general property in Lean for the fixed code.
