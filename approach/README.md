# Verifying a library with language-semantics

## Philosophy

1. **Extend the fragment when needed.** If the code uses a language construct the fragment does not yet support, extend the shared fragment so other projects can use it too.
2. **State the arithmetic model explicitly.** Exact arithmetic is fine for most projects. The shared library is designed to support other arithmetic models as projects need them.
3. **Prove properties directly from the source.** Point the proof at the source file of the function being verified. A parallel implementation in pseudocode, a hand-written Lean AST, or a Python string can drift out of sync when the source changes.

## Possible prompt

> Please use BioDisCo/language-semantics to verify **[function or feature]** in **[my library]**, following the [verification philosophy](https://github.com/BioDisCo/language-semantics/blob/main/approach/README.md#philosophy).
>
> 1. Extend the shared language fragment if my code needs a construct it does not yet support.
> 2. State explicitly which arithmetic model the proof uses. Exact arithmetic is fine for this project unless **[a different arithmetic model is needed]**.
> 3. Point the proof directly at my source file. Avoid duplicating the implementation as pseudocode, a hand-written Lean AST, or a Python string.
