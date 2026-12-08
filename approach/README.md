# Verifying a library with language-semantics

## Philosophy

1. **Extend the fragment when needed.** If the code uses a language construct the fragment does not yet support, extend the shared fragment so other projects can use it too.
2. **State the arithmetic model explicitly.** Exact arithmetic is fine for most projects. The shared library is designed to support other arithmetic models as projects need them.
3. **Prove properties directly from the source.** Point the proof at the source file of the function being verified. A parallel implementation in pseudocode, a hand-written Lean AST, or a Python string can drift out of sync when the source changes.
4. **Prove general properties.** State the property for every input covered by its hypotheses. If a particular example motivates the proof, identify the property that explains the whole class of cases.
5. **Discuss changes that would help the proof.** Tell the user when a refactor or interface change would make the property easier to prove, and explain why. Make the change only if you expect it to add little or no runtime overhead.

## Possible prompt

> Please use BioDisCo/language-semantics to verify **[function or feature]** in **[my library]**, following the [verification philosophy](https://github.com/BioDisCo/language-semantics/blob/main/approach/README.md#philosophy).
>
> 1. Extend the shared language fragment if my code needs a construct it does not yet support.
> 2. State explicitly which arithmetic model the proof uses. Exact arithmetic is fine for this project unless **[a different arithmetic model is needed]**.
> 3. Point the proof directly at my source file. Avoid duplicating the implementation as pseudocode, a hand-written Lean AST, or a Python string.
> 4. Aim for a theorem that covers every input satisfying its hypotheses. If I give you a particular example, look for the general property behind it.
> 5. Tell me if a refactor or interface change would make the property easier to prove, and explain how. Only make that change if you expect little or no runtime overhead.
