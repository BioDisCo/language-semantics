# Verifying a library with language-semantics

## Philosophy

**Prove a property of the code people run.** Point the extractor at the function in the consuming library. Its source file is the single source of truth for the implementation. A pseudocode transcription, a hand-written Lean AST, or a Python string containing a copy of the function can keep passing after the real code changes. Register the source as a build input so an edit rechecks the theorem.

**State the intended behavior independently.** Say what should hold, for which inputs, and under which assumptions. For example, a unit conversion should preserve the physical quantity for every positive scale. That statement can catch a reversed conversion even if the implementation and all its callers agree on the wrong formula. If a proof relies on an external library, say exactly which property of that library it assumes.

**Extend the fragment when the code needs it.** If the source uses a construct the fragment cannot yet express, add its extraction and evaluation rules to the shared language package. Check the new behavior against the language runtime. Keep the application-specific theorem in the consuming project so other projects can reuse the language extension.

**Choose the arithmetic model explicitly.** Exact arithmetic is a reasonable starting point for many algebraic properties. State that choice in the theorem’s documentation and explain what it means for the claim. An identity over exact rationals leaves floating-point rounding and overflow open. When a claim depends on those effects, extend the shared semantics with the arithmetic it needs. Keep existing proofs explicit about the model they use.

## Possible prompt

> Please use BioDisCo/language-semantics to verify **[function or feature]** in **[my library]**. The property I care about is **[what should hold, or a bug I want to rule out]**.
>
> Find the production function and point the proof directly at its source file. Keep that file as the only implementation. State the expected behavior independently and prove it for every input covered by the claim. If a language construct is missing, extend the shared fragment and test its meaning against the runtime.
>
> State the arithmetic model and any assumptions about external calls. Exact arithmetic is fine if it answers the question. Wire the source into the normal proof build. In a temporary checkout, make a small source change that violates the property and check that the proof fails. Report what the theorem guarantees and which assumptions remain. Follow the [verification philosophy](https://github.com/BioDisCo/language-semantics/blob/main/approach/README.md#philosophy).
