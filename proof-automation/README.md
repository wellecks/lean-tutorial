# Proof automation

From this directory, build the examples and open them in VS Code with the Lean extension.

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Base
lake build
code .
```

For live suggestions, set `OPENAI_API_KEY` before launching VS Code or [configure another LLMLean provider](https://github.com/cmu-l3/llmlean#setup).

- [Factorial.lean](Factorial.lean) has the tutorial’s explicit and `grind` proofs. Uncomment `llmqed` in `dvd_factorial` to see its checked suggestion in the Infoview.
- [MoreExamples.lean](MoreExamples.lean) has three short exercises with `grind`, `llmstep`, and `llmqed`.
- [LeanTutorial.lean](LeanTutorial.lean) has the mutual-information proof. Try `llmqed` on the proof of `splitTerm`, or put the cursor in the theorem and choose **LLMLean: Optimize proof** from the editor’s code actions.
