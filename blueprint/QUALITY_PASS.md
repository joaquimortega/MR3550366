# Quality pass (Tau Ceti filters)

Three passes by agents that had not planned the files (`GUIDE_quality.md`): sphere, zonal functions, kernels, determinantal processes; special functions; energies, linear statistics, isotropic kernels, separation. Then a final one on the whole project.

**Results**
* `#lint in HarmonicEnsemble`: 0 errors in 757 declarations with 14 linters. The build has no warning with the Mathlib standard linter set. No linter is suppressed.
* No proof is longer than 100 lines and no file longer than 1000. Every declaration has a docstring.
* 88 main theorems, axioms `propext`, `Classical.choice`, `Quot.sound` only.

**Duplicates removed.** The files were written at the same time, so some facts were proved more than once. Now there is one copy of the bounds and limits of `π_L` (`Energy/Basic`), the constants `κ π_L / P_L(1)` (`Linear/Constant`), the invariance of the surface measure and the law of `⟨u, v⟩` (`Zonal`), the second intensity and its values (`Dpp/Intensities`, `Energy/Harmonic`), the value of the Jacobi polynomials at `1` (`Kernel/Gegenbauer`), and the differential equation of `P_L(cos θ)` in the form of Sonin (`Sphere/Jacobi/Sonin`).

**Replaced by library results.** The digamma function and its properties, `Γ(x + k) = (x)_k Γ(x)`, the uniqueness of orthogonal polynomials (Tau Ceti); limits of quotients, the bound of the distance on the sphere, rising factorials (Mathlib). The libraries were searched by name and keyword; `exact?` was used only for part of the lemmas.

**Structure.** `Dpp` and `Kernel/Reproducing` are divided into files with one subject each; the original modules import them. The files of `Sphere/` that come from MR2726443 have only what this project uses (`VENDORED.md`).

**Changes of the reviewed statements.** Three, all of them hypotheses that the proofs do not use: `1 ≤ d` in `le_eval_one_sub_jacobiPoly` and `one_sub_sq_jacobiPoly_le` (Lemma 4), and `0 < s` in `integral_rieszEnergy_isotropic` (Theorem 5). Auxiliary statements that nothing uses were removed.
