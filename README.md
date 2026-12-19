# Public Mathematical Exposition & Lean 4 Specification Audit: Bombieri–Lang Conjecture on Zariski Density (`JSP-001029` / MathDB `#395886`)

**Author:** Tyler Wildberger (Independent Researcher, ORCID: `0009-0004-8896-0539`, `https://twildberger.ai`)  
**Scope:** `+20%` Public Exposition & Specification-Audit Companion (`Exposition` Category Only — Full Mathematical & Upstream Formalization Credit to Gerd Faltings, Serge Lang, Enrico Bombieri, Paul Vojta, `AndrewVSutherland/alpoge-anon-claude` (`BombieriLangConjecture.lean`), and `openai/math` Family 383 (`TruncatedVojta.lean`)).

---

## Repository Contents

- **`PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md`** & **`bombieri_lang_exposition.pdf`** (`main.tex`, `references.bib`): Self-contained mathematical exposition and clause-by-clause formal specification audit for `JSP-001029` (MathDB `#395886`).
- **`BombieriLangSpecAudit.lean`** (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `0` `sorry`, `0` `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, replayed cleanly via external `leanchecker`):
  1. **`pointProjVariety_not_pointsNotDense` & `not_exceptional_fin_zero`:** Exhibits the 0-dimensional projective point variety $V_0 = \{[1:0]\} \subseteq \mathbb{P}^1_k$ satisfying `¬ V₀.PointsNotDense k` (proving `0 < n` is load-bearing in `BombieriLang`) while proving `Exceptional e Fin.elim0 = False` over `CharZero` in `BombieriLangWith`.
  2. **`isDivisorial_one_iff_nontrivial_k_valuation` & `affine_points_finite_of_homogeneous_vanishing`:** Certifies curve-case ($n = 1$) divisorial valuation characterization and explicit degree-$e$ finiteness on $\mathbb{P}^1_F$.
  3. **`small_zero_of_numberField`:** Proves via finite $\mathbb{Q}$-basis coordinate injection that every number field `(F : Type u) [Field F] [NumberField F]` satisfies `Small.{0} F`.

## Verification (`< 600 MB` RAM)

```bash
lake exe cache get
lake build BombieriLangSpecAudit
lake env leanchecker --fresh BombieriLangSpecAudit
```
