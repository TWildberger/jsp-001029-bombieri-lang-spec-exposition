# Hexagon / Public Repository AI & Provenance Disclosure — `JSP-001029` Bombieri–Lang Exposition

- **Title:** From Truncated Vojta Inequalities to Strong Bombieri–Lang in Lean 4: Public Mathematical Exposition and Machine-Checked Specification Audit of `BombieriLangConjecture.lean` and `TruncatedVojta.lean`
- **Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`, `https://twildberger.ai`)
- **Subject Classification:** Number Theory / Algebraic Geometry / Logic in Computer Science (`math.NT`, `math.AG`, `cs.LO`)
- **Upstream Mathematical & Formalization Attribution:**
  - **Mathematical Foundations:** Gerd Faltings (1983, 1991), Serge Lang (1986), Enrico Bombieri, and Paul Vojta (1987).
  - **Upstream Lean 4 Formalizations:** `AndrewVSutherland/alpoge-anon-claude` (`statements_only/BombieriLangConjecture.lean`) and `openai/math` Family 383 (`TruncatedVojta.lean`, `EffectiveVojta.lean`, `UnboundedVojta.lean`).
- **Original Contribution of This Package (`Exposition` Category Only):**
  - Self-contained pedagogical walkthrough comparing the birational valuation-theoretic encoding of `BombieriLangConjecture.lean` against the scheme-theoretic truncated Vojta architecture of Family 383, paired with a new `sorry`-free Lean `v4.36.0` verification module (`BombieriLangSpecAudit.lean`, verified by external `leanchecker`) auditing the dimension-zero boundary guard (`pointProjVariety_not_pointsNotDense`), `Exceptional` collapse at $n = 0$ (`not_exceptional_fin_zero`), curve-case valuation/finiteness specialization (`isDivisorial_one_iff_nontrivial_k_valuation`, `affine_points_finite_of_homogeneous_vanishing`), and number-field universe invariance (`small_zero_of_numberField`).
- **Human–AI Division of Labor:**
  - The author audited `BombieriLangConjecture.lean` and `TruncatedVojta.lean`, identified the dimension-zero and universe boundary cases, verified `BombieriLangSpecAudit.lean` through the Lean `v4.36.0` kernel and external `leanchecker`, and takes full responsibility for the exposition. AI models assisted with Lean 4 tactic drafting and LaTeX typesetting.
