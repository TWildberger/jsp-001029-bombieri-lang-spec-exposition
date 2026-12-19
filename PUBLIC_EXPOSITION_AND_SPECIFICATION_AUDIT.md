# Public Mathematical Exposition & Lean 4 Specification Audit: Bombieri–Lang Conjecture on Zariski Density (`JSP-001029` / MathDB `#395886`)

**Author:** Tyler Wildberger (Independent Researcher, ORCID: `0009-0004-8896-0539`, `https://twildberger.ai`)  
**Scope:** `+20%` Public Exposition & Machine-Checked Lean `v4.36.0` Specification Audit (`Exposition` Category Only — Full Mathematical & Upstream Formalization Credit to Gerd Faltings, Serge Lang, Enrico Bombieri, Paul Vojta, `AndrewVSutherland/alpoge-anon-claude` (`BombieriLangConjecture.lean`), and `openai/math` Family 383 (`TruncatedVojta.lean`)).

---

## 1. Mathematical Overview: Weak vs. Strong Bombieri–Lang and Vojta's Dictionary

Let $X$ be a smooth projective geometrically integral variety of dimension $n \ge 1$ over a number field $F$. Recall that $X$ is of **general type** if its canonical sheaf $\omega_X = \bigwedge^n \Omega^1_{X/F}$ is big—equivalently, its Kodaira–Iitaka canonical volume satisfies
$$\mathrm{vol}(\omega_X) := \limsup_{m \to \infty} \frac{h^0(X, \omega_X^{\otimes m})}{m^n / n!} > 0.$$
For curves ($n = 1$), general type means genus $g(X) \ge 2$, where Faltings (1983) proved $|X(F)| < \infty$. In dimension $n \ge 2$, a variety of general type can contain rational or elliptic curves carrying infinitely many $F$-rational points, so naïve finiteness $|X(F)| < \infty$ fails. Instead:

- **Weak Bombieri–Lang:** $X(F)$ is *not* Zariski-dense in $X$—equivalently, $X(F)$ is contained in a proper Zariski-closed subscheme $Z_F \subsetneq X$.
- **Strong Bombieri–Lang (Lang's Geometric Exceptional Locus):** There exists a *canonical* proper Zariski-closed subset $Z_{\mathrm{geom}} \subsetneq X$—the closure of the union of all positive-dimensional subvarieties not of general type, depending **only** on $X_{\overline{F}}$ and **independent** of the base extension $L / F$—such that $(X \setminus Z_{\mathrm{geom}})(L)$ is **finite** for every finite extension $L / F$ (and more generally every finitely generated field $L$ of characteristic zero).

In `openai/math` Family 383 (`TruncatedVojta.lean`, `EffectiveVojta.lean`, `UnboundedVojta.lean`), Strong Bombieri–Lang is deduced at the summit of Vojta's Nevanlinna–Diophantine dictionary: proving Vojta's **truncated** second main theorem inequality
$$N^{(1)}_S(D, P) + d(P) \ge h_{K_X(D)}(P) - \varepsilon h_A(P) - O(1)$$
outside an effectively computable proper closed exceptional set (`EffectiveVojta.lean`), combined with Lang's geometric theorem that non-general-type subvarieties have proper Zariski-closed union, yields an ample height upper bound on $(X \setminus Z_{\mathrm{geom}})(L)$ (`TruncatedVojta.lean#L382-L393`) and Northcott finiteness over finitely generated characteristic-zero fields (`TruncatedVojta.lean#L406-L423`).

## 2. Side-by-Side Comparison of the Two Lean 4 Specifications

| Specification Axis | `BombieriLangConjecture.lean` (`alpoge-anon-claude`) | `TruncatedVojta.lean` (`openai/math` Family 383) |
| :--- | :--- | :--- |
| **Ambient Variety Model** | Homogeneous prime ideal `ProjVariety k` in $k[X_0, \dots, X_M]$ with `[isPrime]`, `homogeneous`, `relevant`. | Smooth proper / projective integral scheme / encoded pair $(X, D)$ over number fields & finitely generated fields. |
| **General Type Encoding** | Birational valuation-theoretic sections: `IsDivisorial k n O` on $K = \mathrm{Frac}(R/I)^{(0)}$ avoiding Hironaka resolution! | Big log-canonical divisor $K_X + D$ on projective models (`log general type`). |
| **Exceptional Locus** | `PointsNotDense F` (`∃ G ∉ V.ideal` homogeneous vanishing on $V(F)$); `StrongBombieriLang` makes `G` uniform over all finite $F'/F$ after base-changing to $\overline{\mathbb{Q}}$. | Proper closed geometric exceptional locus $Z \subsetneq X$ (closure of positive-dimensional non-general-type subvarieties), giving **finiteness** of $(X \setminus Z)(K)$! |
| **Effective Content** | `BombieriLangWith` (`line 146`): explicit Weil height $\le B$ or bounded-height integer relation `Exceptional e`. | `EffectiveVojta.lean` (`lines 1040–1058`): algorithm computes $(Z, C)$ from a finite encoding (while noting curve cardinality $|C(F)|$ is not bounded purely in $(g, F)$). |

## 3. Machine-Checked Specification Audit (`BombieriLangSpecAudit.lean`)

`BombieriLangSpecAudit.lean` (`Lean v4.36.0`, `0` `sorry`, `leanchecker`-verified) proves five theorems auditing boundary guards and universe behavior:

| Audit Theorem in `BombieriLangSpecAudit.lean` | Specification Question Audited | Machine-Checked Verdict |
| :--- | :--- | :--- |
| `pointProjVariety_not_pointsNotDense` | Why must `BombieriLang` explicitly require `0 < n` (`line 106`) when `h^0(0, m) = 1 ≥ c m^0` holds at $n = 0$? | **Load-Bearing:** $V_0 = \{[1 : 0]\} \subseteq \mathbb{P}^1_k$ is a valid `ProjVariety k` satisfying `¬ V₀.PointsNotDense k` over every field $k$. |
| `not_exceptional_fin_zero` | How does `BombieriLangWith` (`line 146`) behave at $n = 0$ where `0 < n` is omitted? | **Height-Bound Collapse:** `Exceptional e (Fin.elim0 : Fin 0 → F)` is unconditionally `False` over every `CharZero` ring $F$, reducing the disjunction to `weilHeight ≤ B`. |
| `isDivisorial_one_iff_nontrivial_k_valuation` | Does `IsDivisorial k 1 O` faithfully recover places of a curve function field $K/k$? | **Yes:** The `Fin (1 - 1)` condition holds vacuously via `MvPolynomial.isEmptyAlgEquiv`, leaving `(∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤`. |
| `small_zero_of_numberField` | Does pinning number fields `(F : Type 0)` restrict universe generality relative to `(F : Type u)`? | **No:** Every `[Field F] [NumberField F]` satisfies `Small.{0} F` via its finite $\mathbb{Q}$-basis coordinate injection. |
| `affine_points_finite_of_homogeneous_vanishing` | How does `PointsNotDense` specialize to Faltings finiteness in dimension $1$? | **Explicit Degree Bound:** Any homogeneous $G \neq 0$ of degree $e$ on $\mathbb{P}^1_F$ vanishes on at most $e$ affine points $[1 : t]$ (+ at most $1$ point at infinity). |
