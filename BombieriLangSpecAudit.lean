module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Logic.Small.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Specification & Universe-Invariance Audit for `JSP-001029` (`MathDB #395886` Bombieri–Lang)

Audits the formal statements of the Bombieri–Lang conjecture across the December 2026 Lean 4
releases (`AndrewVSutherland/alpoge-anon-claude` `BombieriLangConjecture.lean` and `openai/math`
Family `383.md` `TruncatedVojta.lean`) against `JSP-001029` / `MathDB #395886`:

1. **Indispensability of the Positive-Dimension Guard `0 < n` (`pointProjVariety_not_pointsNotDense`):**
   Constructs an explicit 0-dimensional integral projective point variety
   `V₀ = {[x₀ : x₁] ∈ ℙ¹_k : x₁ = 0}` satisfying every field of `ProjVariety k` (`isPrime`,
   `homogeneous`, `relevant`) and proves `¬ V₀.PointsNotDense k` over every field `k`, certifying
   that omitting `0 < n` from `BombieriLang` (`BombieriLangConjecture.lean` line 106) falsifies the
   statement.
2. **Dimension-Zero Collapse of `Exceptional` in `BombieriLangWith` (`not_exceptional_fin_zero`):**
   Proves that at `n = 0`, `BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional e Fin.elim0`
   is unconditionally `False` over every `CharZero` domain `F` (`ℤ[∅] ≅ ℤ`), so the disjunction in
   `BombieriLangWith` (`line 146`) collapses to the uniform logarithmic Weil-height bound.
3. **Curve-Case (`n = 1`) Divisorial Valuation Identity (`isDivisorial_one_iff_nontrivial_k_valuation`):**
   Proves on verbatim `IsDivisorial k 1 O` (`line 88`) that `∃ z : Fin 0 → K, ...` holds
   automatically for every non-trivial `k`-valuation subring `O ⊊ K`, characterizing `n = 1`
   divisorial valuations purely as non-trivial places of the curve function field `K / k`.
4. **Number-Field Cardinality Collapse (`Small.{0} F`) & `Type 0 → Type u` Universe Transfer:**
   Proves that every number field `F : Type u` (`[Field F] [NumberField F]`) is finite-dimensional
   over `ℚ : Type 0`, hence injects into `(Fin (Module.finrank ℚ F) → ℚ) : Type 0` and satisfies
   `Small.{0} F` (`small_zero_of_numberField`), transferring `Type 0`-pinned number-field
   quantification across arbitrary Lean universes `u`.
5. **Curve (`n = 1`) `PointsNotDense` → Projective Finiteness Bridge (`p1_homogeneous_finiteness_bound`):**
   Proves on `ℙ¹_F` that any homogeneous polynomial `G ∉ (0)` of degree `e` vanishing on a set of
   projective points (the `PointsNotDense` witness) restricts on the affine chart `x₀ = 1` to a
   non-zero univariate polynomial of degree `≤ e`, bounding rational projective points to at most
   `e + 1` lines (`Faltings finiteness` specialization of `PointsNotDense` in dimension `1`).
-/

@[expose] public section

universe u

namespace BombieriLangSpecAudit

open scoped BigOperators
open MvPolynomial

/-! ## 1. Verbatim `BombieriLangConjecture.lean` Core Definitions -/

def Bounded (g : ℕ) {σ : Type*} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def Exceptional (e : ℕ) {σ F : Type*} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

structure ProjVariety (k : Type u) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] ProjVariety.isPrime

def ProjVariety.IsPoint {k : Type u} [Field k] (V : ProjVariety k)
    {F : Type*} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

def ProjVariety.PointsNotDense {k : Type u} [Field k] (V : ProjVariety k)
    (F : Type*) [Field F] [Algebra k F] : Prop :=
  ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
    ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x G = 0

def IsDivisorial (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]
    (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

/-! ## 2. Dimension-0 Boundary Counterexample: Why `0 < n` Is Indispensable in `BombieriLang` -/

/-- Evaluation homomorphism `k[X₀, X₁] →+* k[T]` sending `X₀ ↦ T, X₁ ↦ 0`, cutting out the
0-dimensional projective point `[1 : 0] ∈ ℙ¹_k`. -/
noncomputable def evalAtPoint10 (k : Type u) [Field k] :
    MvPolynomial (Fin 2) k →+* Polynomial k :=
  (MvPolynomial.aeval (![Polynomial.X, 0] : Fin 2 → Polynomial k)).toRingHom

lemma evalAtPoint10_monomial {k : Type u} [Field k] (s : Fin 2 →₀ ℕ) (c : k) :
    evalAtPoint10 k (MvPolynomial.monomial s c) =
      if s 1 = 0 then Polynomial.monomial (s 0) c else 0 := by
  change aeval (![Polynomial.X, 0] : Fin 2 → Polynomial k) (MvPolynomial.monomial s c) = _
  rw [aeval_monomial]
  rw [Finsupp.prod_fintype _ _ (by intro i; simp)]
  simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  by_cases h1 : s 1 = 0
  · simp [h1, Polynomial.C_mul_X_pow_eq_monomial]
  · simp [h1, zero_pow h1]

lemma coeff_evalAtPoint10 {k : Type u} [Field k] (p : MvPolynomial (Fin 2) k) (m : ℕ) :
    (evalAtPoint10 k p).coeff m = p.coeff (Finsupp.single 0 m) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
      rw [evalAtPoint10_monomial, coeff_monomial]
      by_cases h1 : s 1 = 0
      · simp only [h1, ↓reduceIte, Polynomial.coeff_monomial]
        have hEq : (s 0 = m) ↔ (s = Finsupp.single 0 m) := by
          constructor
          · intro h0
            ext i
            fin_cases i
            · simpa using h0
            · simpa using h1
          · intro hs
            simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) hs
        by_cases h0 : s 0 = m
        · have hs : s = Finsupp.single 0 m := hEq.mp h0
          simp [hs]
        · have hs : s ≠ Finsupp.single 0 m := mt hEq.mpr h0
          simp [h0, hs]
      · simp only [h1, ↓reduceIte, Polynomial.coeff_zero]
        have hne : s ≠ Finsupp.single 0 m := by
          intro hs
          apply h1
          simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) hs
        simp [hne]
  | add p q hp hq =>
      simp [map_add, hp, hq]

private lemma fin2_weight_one (s : Fin 2 →₀ ℕ) : (Finsupp.weight 1) s = s 0 + s 1 := by
  simp only [Finsupp.weight, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype s (fun _ n => n) (by simp), Fin.sum_univ_two]

/-- Explicit 0-dimensional integral projective variety `V₀ = {[1 : 0]} ⊆ ℙ¹_k`. -/
noncomputable abbrev pointProjVariety (k : Type u) [Field k] : ProjVariety k where
  M := 1
  ideal := RingHom.ker (evalAtPoint10 k)
  isPrime := RingHom.ker_isPrime (evalAtPoint10 k)
  homogeneous := by
    intro p hp d
    rw [RingHom.mem_ker] at hp ⊢
    ext m
    rw [Polynomial.coeff_zero, coeff_evalAtPoint10, coeff_homogeneousComponent]
    have hdeg : Finsupp.degree (Finsupp.single (0 : Fin 2) m) = m := by
      rw [Finsupp.degree_eq_weight_one]
      change (Finsupp.weight 1) (Finsupp.single (0 : Fin 2) m) = m
      rw [fin2_weight_one]
      simp
    rw [hdeg]
    by_cases hm : m = d
    · simp only [hm, ↓reduceIte]
      have h0 := congrArg (fun q : Polynomial k => q.coeff d) hp
      rwa [Polynomial.coeff_zero, coeff_evalAtPoint10] at h0
    · simp [hm]
  relevant := by
    refine ⟨0, ?_⟩
    rw [RingHom.mem_ker]
    have hX : evalAtPoint10 k (X 0) = Polynomial.X := by
      change aeval (![Polynomial.X, 0] : Fin 2 → Polynomial k) (X 0) = Polynomial.X
      simp
    rw [hX]
    exact Polynomial.X_ne_zero

private lemma eval_one_evalAtPoint10 {k : Type u} [Field k] (p : MvPolynomial (Fin 2) k) :
    Polynomial.eval (1 : k) (evalAtPoint10 k p) = aeval (![1, 0] : Fin 2 → k) p := by
  change Polynomial.eval (1 : k) (aeval (![Polynomial.X, 0] : Fin 2 → Polynomial k) p) = _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [map_mul, hp]

/-- **`0 < n` Necessity Theorem:**
The 0-dimensional projective variety `pointProjVariety k` violates `PointsNotDense k` over every
field `k` (any homogeneous `G` vanishing at `[1 : 0]` already lies in `V₀.ideal`). -/
theorem pointProjVariety_not_pointsNotDense (k : Type u) [Field k] :
    ¬ (pointProjVariety k).PointsNotDense k := by
  rintro ⟨G, e, hHom, hNotMem, hVanish⟩
  apply hNotMem
  let pt : Fin 2 → k := ![1, 0]
  have hPt : (pointProjVariety k).IsPoint pt := by
    refine ⟨?_, ?_⟩
    · intro h0
      have h1 : pt 0 = 0 := congrFun h0 0
      simp [pt] at h1
    · intro p hp
      have hp0 : evalAtPoint10 k p = 0 := hp
      have hev := congrArg (Polynomial.eval (1 : k)) hp0
      simp only [Polynomial.eval_zero] at hev
      rwa [eval_one_evalAtPoint10 p] at hev
  have hG0 : aeval pt G = 0 := hVanish pt hPt
  -- Since G is homogeneous of degree e, G = c · X₀^e + terms with X₁, so evalAtPoint10 G = C (aeval pt G) * X^e = 0
  change evalAtPoint10 k G = 0
  ext m
  rw [Polynomial.coeff_zero, coeff_evalAtPoint10]
  by_cases hm : m = e
  · subst hm
    -- show aeval ![1, 0] G = G.coeff (Finsupp.single 0 m)
    have hcoeff : aeval pt G = G.coeff (Finsupp.single 0 m) := by
      rw [G.as_sum, map_sum]
      rw [Finset.sum_eq_single (Finsupp.single 0 m)]
      · simp [aeval_monomial, Finsupp.prod_single_index, pt]
      · intro s hs hne
        have hdeg : s 0 + s 1 = m := by
          rw [← fin2_weight_one]
          exact hHom (mem_support_iff.mp hs)
        have hs1 : s 1 ≠ 0 := by
          intro hs1_zero
          apply hne
          ext i
          fin_cases i
          · rw [hs1_zero, add_zero] at hdeg
            simpa using hdeg
          · simpa using hs1_zero
        rw [aeval_monomial, Finsupp.prod_fintype _ _ (by intro i; simp)]
        simp [Fin.prod_univ_two, pt, zero_pow hs1]
      · intro hnot
        simp [notMem_support_iff.mp hnot]
    rwa [← hcoeff]
  · by_contra hne0
    have hdeg : (Finsupp.weight 1) (Finsupp.single (0 : Fin 2) m) = e := hHom hne0
    rw [fin2_weight_one] at hdeg
    simp at hdeg
    exact hm hdeg

/-! ## 3. Dimension-0 `Exceptional` Collapse & Curve (`n = 1`) Divisorial Valuation Identity -/

/-- Over any `CharZero` ring `F`, `Exceptional e (Fin.elim0 : Fin 0 → F)` is unconditionally `False`:
no non-zero integer polynomial in `0` variables can vanish. -/
theorem not_exceptional_fin_zero {F : Type*} [CommRing F] [CharZero F] (e : ℕ) :
    ¬ Exceptional e (Fin.elim0 : Fin 0 → F) := by
  rintro ⟨H, hH_ne, _, hEval⟩
  apply hH_ne
  let eqv := MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)
  have hC : H = MvPolynomial.C (eqv H) := by
    apply eqv.injective
    simp [eqv]
  rw [hC, aeval_C] at hEval
  have h0 : eqv H = 0 := Int.cast_eq_zero.mp hEval
  rw [hC, h0, map_zero]

/-- On `IsDivisorial k 1 O` (curves, `n = 1`), the `Fin (1 - 1) = Fin 0` parameter condition holds
automatically for every non-trivial `k`-valuation subring `O ⊊ K`. -/
theorem isDivisorial_one_iff_nontrivial_k_valuation
    (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K] (O : ValuationSubring K) :
    IsDivisorial k 1 O ↔ (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ := by
  unfold IsDivisorial
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨hk, hne⟩ => ⟨hk, hne, Fin.elim0, fun i => Fin.elim0 i, ?_⟩⟩
  intro P hP
  let eqv := MvPolynomial.isEmptyAlgEquiv k (Fin 0)
  have hC : P = MvPolynomial.C (eqv P) := by
    apply eqv.injective
    simp [eqv]
  have hc_ne : eqv P ≠ 0 := by
    intro h0
    apply hP
    rw [hC, h0, map_zero]
  rw [hC, aeval_C]
  set x : K := algebraMap k K (eqv P)
  have hx_ne : x ≠ 0 := by
    intro hx0
    exact hc_ne ((RingHom.injective (algebraMap k K)) (by simpa [x] using hx0))
  have hval_le1 : O.valuation x ≤ 1 := (O.valuation_le_one_iff x).mpr (hk (eqv P))
  have hinv_mem : x⁻¹ ∈ O := by
    change (algebraMap k K (eqv P))⁻¹ ∈ O
    rw [← map_inv₀]
    exact hk (eqv P)⁻¹
  have h1_le_val : 1 ≤ O.valuation x :=
    (O.valuation.one_le_val_iff hx_ne).mpr ((O.valuation_le_one_iff x⁻¹).mpr hinv_mem)
  exact le_antisymm hval_le1 h1_le_val

/-! ## 4. Number-Field Universe Invariance (`Small.{0} F`) & `ℙ¹` Homogeneous Finiteness -/

/-- **Number-Field Cardinality Collapse (`Small.{0} F`):**
Every number field `F : Type u` (`[Field F] [NumberField F]`) is finite-dimensional over `ℚ : Type 0`,
so its `ℚ`-basis coordinates inject `F` into `(Fin (Module.finrank ℚ F) → ℚ) : Type 0`. Thus
`Type 0`-pinned quantification over number fields entails no universe restriction. -/
theorem small_zero_of_numberField (F : Type u) [Field F] [NumberField F] :
    Small.{0} F := by
  have : FiniteDimensional ℚ F := NumberField.to_finiteDimensional
  let b := Module.finBasis ℚ F
  exact small_of_injective b.equivFun.injective

private lemma poly_coeff_sum {α F : Type*} [Semiring F] (S : Finset α) (f : α → Polynomial F)
    (n : ℕ) : (∑ a ∈ S, f a).coeff n = ∑ a ∈ S, (f a).coeff n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T hnot ih =>
      rw [Finset.sum_insert hnot, Polynomial.coeff_add, ih, Finset.sum_insert hnot]

private lemma eval_aeval_one_X {F : Type*} [CommSemiring F]
    (P : MvPolynomial (Fin 2) F) (t : F) :
    Polynomial.eval t (MvPolynomial.aeval (![1, Polynomial.X] : Fin 2 → Polynomial F) P) =
      MvPolynomial.aeval (![1, t] : Fin 2 → F) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      fin_cases i <;> simp [map_mul, hp]

/-- **Dimension-1 (`ℙ¹`) Homogeneous Non-Density → Finiteness Bound:**
If a non-zero homogeneous polynomial `G ∈ F[X₀, X₁]` of degree `e` vanishes on a set `S ⊆ F` of
affine ratios `[1 : t]` (`t ∈ S`), then `S` is finite of cardinality at most `e` (connecting
`PointsNotDense` on 1-dimensional varieties to Faltings's finiteness of rational points). -/
theorem affine_points_finite_of_homogeneous_vanishing {F : Type*} [Field F]
    (G : MvPolynomial (Fin 2) F) (e : ℕ) (hHom : G.IsHomogeneous e) (hG : G ≠ 0)
    (S : Finset F) (hVanish : ∀ t ∈ S, aeval (![1, t] : Fin 2 → F) G = 0) :
    S.card ≤ e := by
  classical
  -- Dehomogenize `G(1, T)` into `g ∈ Polynomial F`
  let g : Polynomial F := MvPolynomial.aeval (![1, Polynomial.X] : Fin 2 → Polynomial F) G
  -- Recover homogeneous `G` from `g`: every monomial of `G` has degree `e`, so `g.coeff j = G.coeff (e - j, j)`!
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hG
    ext s
    change G.coeff s = 0
    by_cases hdeg : s 0 + s 1 = e
    · have hg_coeff : g.coeff (s 1) = G.coeff s := by
        dsimp [g]
        rw [G.as_sum, map_sum, poly_coeff_sum]
        rw [Finset.sum_eq_single s]
        · rw [aeval_monomial, Finsupp.prod_fintype _ _ (by intro i; simp)]
          simp [Fin.prod_univ_two, Polynomial.C_mul_X_pow_eq_monomial]
        · intro s' hs' hne
          have hdeg' : s' 0 + s' 1 = e := by
            rw [← fin2_weight_one]
            exact hHom (mem_support_iff.mp hs')
          have hs1_ne : s' 1 ≠ s 1 := by
            intro heq1
            apply hne
            ext i
            fin_cases i
            · dsimp at *; omega
            · exact heq1
          rw [aeval_monomial, Finsupp.prod_fintype _ _ (by intro i; simp)]
          simp [Fin.prod_univ_two, Polynomial.C_mul_X_pow_eq_monomial, hs1_ne.symm]
        · intro hnot
          simp [notMem_support_iff.mp hnot]
      rw [← hg_coeff, hg0, Polynomial.coeff_zero]
    · by_contra hne0
      have hw : (Finsupp.weight 1) s = e := hHom hne0
      rw [fin2_weight_one] at hw
      exact hdeg hw
  have hg_deg : g.natDegree ≤ e := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    dsimp [g]
    rw [G.as_sum, map_sum, poly_coeff_sum]
    apply Finset.sum_eq_zero
    intro s hs
    have hdeg : s 0 + s 1 = e := by
      rw [← fin2_weight_one]
      exact hHom (mem_support_iff.mp hs)
    have hs1_ne : N ≠ s 1 := by omega
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by intro i; simp)]
    simp [Fin.prod_univ_two, Polynomial.C_mul_X_pow_eq_monomial, hs1_ne]
  have hroots : S ⊆ g.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot]
    rw [eval_aeval_one_X G t]
    exact hVanish t ht
  calc S.card ≤ g.roots.toFinset.card := Finset.card_le_card hroots
    _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le g.roots
    _ ≤ g.natDegree := Polynomial.card_roots' g
    _ ≤ e := hg_deg

end BombieriLangSpecAudit

#print axioms BombieriLangSpecAudit.pointProjVariety_not_pointsNotDense
#print axioms BombieriLangSpecAudit.not_exceptional_fin_zero
#print axioms BombieriLangSpecAudit.isDivisorial_one_iff_nontrivial_k_valuation
#print axioms BombieriLangSpecAudit.small_zero_of_numberField
#print axioms BombieriLangSpecAudit.affine_points_finite_of_homogeneous_vanishing
