/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Integration.ChartCompactSupportStokes
import DifferentialGeometry.Tensor.Exterior.ZeroForm
import DifferentialGeometry.Bundle.Section
import DifferentialGeometry.Tensor.Alternating.Wedge
import DifferentialGeometry.Tensor.Alternating.Shuffle.Derivative
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Weighted integration by parts in one chart

For a smooth function `u` and a differential form `β` of degree `n` on a boundaryless
manifold, `d(u • β) = du ∧ β + u • dβ`, and if the product `u • β` vanishes off a compact
subset of the domain of a chart `e`, then the chart integrals of `du ∧ β` and of `u • dβ`
are opposite.

## Main definitions

* `flatCovectorWedge θ η`: the wedge of a covector with an alternating `n`-form, in degree
  `n + 1`.
* `differentialWedge u β`: the form `du ∧ β` of degree `n + 1`.
* `chartRepresentative x γ`: the coefficient function of a form in the chart at `x`.

## Main results

* `flatCovectorWedge_apply`, `differentialWedge_apply`: the value of the wedge of a covector
  with an alternating form, `∑ᵢ (-1)^i θ(vᵢ) η(v₀, …, v̂ᵢ, …, vₙ)`; the wedge product is the
  determinant-convention one, with no factorial factor.
* `extDeriv_scalar_smul`: the flat scalar Leibniz rule, under differentiability at a point.
* `exteriorDerivative_fun_smul`: the scalar Leibniz rule `d(u • β) = du ∧ β + u • dβ` on a
  boundaryless manifold.
* `integral_flatCovectorWedge_eq_neg`: flat weighted integration by parts for `C¹` data whose
  product has compact support.
* `differentialWedge_eq_zero_of_notMem`, `smul_exteriorDerivative_eq_zero_of_notMem`,
  `integrableOn_chartTopCoefficient_of_eq_zero_of_notMem`,
  `chartTopIntegral_differentialWedge_eq_neg`: weighted integration by parts in one chart,
  when the product `u • β` vanishes off a compact subset of the chart domain.
* `chartTopIntegral_differentialWedge_eq_neg_of_mem_maximalAtlas`: the same for charts of
  the maximal atlas.
* `chartTopIntegral_differentialWedge_eq_zero`,
  `chartTopIntegral_smul_exteriorDerivative_eq_zero`: the case of a product vanishing on the
  whole chart domain.
* `isEmpty_basis_fin_succ_of_subsingleton`: there is nothing to state in dimension zero.

## Implementation notes

Only the product `u • β` is assumed to have compact support in the chart; neither factor is.
Both `du ∧ β` and `u • dβ` then vanish where the product vanishes identically near a point,
which is what makes each of them integrable separately. The manifold is not assumed to be
Hausdorff or compact. The scalar Leibniz rule is proved through the chart representation of
the exterior derivative and the flat product rule. Inside this namespace the wedge notation
of the library competes with the conjunction symbol, so statements here avoid that symbol.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

universe uE uH uM

namespace DifferentialGeometry

namespace DifferentialForm

/-- The wedge `θ ∧ η` of a covector `θ` with an alternating `n`-form `η`, placed in degree
`n + 1`: the wedge product of the one-form `θ` with `η`, of degree `1 + n`, followed by the
order-preserving identification of `Fin (1 + n)` with `Fin (n + 1)`. -/
def flatCovectorWedge
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (θ : E →L[ℝ] ℝ) (η : E [⋀^Fin n]→L[ℝ] ℝ) : E [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.domDomCongr (finCongr (Nat.add_comm 1 n))
    (ContinuousAlternatingMap.wedgeProduct
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) θ) η
      (ContinuousLinearMap.mul ℝ ℝ))

section Shuffle

open ContinuousAlternatingMap

/-- With no element on the left, there is only one shuffle class. -/
theorem subsingleton_modSumCongr_fin_zero (n : ℕ) :
    Subsingleton (Equiv.Perm.ModSumCongr (Fin 0) (Fin n)) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn' with
  | h σ =>
    induction b using Quotient.inductionOn' with
    | h τ =>
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      -- every permutation of `Fin 0 ⊕ Fin n` permutes the right summand only
      let q : Equiv.Perm (Fin 0 ⊕ Fin n) := σ⁻¹ * τ
      have hq : ∀ b : Fin n, ∃ c : Fin n, q (Sum.inr b) = Sum.inr c := by
        intro b
        rcases h : q (Sum.inr b) with a | c
        · exact a.elim0
        · exact ⟨c, rfl⟩
      let ρ : Equiv.Perm (Fin n) := (Equiv.emptySum (Fin 0) (Fin n)).permCongr q
      refine ⟨(1, ρ), ?_⟩
      ext x
      rcases x with a | b
      · exact a.elim0
      · obtain ⟨c, hc⟩ := hq b
        have hc' : σ.symm (τ (Sum.inr b)) = Sum.inr c := hc
        simp [ρ, q, hc']

/-- The sum over the shuffle classes with one element on the left is a sum over the position
of that element. -/
theorem sum_modSumCongr_fin_one {n : ℕ}
    (f : Equiv.Perm.ModSumCongr (Fin (0 + 1)) (Fin n) → ℝ) :
    ∑ σ, f σ = ∑ k : Fin (0 + n + 1),
      f (Quotient.mk''
        (derivShuffleLeftInsertRepresentative k (1 : Equiv.Perm (Fin 0 ⊕ Fin n)))) := by
  have hs := subsingleton_modSumCongr_fin_zero n
  let e := derivShuffleEquivLeft (m := 0) (n := n)
  calc ∑ σ, f σ
      = ∑ p : Equiv.Perm.ModSumCongr (Fin (0 + 1)) (Fin n) × Fin (0 + 1), f p.1 := by
        rw [Fintype.sum_prod_type]
        simp
    _ = ∑ q : Fin (0 + n + 1) × Equiv.Perm.ModSumCongr (Fin 0) (Fin n), f (e q).1 :=
        (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    _ = ∑ k : Fin (0 + n + 1), ∑ τ : Equiv.Perm.ModSumCongr (Fin 0) (Fin n), f (e (k, τ)).1 :=
        Fintype.sum_prod_type _
    _ = _ := by
        refine Fintype.sum_congr _ _ fun k => ?_
        exact Fintype.sum_eq_single (Quotient.mk'' 1 : Equiv.Perm.ModSumCongr (Fin 0) (Fin n))
          (fun τ hτ => absurd (Subsingleton.elim τ _) hτ)

/-- **The value of the wedge of a covector with an alternating form**:
`(θ ∧ η)(v₀, …, vₙ) = ∑ᵢ (-1)^i θ(vᵢ) η(v₀, …, v̂ᵢ, …, vₙ)`. The wedge product is the
determinant-convention one: no factorial factor occurs. -/
theorem flatCovectorWedge_apply {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (θ : E →L[ℝ] ℝ) (η : E [⋀^Fin n]→L[ℝ] ℝ) (v : Fin (n + 1) → E) :
    flatCovectorWedge θ η v =
      ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * (θ (v i) * η (i.removeNth v)) := by
  classical
  -- the two-argument map whose sum over shuffles is the wedge product
  let F : E [⋀^Fin (0 + 1)]→L[ℝ] E [⋀^Fin n]→L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).compContinuousAlternatingMap₂
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) θ) η
  let w : Fin (0 + 1) ⊕ Fin n → E := fun s =>
    v (finCongr (Nat.add_comm 1 n) (finSumFinEquiv s))
  have h0 : flatCovectorWedge θ η v =
      ∑ σ : Equiv.Perm.ModSumCongr (Fin (0 + 1)) (Fin n), uncurrySum.summand F σ w := by
    change (uncurrySum F) w = _
    rw [uncurrySum_apply, _root_.sum_apply]
  rw [h0, sum_modSumCongr_fin_one]
  -- the position of the single left element, as an element of `Fin (n + 1)`
  let c : Fin (0 + n + 1) ≃ Fin (n + 1) := finCongr (by omega)
  have hw : ∀ k : Fin (0 + n + 1), w (finSuccSumEquiv.symm k) = v (c k) := by
    intro k
    change v _ = v _
    congr 1
    apply Fin.ext
    simp [finSuccSumEquiv, Fin.finAddFlipAssoc, c]
  have hterm : ∀ k : Fin (0 + n + 1),
      uncurrySum.summand F (Quotient.mk''
        (derivShuffleLeftInsertRepresentative k (1 : Equiv.Perm (Fin 0 ⊕ Fin n)))) w =
        (-1 : ℝ) ^ ((c k : Fin (n + 1)) : ℕ) * (θ (v (c k)) * η ((c k).removeNth v)) := by
    intro k
    rw [uncurrySum_summand_eval, derivShuffleLeftInsertRepresentative_sign,
      Equiv.Perm.sign_one, mul_one]
    have hl : w (derivShuffleLeftInsertRepresentative k 1 (Sum.inl 0)) = v (c k) := by
      rw [derivShuffleLeftInsertRepresentative_inl_zero, hw]
    have hr : (fun j : Fin n => w (derivShuffleLeftInsertRepresentative k 1 (Sum.inr j))) =
        (c k).removeNth v := by
      funext j
      rw [derivShuffleLeftInsertRepresentative_inr, hw]
      change v _ = v ((c k).succAbove j)
      congr 1
      apply Fin.ext
      simp only [permFinOfSum, Equiv.permCongr_apply, Equiv.Perm.one_apply,
        Equiv.apply_symm_apply, c, finCongr_apply, Fin.val_cast, Fin.succAbove]
      split_ifs with h1 h2 h2 <;> simp [Fin.lt_def] at h1 h2 ⊢ <;> omega
    change (-1 : ℤˣ) ^ k.val •
      (θ (w (derivShuffleLeftInsertRepresentative k 1 (Sum.inl 0))) *
        η (fun j : Fin n => w (derivShuffleLeftInsertRepresentative k 1 (Sum.inr j)))) = _
    rw [hl, hr]
    simp [Units.smul_def, c]
  rw [Fintype.sum_congr _ _ hterm]
  exact Fintype.sum_equiv c _ _ fun _ => rfl

end Shuffle

section Flat

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The wedge of the zero covector with a form is zero. -/
theorem flatCovectorWedge_zero_left (η : E [⋀^Fin n]→L[ℝ] ℝ) :
    flatCovectorWedge (0 : E →L[ℝ] ℝ) η = 0 := by
  ext v
  simp [flatCovectorWedge_apply]

/-- The wedge of a covector with the zero form is zero. -/
theorem flatCovectorWedge_zero_right (θ : E →L[ℝ] ℝ) :
    flatCovectorWedge θ (0 : E [⋀^Fin n]→L[ℝ] ℝ) = 0 := by
  ext v
  simp [flatCovectorWedge_apply]

/-- The wedge of a covector with a form commutes with pullback by a continuous linear
map. -/
theorem flatCovectorWedge_compContinuousLinearMap {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (θ : E →L[ℝ] ℝ) (η : E [⋀^Fin n]→L[ℝ] ℝ) (A : E' →L[ℝ] E) :
    (flatCovectorWedge θ η).compContinuousLinearMap A =
      flatCovectorWedge (θ.comp A) (η.compContinuousLinearMap A) := by
  ext v
  change flatCovectorWedge θ η (fun i => A (v i)) = _
  rw [flatCovectorWedge_apply, flatCovectorWedge_apply]
  rfl

/-- **The flat scalar Leibniz rule**: `d(a • η) = da ∧ η + a • dη` at a point where the
function `a` and the field of forms `η` are differentiable. -/
theorem extDeriv_scalar_smul {a : E → ℝ} {η : E → E [⋀^Fin n]→L[ℝ] ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hη : DifferentiableAt ℝ η x) :
    _root_.extDeriv (fun y => a y • η y) x =
      flatCovectorWedge (fderiv ℝ a x) (η x) + a x • _root_.extDeriv η x := by
  ext v
  have hprod : DifferentiableAt ℝ (fun y => a y • η y) x := ha.smul hη
  have hev : ∀ w : Fin n → E, DifferentiableAt ℝ (fun y => η y w) x := fun w =>
    (ContinuousAlternatingMap.apply ℝ E ℝ w).differentiableAt.comp x hη
  have hterm : ∀ i : Fin (n + 1),
      fderiv ℝ (fun y => (a y • η y) (i.removeNth v)) x (v i) =
        fderiv ℝ a x (v i) * η x (i.removeNth v) +
          a x * fderiv ℝ (fun y => η y (i.removeNth v)) x (v i) := by
    intro i
    have h := (ha.hasFDerivAt.mul (hev (i.removeNth v)).hasFDerivAt).fderiv
    have h' : (fun y => (a y • η y) (i.removeNth v)) =
        a * fun y => η y (i.removeNth v) := rfl
    rw [h', h]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [_root_.extDeriv_apply hprod, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, flatCovectorWedge_apply, _root_.extDeriv_apply hη]
  simp only [hterm, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Near a point where the product `a • η` vanishes identically, `da ∧ η` vanishes at the
point. -/
theorem flatCovectorWedge_fderiv_eq_zero_of_eventuallyEq {a : E → ℝ}
    {η : E → E [⋀^Fin n]→L[ℝ] ℝ} {z : E} (hη : ContinuousAt η z)
    (h : (fun y => a y • η y) =ᶠ[𝓝 z] 0) : flatCovectorWedge (fderiv ℝ a z) (η z) = 0 := by
  by_cases hz : η z = 0
  · rw [hz, flatCovectorWedge_zero_right]
  · have ha : a =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [h, hη.eventually_ne hz] with y hy hy'
      have hy0 : a y • η y = 0 := hy
      exact (smul_eq_zero.mp hy0).resolve_right hy'
    rw [ha.fderiv_eq]
    simp [flatCovectorWedge_zero_left]

/-- Near a point where the product `a • η` vanishes identically, `a • dη` vanishes at the
point. -/
theorem smul_extDeriv_eq_zero_of_eventuallyEq {a : E → ℝ} {η : E → E [⋀^Fin n]→L[ℝ] ℝ}
    {z : E} (ha : ContinuousAt a z) (h : (fun y => a y • η y) =ᶠ[𝓝 z] 0) :
    a z • _root_.extDeriv η z = 0 := by
  by_cases hz : a z = 0
  · rw [hz, zero_smul]
  · have hη : η =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [h, ha.eventually_ne hz] with y hy hy'
      have hy0 : a y • η y = 0 := hy
      exact (smul_eq_zero.mp hy0).resolve_left hy'
    rw [hη.extDeriv_eq, extDeriv_fun_zero, smul_zero]

variable [MeasurableSpace E] [BorelSpace E]

/-- **Flat weighted integration by parts.** For a `C¹` function `a` and a `C¹` field of
alternating `n`-forms `η` whose product has compact support, both `(da ∧ η)(b)` and
`a · dη(b)` are integrable for the Haar measure of the basis `b`, and their integrals are
opposite. Neither factor is assumed to have compact support. The three conclusions are
stated with `And` because the wedge notation of this namespace competes with `∧`. -/
theorem integral_flatCovectorWedge_eq_neg (b : Module.Basis (Fin (n + 1)) ℝ E) {a : E → ℝ}
    {η : E → E [⋀^Fin n]→L[ℝ] ℝ} (ha : ContDiff ℝ 1 a) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport fun y => a y • η y) :
    And
      (Integrable
        (fun z => flatCovectorWedge (fderiv ℝ a z) (η z) (fun i : Fin (n + 1) => b i))
        b.addHaar)
      (And
        (Integrable (fun z => a z * _root_.extDeriv η z (fun i : Fin (n + 1) => b i))
          b.addHaar)
        (∫ z, flatCovectorWedge (fderiv ℝ a z) (η z) (fun i : Fin (n + 1) => b i) ∂b.addHaar =
          -∫ z, a z * _root_.extDeriv η z (fun i : Fin (n + 1) => b i) ∂b.addHaar)) := by
  have hS := integral_extDeriv_apply_basis_eq_zero b (ha.smul hη) hc
  have hsplit : ∀ z, _root_.extDeriv (fun y => a y • η y) z (fun i : Fin (n + 1) => b i) =
      flatCovectorWedge (fderiv ℝ a z) (η z) (fun i : Fin (n + 1) => b i) +
        a z * _root_.extDeriv η z (fun i : Fin (n + 1) => b i) := by
    intro z
    rw [extDeriv_scalar_smul (ha.differentiable one_ne_zero z)
      (hη.differentiable one_ne_zero z)]
    rfl
  have hw : ∀ w : Fin n → E, ContDiff ℝ 1 fun y => η y w := fun w =>
    (ContinuousAlternatingMap.apply ℝ E ℝ w).contDiff.comp hη
  have hc1 : Continuous fun z =>
      flatCovectorWedge (fderiv ℝ a z) (η z) (fun i : Fin (n + 1) => b i) := by
    simp only [flatCovectorWedge_apply]
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact ((ha.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hw _).continuous
  have hc2 : Continuous fun z =>
      a z * _root_.extDeriv η z (fun i : Fin (n + 1) => b i) := by
    refine ha.continuous.mul ?_
    have hrw : ∀ z, _root_.extDeriv η z (fun i : Fin (n + 1) => b i) = _ := fun z =>
      _root_.extDeriv_apply (hη.differentiable one_ne_zero z) (fun i : Fin (n + 1) => b i)
    simp only [hrw]
    refine continuous_finsetSum _ fun i _ => ?_
    exact (((hw _).continuous_fderiv one_ne_zero).clm_apply continuous_const).zsmul _
  have hz1 : ∀ z, z ∉ tsupport (fun y => a y • η y) →
      flatCovectorWedge (fderiv ℝ a z) (η z) (fun i : Fin (n + 1) => b i) = 0 := by
    intro z hz
    rw [flatCovectorWedge_fderiv_eq_zero_of_eventuallyEq hη.continuous.continuousAt
      (notMem_tsupport_iff_eventuallyEq.mp hz)]
    rfl
  have hz2 : ∀ z, z ∉ tsupport (fun y => a y • η y) →
      a z * _root_.extDeriv η z (fun i : Fin (n + 1) => b i) = 0 := by
    intro z hz
    exact congrArg (fun L : E [⋀^Fin (n + 1)]→L[ℝ] ℝ => L (fun i : Fin (n + 1) => b i))
      (smul_extDeriv_eq_zero_of_eventuallyEq ha.continuous.continuousAt
        (notMem_tsupport_iff_eventuallyEq.mp hz))
  have hi1 := hc1.integrable_of_hasCompactSupport (μ := b.addHaar)
    (HasCompactSupport.intro hc.isCompact hz1)
  have hi2 := hc2.integrable_of_hasCompactSupport (μ := b.addHaar)
    (HasCompactSupport.intro hc.isCompact hz2)
  refine ⟨hi1, hi2, ?_⟩
  have hsum : ∫ z, flatCovectorWedge (fderiv ℝ a z) (η z) (fun i : Fin (n + 1) => b i)
        ∂b.addHaar +
      ∫ z, a z * _root_.extDeriv η z (fun i : Fin (n + 1) => b i) ∂b.addHaar = 0 := by
    rw [← integral_add hi1 hi2, ← hS]
    exact integral_congr_ae (Eventually.of_forall fun z => (hsplit z).symm)
  linarith

end Flat

/-- The form `du ∧ β` of degree `n + 1`, for a smooth function `u` and a form `β` of degree
`n`: the wedge product of the exterior derivative of `u`, of degree `0 + 1`, with `β`,
followed by the order-preserving identification of `Fin (0 + 1 + n)` with `Fin (n + 1)`. -/
def differentialWedge
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] {n : ℕ}
    (u : C^∞⟮I, M; ℝ⟯) (β : DifferentialForm I M n) : DifferentialForm I M (n + 1) :=
  reindex (finCongr (by omega : 0 + 1 + n = n + 1))
    (wedge (exteriorDerivative (ofFunctionMap u)) β)

section Representative

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k n : ℕ}

/-- The coefficient function of the form `γ` in the chart at `x`: its value at `z` is the
value of `γ` at the point with coordinate `z`, read in the local trivialization at `x`. -/
def chartRepresentative (x : M) (γ : DifferentialForm I M k) (z : E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)) x
    ⟨(extChartAt I x).symm z, γ ((extChartAt I x).symm z)⟩).2

/-- The coefficient function of `u • β` is the product of `u`, read in the chart, with the
coefficient function of `β`. -/
theorem chartRepresentative_smul (x : M) (u : C^∞⟮I, M; ℝ⟯) (β : DifferentialForm I M k)
    (z : E) :
    chartRepresentative x (u • β) z =
      u ((extChartAt I x).symm z) • chartRepresentative x β z := by
  unfold chartRepresentative
  rw [continuousAlternatingMap_trivializationAt_apply,
    continuousAlternatingMap_trivializationAt_apply]
  ext v
  rfl

/-- At the centre of the chart, the coefficient function of a form is its value. -/
theorem chartRepresentative_self (x : M) (γ : DifferentialForm I M k) :
    chartRepresentative x γ ((extChartAt I x) x) = γ x := by
  have key : ∀ y : M, y = x →
      (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)) x
        ⟨y, γ y⟩).2 = (γ x : E [⋀^Fin k]→L[ℝ] ℝ) := by
    rintro y rfl
    exact trivializationAt_continuousAlternatingMap_self k y (γ y)
  exact key _ ((extChartAt I x).left_inv (mem_extChartAt_source x))

variable [BoundarylessManifold I M]

/-- The exterior derivative at `x` is the flat exterior derivative of the coefficient
function in the chart at `x`. -/
theorem exteriorDerivative_eq_extDeriv_chartRepresentative (γ : DifferentialForm I M k)
    (x : M) :
    (exteriorDerivative γ x : E [⋀^Fin (k + 1)]→L[ℝ] ℝ) =
      _root_.extDeriv (chartRepresentative x γ) ((extChartAt I x) x) :=
  exteriorDerivative_eq_extDeriv_chartAt γ x

omit [IsManifold I ∞ M] in
/-- The inverse of the extended chart at `x` is smooth at the image of `x`. -/
theorem contMDiffAt_extChartAt_symm_self [IsManifold I ∞ M] (x : M) :
    ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm ((extChartAt I x) x) :=
  (contMDiffOn_extChartAt_symm x).contMDiffAt (mem_interior_iff_mem_nhds.mp
    ((ModelWithCorners.isInteriorPoint_iff (I := I)).1 BoundarylessManifold.isInteriorPoint))

/-- The coefficient function of a form in the chart at `x` is differentiable at the image
of `x`. -/
theorem differentiableAt_chartRepresentative (γ : DifferentialForm I M k) (x : M) :
    DifferentiableAt ℝ (chartRepresentative x γ) ((extChartAt I x) x) := by
  have hγ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, γ y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
          (Bundle.Trivial M ℝ)))) x := γ.contMDiff x
  rw [contMDiffAt_section] at hγ
  have h := hγ.comp_of_eq (contMDiffAt_extChartAt_symm_self x)
    ((extChartAt I x).left_inv (mem_extChartAt_source x))
  exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)

/-- A smooth function, read in the chart at `x`, is differentiable at the image of `x`. -/
theorem differentiableAt_comp_extChartAt_symm (u : C^∞⟮I, M; ℝ⟯) (x : M) :
    DifferentiableAt ℝ (fun z => u ((extChartAt I x).symm z)) ((extChartAt I x) x) := by
  have h := (u.contMDiff x).comp_of_eq (contMDiffAt_extChartAt_symm_self x)
    ((extChartAt I x).left_inv (mem_extChartAt_source x))
  exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)

/-- The derivative of a smooth function read in the chart at `x`, at the image of `x`, is
its differential at `x`. -/
theorem fderiv_comp_extChartAt_symm (u : C^∞⟮I, M; ℝ⟯) (x : M) :
    fderiv ℝ (fun z => u ((extChartAt I x).symm z)) ((extChartAt I x) x) =
      (mvfderiv I (⇑u) x : E →L[ℝ] ℝ) := by
  have : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by norm_num)
  have hcx : (extChartAt I x).symm ((extChartAt I x) x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hci : (extChartAt I x) x ∈ interior (extChartAt I x).target :=
    (ModelWithCorners.isInteriorPoint_iff (I := I)).1 BoundarylessManifold.isInteriorPoint
  have hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u ((extChartAt I x).symm ((extChartAt I x) x)) := by
    rw [hcx]
    exact (u.contMDiff x).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm ((extChartAt I x) x) :=
    (contMDiffAt_extChartAt_symm_self x).mdifferentiableAt (by simp)
  have hS : (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm ((extChartAt I x) x) : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E := by
    rw [← mfderivWithin_of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.mp hci)
      (extChartAt_target_subset_range x))]
    exact mfderivWithin_range_extChartAt_symm
  have hfd : (fderiv ℝ (u ∘ (extChartAt I x).symm) ((extChartAt I x) x) : E →L[ℝ] ℝ) =
      (mfderiv I 𝓘(ℝ, ℝ) u ((extChartAt I x).symm ((extChartAt I x) x))).comp
        (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm ((extChartAt I x) x)) := by
    rw [← mfderiv_comp ((extChartAt I x) x) hu hs]
    exact (mfderiv_eq_fderiv (𝕜 := ℝ) (f := u ∘ (extChartAt I x).symm)
      (x := (extChartAt I x) x)).symm
  let G : M → (E →L[ℝ] ℝ) := fun p => mfderiv I 𝓘(ℝ, ℝ) u p
  have hG : G ((extChartAt I x).symm ((extChartAt I x) x)) = G x := congrArg G hcx
  change fderiv ℝ (u ∘ (extChartAt I x).symm) ((extChartAt I x) x) = _
  rw [hfd]
  ext v
  change G ((extChartAt I x).symm ((extChartAt I x) x))
    ((mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm ((extChartAt I x) x) : E →L[ℝ] E) v) = G x v
  rw [hS, hG]
  rfl

/-- The exterior derivative of a smooth function is, at each point, its differential. -/
theorem exteriorDerivative_ofFunctionMap_eq (u : C^∞⟮I, M; ℝ⟯) (x : M) :
    (exteriorDerivative (ofFunctionMap u) x : E [⋀^Fin (0 + 1)]→L[ℝ] ℝ) =
      ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (mvfderiv I (⇑u) x : E →L[ℝ] ℝ) := by
  have key : ∀ w : E,
      (exteriorDerivative (ofFunctionMap u) x : E [⋀^Fin (0 + 1)]→L[ℝ] ℝ) (fun _ => w) =
        mvfderiv I (⇑u) x w := fun w => exteriorDerivative_ofFunction_apply u.1 u.2 x w
  ext v
  have hv : v = fun _ : Fin (0 + 1) => v 0 := funext fun i =>
    congrArg v (Fin.eq_zero i)
  conv_lhs => rw [hv]
  exact key (v 0)

/-- At each point, `du ∧ β` is the wedge of the differential of `u` with the value of
`β`. -/
theorem differentialWedge_eq_flatCovectorWedge (u : C^∞⟮I, M; ℝ⟯) (β : DifferentialForm I M n)
    (x : M) :
    (differentialWedge u β x : E [⋀^Fin (n + 1)]→L[ℝ] ℝ) =
      flatCovectorWedge (mvfderiv I (⇑u) x : E →L[ℝ] ℝ) (β x : E [⋀^Fin n]→L[ℝ] ℝ) := by
  let G : (E [⋀^Fin (0 + 1)]→L[ℝ] ℝ) → E [⋀^Fin (n + 1)]→L[ℝ] ℝ := fun L =>
    ContinuousAlternatingMap.domDomCongr (finCongr (by omega : 0 + 1 + n = n + 1))
      (ContinuousAlternatingMap.wedgeProduct L (β x : E [⋀^Fin n]→L[ℝ] ℝ)
        (ContinuousLinearMap.mul ℝ ℝ))
  exact congrArg G (exteriorDerivative_ofFunctionMap_eq u x)

/-- **The value of `du ∧ β`** at a point, on tangent vectors:
`(du ∧ β)(v₀, …, vₙ) = ∑ᵢ (-1)^i du(vᵢ) β(v₀, …, v̂ᵢ, …, vₙ)`. -/
theorem differentialWedge_apply (u : C^∞⟮I, M; ℝ⟯) (β : DifferentialForm I M n) (x : M)
    (v : Fin (n + 1) → TangentSpace I x) :
    (differentialWedge u β x v : ℝ) =
      ∑ i : Fin (n + 1),
        (-1 : ℝ) ^ (i : ℕ) * (mvfderiv I (⇑u) x (v i) * (β x (i.removeNth v) : ℝ)) :=
  (congrArg (fun L : E [⋀^Fin (n + 1)]→L[ℝ] ℝ => L v)
    (differentialWedge_eq_flatCovectorWedge u β x)).trans (flatCovectorWedge_apply _ _ v)

/-- The scalar Leibniz rule at a point, in terms of the differential of the function. -/
theorem exteriorDerivative_smul_apply (u : C^∞⟮I, M; ℝ⟯) (β : DifferentialForm I M n)
    (x : M) :
    (exteriorDerivative (u • β) x : E [⋀^Fin (n + 1)]→L[ℝ] ℝ) =
      flatCovectorWedge (mvfderiv I (⇑u) x : E →L[ℝ] ℝ) (β x : E [⋀^Fin n]→L[ℝ] ℝ) +
        u x • (exteriorDerivative β x : E [⋀^Fin (n + 1)]→L[ℝ] ℝ) := by
  have hrep : chartRepresentative x (u • β) =
      fun z => u ((extChartAt I x).symm z) • chartRepresentative x β z :=
    funext fun z => chartRepresentative_smul x u β z
  rw [exteriorDerivative_eq_extDeriv_chartRepresentative, hrep,
    extDeriv_scalar_smul (differentiableAt_comp_extChartAt_symm u x)
      (differentiableAt_chartRepresentative β x),
    fderiv_comp_extChartAt_symm, chartRepresentative_self,
    ← exteriorDerivative_eq_extDeriv_chartRepresentative,
    (extChartAt I x).left_inv (mem_extChartAt_source x)]
  rfl

/-- **The scalar Leibniz rule**: `d(u • β) = du ∧ β + u • dβ` for a smooth function `u` and
a differential form `β` on a boundaryless manifold. -/
theorem exteriorDerivative_fun_smul (u : C^∞⟮I, M; ℝ⟯) (β : DifferentialForm I M n) :
    exteriorDerivative (u • β) = differentialWedge u β + u • exteriorDerivative β := by
  apply ContMDiffSection.ext
  intro x
  have h := exteriorDerivative_smul_apply u β x
  rw [← differentialWedge_eq_flatCovectorWedge] at h
  exact h

/-- If the product `u • β` vanishes near `x`, then in the chart at `x` the product of `u`
with the coefficient function of `β` vanishes near the image of `x`. -/
theorem eventuallyEq_smul_chartRepresentative_zero (u : C^∞⟮I, M; ℝ⟯)
    (β : DifferentialForm I M k) {x : M} (h : ∀ᶠ p in 𝓝 x, (u • β) p = 0) :
    (fun z => u ((extChartAt I x).symm z) • chartRepresentative x β z)
      =ᶠ[𝓝 ((extChartAt I x) x)] 0 := by
  have hc : (extChartAt I x) x ∈ interior (extChartAt I x).target :=
    (ModelWithCorners.isInteriorPoint_iff (I := I)).1 BoundarylessManifold.isInteriorPoint
  have hcont : ContinuousAt (extChartAt I x).symm ((extChartAt I x) x) :=
    (continuousOn_extChartAt_symm x).continuousAt (mem_interior_iff_mem_nhds.mp hc)
  have h' : ∀ᶠ p in 𝓝 ((extChartAt I x).symm ((extChartAt I x) x)), (u • β) p = 0 := by
    rwa [(extChartAt I x).left_inv (mem_extChartAt_source x)]
  filter_upwards [hcont.eventually h'] with z hz
  rw [← chartRepresentative_smul]
  unfold chartRepresentative
  rw [continuousAlternatingMap_trivializationAt_apply, hz]
  ext v
  rfl

/-- If the product `u • β` vanishes near a point, then `du ∧ β` vanishes at that point. -/
theorem differentialWedge_eq_zero_of_eventually (u : C^∞⟮I, M; ℝ⟯)
    (β : DifferentialForm I M n) {x : M} (h : ∀ᶠ p in 𝓝 x, (u • β) p = 0) :
    differentialWedge u β x = 0 := by
  have h0 := flatCovectorWedge_fderiv_eq_zero_of_eventuallyEq
    (differentiableAt_chartRepresentative β x).continuousAt
    (eventuallyEq_smul_chartRepresentative_zero u β h)
  rw [fderiv_comp_extChartAt_symm, chartRepresentative_self] at h0
  exact (differentialWedge_eq_flatCovectorWedge u β x).trans h0

/-- If the product `u • β` vanishes near a point, then `u • dβ` vanishes at that point. -/
theorem smul_exteriorDerivative_eq_zero_of_eventually (u : C^∞⟮I, M; ℝ⟯)
    (β : DifferentialForm I M n) {x : M} (h : ∀ᶠ p in 𝓝 x, (u • β) p = 0) :
    (u • exteriorDerivative β) x = 0 := by
  have h0 := smul_extDeriv_eq_zero_of_eventuallyEq
    (differentiableAt_comp_extChartAt_symm u x).continuousAt
    (eventuallyEq_smul_chartRepresentative_zero u β h)
  rw [← exteriorDerivative_eq_extDeriv_chartRepresentative,
    (extChartAt I x).left_inv (mem_extChartAt_source x)] at h0
  exact h0

end Representative

section Chart

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {k n : ℕ}

/-- If `u • β` vanishes off a compact subset `K` of a chart domain, then `du ∧ β` vanishes
at the points of the chart domain outside `K`. -/
theorem differentialWedge_eq_zero_of_notMem (e : OpenPartialHomeomorph M E) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ e.source) (u : C^∞⟮I, M; ℝ⟯) (β : DifferentialForm I M n)
    (h : ∀ x, x ∉ K → (u • β) x = 0) {x : M} (hx : x ∈ e.source) (hxK : x ∉ K) :
    differentialWedge u β x = 0 := by
  refine differentialWedge_eq_zero_of_eventually u β ?_
  filter_upwards [(isOpen_source_diff_of_isCompact e hK hKs).mem_nhds ⟨hx, hxK⟩] with p hp
  exact h p hp.2

/-- If `u • β` vanishes off a compact subset `K` of a chart domain, then `u • dβ` vanishes
at the points of the chart domain outside `K`. -/
theorem smul_exteriorDerivative_eq_zero_of_notMem (e : OpenPartialHomeomorph M E)
    {K : Set M} (hK : IsCompact K) (hKs : K ⊆ e.source) (u : C^∞⟮I, M; ℝ⟯)
    (β : DifferentialForm I M n) (h : ∀ x, x ∉ K → (u • β) x = 0) {x : M}
    (hx : x ∈ e.source) (hxK : x ∉ K) : (u • exteriorDerivative β) x = 0 := by
  refine smul_exteriorDerivative_eq_zero_of_eventually u β ?_
  filter_upwards [(isOpen_source_diff_of_isCompact e hK hKs).mem_nhds ⟨hx, hxK⟩] with p hp
  exact h p hp.2

variable [MeasurableSpace E] [BorelSpace E]

omit [BoundarylessManifold I M] in
/-- A top-degree form that vanishes at the points of a chart domain outside a compact
subset of it has an integrable chart coefficient. -/
theorem integrableOn_chartTopCoefficient_of_eq_zero_of_notMem (e : OpenPartialHomeomorph M E)
    (hes : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target) (b : Module.Basis (Fin k) ℝ E)
    (γ : DifferentialForm I M k) {K : Set M} (hK : IsCompact K) (hKs : K ⊆ e.source)
    (hγ : ∀ x ∈ e.source, x ∉ K → γ x = 0) :
    IntegrableOn (chartTopCoefficient e b γ) e.target b.addHaar := by
  have hKc : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have hKt : e '' K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hKs hx)
  have hcont : ContinuousOn (chartTopCoefficient e b γ) (e '' K) :=
    (contDiffOn_chartTopCoefficient e hes b γ).continuousOn.mono hKt
  have hint : IntegrableOn (chartTopCoefficient e b γ) (e '' K) b.addHaar :=
    hcont.integrableOn_compact hKc
  refine hint.of_forall_sdiff_eq_zero e.open_target.measurableSet fun z hz => ?_
  exact chartTopCoefficient_eq_zero e b γ
    (hγ _ (e.map_target hz.1) fun hzK => hz.2 ⟨e.symm z, hzK, e.right_inv hz.1⟩)

/-- **Weighted integration by parts in one chart.** If the product `u • β` of a smooth
function and a form of degree `n` vanishes off a compact subset of the domain of the chart
`e`, then the chart integrals of `du ∧ β` and of `u • dβ` are opposite. -/
theorem chartTopIntegral_differentialWedge_eq_neg (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source)
    (hes : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target) (b : Module.Basis (Fin (n + 1)) ℝ E)
    (u : C^∞⟮I, M; ℝ⟯) (β : DifferentialForm I M n) {K : Set M} (hK : IsCompact K)
    (hKs : K ⊆ e.source) (h : ∀ x, x ∉ K → (u • β) x = 0) :
    chartTopIntegral e b (differentialWedge u β) =
      -chartTopIntegral e b (u • exteriorDerivative β) := by
  have h1 := integrableOn_chartTopCoefficient_of_eq_zero_of_notMem e hes b
    (differentialWedge u β) hK hKs
    fun x hx hxK => differentialWedge_eq_zero_of_notMem e hK hKs u β h hx hxK
  have h2 := integrableOn_chartTopCoefficient_of_eq_zero_of_notMem e hes b
    (u • exteriorDerivative β) hK hKs
    fun x hx hxK => smul_exteriorDerivative_eq_zero_of_notMem e hK hKs u β h hx hxK
  have hS := chartTopIntegral_exteriorDerivative_eq_zero e he hes b (u • β) hK hKs h
  rw [exteriorDerivative_fun_smul] at hS
  have hadd : chartTopIntegral e b (differentialWedge u β + u • exteriorDerivative β) =
      chartTopIntegral e b (differentialWedge u β) +
        chartTopIntegral e b (u • exteriorDerivative β) := by
    unfold chartTopIntegral
    rw [← integral_add h1 h2]
    rfl
  rw [hadd] at hS
  linarith

/-- Zero and empty support: if `u • β` vanishes on the whole domain of a chart, the chart
integral of `du ∧ β` is zero. No smoothness of the chart is used. -/
theorem chartTopIntegral_differentialWedge_eq_zero (e : OpenPartialHomeomorph M E)
    (b : Module.Basis (Fin (n + 1)) ℝ E) (u : C^∞⟮I, M; ℝ⟯) (β : DifferentialForm I M n)
    (h : ∀ x ∈ e.source, (u • β) x = 0) :
    chartTopIntegral e b (differentialWedge u β) = 0 := by
  unfold chartTopIntegral
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
  refine chartTopCoefficient_eq_zero e b _ (differentialWedge_eq_zero_of_eventually u β ?_)
  filter_upwards [e.open_source.mem_nhds (e.map_target hz)] with p hp using h p hp

/-- Zero and empty support: if `u • β` vanishes on the whole domain of a chart, the chart
integral of `u • dβ` is zero. No smoothness of the chart is used. -/
theorem chartTopIntegral_smul_exteriorDerivative_eq_zero (e : OpenPartialHomeomorph M E)
    (b : Module.Basis (Fin (n + 1)) ℝ E) (u : C^∞⟮I, M; ℝ⟯) (β : DifferentialForm I M n)
    (h : ∀ x ∈ e.source, (u • β) x = 0) :
    chartTopIntegral e b (u • exteriorDerivative β) = 0 := by
  unfold chartTopIntegral
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
  refine chartTopCoefficient_eq_zero e b _
    (smul_exteriorDerivative_eq_zero_of_eventually u β ?_)
  filter_upwards [e.open_source.mem_nhds (e.map_target hz)] with p hp using h p hp

end Chart

section Atlas

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {n : ℕ}

/-- Weighted integration by parts for a chart of the maximal atlas of a manifold modelled on
the normed space itself. -/
theorem chartTopIntegral_differentialWedge_eq_neg_of_mem_maximalAtlas
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (b : Module.Basis (Fin (n + 1)) ℝ E) (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (β : DifferentialForm 𝓘(ℝ, E) M n) {K : Set M} (hK : IsCompact K) (hKs : K ⊆ e.source)
    (h : ∀ x, x ∉ K → (u • β) x = 0) :
    chartTopIntegral e b (differentialWedge u β) =
      -chartTopIntegral e b (u • exteriorDerivative β) :=
  chartTopIntegral_differentialWedge_eq_neg e (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) b u β hK hKs h

end Atlas

section DimensionZero

/-- A zero-dimensional space has no basis indexed by `Fin (n + 1)`: there is no form of top
degree `n + 1`, hence nothing to integrate by parts. -/
theorem isEmpty_basis_fin_succ_of_subsingleton (E : Type uE) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) [Subsingleton E] : IsEmpty (Module.Basis (Fin (n + 1)) ℝ E) :=
  ⟨fun b => b.ne_zero 0 (Subsingleton.elim _ _)⟩

end DimensionZero

end DifferentialForm

end DifferentialGeometry
