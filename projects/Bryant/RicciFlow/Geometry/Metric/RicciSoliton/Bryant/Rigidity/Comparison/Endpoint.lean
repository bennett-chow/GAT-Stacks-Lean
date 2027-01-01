/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.DiscreteSubset
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Contact
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.MorseEstimate

/-! # The zero-shift endpoint

The local minimum principle only requires bounded drift. At a critical zero the
Morse estimate gives this bound and isolates the critical point. The Laplacian
inequality at the point itself follows from the trace bound for Ricci. -/

set_option autoImplicit false
noncomputable section

open Manifold BryantBlueprint Filter Set Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators

namespace BryantComparison

/-- Bound the drift energy when the numerator vanishes at least as fast as the gradient.
Lean's division by zero assigns the drift factor a value also at a critical point. -/
theorem drift_energy_le {N t C : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hC : 0 ≤ C)
    (hN : |N| ≤ C * Real.sqrt t) :
    (1 + 2 * N / (3 * t)) ^ 2 * t ≤ (1 + C) ^ 2 := by
  rcases eq_or_lt_of_le ht with ht₀ | htpos
  · rw [← ht₀, mul_zero]
    exact sq_nonneg _
  let q := Real.sqrt t
  have hq : 0 < q := Real.sqrt_pos.mpr htpos
  have hsq : q ^ 2 = t := Real.sq_sqrt ht
  have hq₁ : q ≤ 1 := by nlinarith only [hsq, ht₁, hq]
  have hdiv : |N / q| ≤ C := by
    rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
    exact hN
  have hbar : |q + (2 / 3) * (N / q)| ≤ 1 + C := by
    apply (abs_add_le _ _).trans
    rw [abs_of_pos hq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    linarith only [hdiv, hq₁, hC]
  have hrewrite : (1 + 2 * N / (3 * t)) ^ 2 * t = (q + (2 / 3) * (N / q)) ^ 2 := by
    rw [← hsq]
    field_simp
  rw [hrewrite, ← sq_abs (q + (2 / 3) * (N / q))]
  exact pow_le_pow_left₀ (abs_nonneg _) hbar 2

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} {φ : ℝ → ℝ}

omit [SigmaCompactSpace M] in
/-- Pointwise lower trace bound for the geometric Ricci norm in dimension four. -/
theorem trace_sq_div_four_le_ricci_norm (g : SmoothRiemannianMetric I₄ M) (x : M) :
    metricScalarAt g x ^ 2 / 4 ≤ normSq0S g x 2 (metricRicciAt g x) := by
  obtain ⟨b, hb⟩ := exists_frame g x (by simp [Euc])
  let A := ricciMatrix g x b
  have hn : 0 ≤ ∑ i, ∑ j, (A i j - if i = j then A.trace / 4 else 0) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [trace_deviation] at hn
  rw [← ricciMatrix_trace g x b hb, ← ricciMatrix_norm g x b hb]
  exact sub_nonneg.mp hn

omit [SigmaCompactSpace M] in
private theorem Local.comparison_ordinary_at_tip (hs : PositiveSolitonChart g f)
    (hφ : ContDiff ℝ ∞ φ) (p : M) (hcrit : gradFun g f p = 0) (hfp : f p = 0)
    (h₀ : φ 0 = 1) (hp : deriv φ 0 = -(1 / 2)) :
    let w := difference g f hφ
    laplacian (LeviCivita g) g w p +
      g.inner p (comparisonDrift g f φ p) (gradientFun g w p) ≤
      profilePotential φ (f p) * w p := by
  let w := difference g f hφ
  have hR := Local.scalar_eq_one_of_critical hs p hcrit
  have hnorm := trace_sq_div_four_le_ricci_norm g p
  rw [hR] at hnorm
  have hD := Local.laplacian_difference hs hφ p
  rw [weightedLaplacian_apply, hR, hfp, hp] at hD
  have hneg : gradFun g (⇑(-f)) p = -gradFun g f p :=
    Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) p)
  rw [hneg, hcrit, neg_zero, map_zero] at hD
  dsimp only
  rw [laplacian_levi_eq g w.contMDiff p]
  simp only [comparisonDrift, hcrit, smul_zero, map_zero, zero_apply, add_zero,
    difference_apply, hR, hfp, h₀, sub_self, mul_zero]
  change ΔG g w p ≤ 0
  change ΔG g w p - 0 = _ at hD
  linarith only [hD, hnorm]

omit [SigmaCompactSpace M] in
/-- A zero of the nonnegative normalized potential is critical. -/
theorem Local.gradient_zero_at_tip (hs : PositiveSolitonChart g f) (p : M) (hfp : f p = 0) :
    gradFun g f p = 0 := by
  have hmin : IsLocalMin (f : M → ℝ) p := Eventually.of_forall fun y => by
    change f p ≤ f y
    rw [hfp]
    exact hs.potential_nonneg y
  rw [← gradient_eq_gradFun]
  exact gradientFun_eq_zero_of_isLocalMin g hmin (f.contMDiff.mdifferentiable (by simp) p)

theorem gradient_zero_at_tip (hs : NormalizedSmoothSoliton g f) (p : M) (hfp : f p = 0) :
    gradFun g f p = 0 :=
  Local.gradient_zero_at_tip hs.toChart p hfp

omit [SigmaCompactSpace M] in
/-- At zero-shift contact every minimum of the normalized potential is Morse. -/
theorem Local.morse_at_tip (hs : PositiveSolitonChart g f)
    (hφ : ContDiff ℝ ∞ φ) (h₀ : φ 0 = 1) (hp : deriv φ 0 = -(1 / 2))
    (hcomp : ∀ y, φ (f y) ≤ metricScalarAt g y) (p : M) (hfp : f p = 0) :
    IsNondegenerateCriticalPointAt I₄ f p := by
  have hcrit : IsCriticalPointAt I₄ f p := by
    ext v
    rw [← inner_gradFun g f p v, Local.gradient_zero_at_tip hs p hfp, map_zero]
    rfl
  exact isNondegenerateCriticalPointAt_of_hessFun_eq_smul_metric g f p hcrit
    (c := 1 / 4) (by norm_num) (Local.hessian_eq_quarter_metric_at_tip hs hφ h₀ hp hcomp p hfp)

theorem morse_at_tip (hs : NormalizedSmoothSoliton g f)
    (hφ : ContDiff ℝ ∞ φ) (h₀ : φ 0 = 1) (hp : deriv φ 0 = -(1 / 2))
    (hcomp : ∀ y, φ (f y) ≤ metricScalarAt g y) (p : M) (hfp : f p = 0) :
    IsNondegenerateCriticalPointAt I₄ f p :=
  Local.morse_at_tip hs.toChart hφ h₀ hp hcomp p hfp

omit [SigmaCompactSpace M] in
/-- At a minimum of the normalized potential, zero-shift comparison gives equality
on an entire neighborhood. The Morse estimate is applied to the drift numerator. -/
theorem Local.critical_contact (hs : PositiveSolitonChart g f) (hφ : ContDiff ℝ ∞ φ)
    (h₀ : φ 0 = 1) (hp : deriv φ 0 = -(1 / 2)) (p : M) (hfp : f p = 0)
    (hcomp : ∀ y, φ (f y) ≤ metricScalarAt g y)
    (hODE : ∀ᶠ y in 𝓝 p, ProfileEquationAt φ (f y)) :
    ∀ᶠ y in 𝓝 p, metricScalarAt g y = φ (f y) := by
  let w := difference g f hφ
  let c (y : M) := profilePotential φ (f y)
  have hc : Continuous c := (continuous_profilePotential hφ).comp f.contMDiff.continuous
  have hcrit := Local.gradient_zero_at_tip hs p hfp
  have hnd := Local.morse_at_tip hs hφ h₀ hp hcomp p hfp
  have hR := Local.scalar_eq_one_of_critical hs p hcrit
  have hder : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  let n : C^∞⟮I₄, M; ℝ⟯ := ⟨fun y => metricScalarAt g y + 2 * deriv φ (f y),
    (metricScalar_smooth g).add (contMDiff_const.mul (hder.contMDiff.comp f.contMDiff))⟩
  have hn : n p = 0 := by
    change metricScalarAt g p + 2 * deriv φ (f p) = 0
    rw [hR, hfp, hp]
    norm_num
  obtain ⟨C, hC, hcontrol⟩ := bound_by_gradient_at_morse g f n p hnd hn
  have hw (y : M) : 0 ≤ w y := sub_nonneg.mpr (hcomp y)
  have hB : ∀ᶠ y in 𝓝 p,
      g.inner y (comparisonDrift g f φ y) (comparisonDrift g f φ y) ≤ (1 + C) ^ 2 := by
    filter_upwards [hcontrol] with y hy
    have hyR := hs.hamilton y
    have hq : g.inner y (gradFun g f y) (gradFun g f y) = 1 - metricScalarAt g y := by
      linarith only [hyR]
    have hq₀ : 0 ≤ 1 - metricScalarAt g y := by
      rw [← hq]
      exact metric_inner_self_nonneg g y _
    have hn' := hy.1
    rw [hq] at hn'
    rw [Local.comparisonDrift_normSq hs]
    exact drift_energy_le hq₀ (by linarith only [hs.scalar_pos y]) hC.le hn'
  have hL : ∀ᶠ y in 𝓝 p, laplacian (LeviCivita g) g w y +
      g.inner y (comparisonDrift g f φ y) (gradientFun g w y) ≤ (c p + 1) * w y := by
    filter_upwards [hcontrol, hODE, hc.continuousAt.tendsto.eventually_le_const
      (lt_add_one _)] with y hy hODEy hcy
    apply le_trans _ (mul_le_mul_of_nonneg_right hcy (hw y))
    by_cases hz : gradFun g f y = 0
    · have hyp := hy.2 hz
      subst y
      exact Local.comparison_ordinary_at_tip hs hφ p hcrit hfp h₀ hp
    · exact Local.comparison_ordinary hs hφ y hz hODEy
  have hw₀ : w p = 0 := by change metricScalarAt g p - φ (f p) = 0; rw [hR, hfp, h₀, sub_self]
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Euc 4) M
  have he := strong_minimum_near g (comparisonDrift g f φ) (c p + 1) _ w p hw₀ hw hB hL
  exact he.mono fun _ hy => sub_eq_zero.mp hy

theorem critical_contact (hs : NormalizedSmoothSoliton g f) (hφ : ContDiff ℝ ∞ φ)
    (h₀ : φ 0 = 1) (hp : deriv φ 0 = -(1 / 2)) (p : M) (hfp : f p = 0)
    (hcomp : ∀ y, φ (f y) ≤ metricScalarAt g y)
    (hODE : ∀ᶠ y in 𝓝 p, ProfileEquationAt φ (f y)) :
    ∀ᶠ y in 𝓝 p, metricScalarAt g y = φ (f y) :=
  Local.critical_contact hs.toChart hφ h₀ hp p hfp hcomp hODE

/-- The zero-shift scalar endpoint. An everywhere weak comparison is equality everywhere
when the profile has the Bryant initial slope, stays strictly below one away from the tip
and solves the profile equation on the positive half-line. -/
theorem zero_shift_scalar (hs : NormalizedSmoothSoliton g f) (hφ : ContDiff ℝ ∞ φ)
    (h₀ : φ 0 = 1) (hp : deriv φ 0 = -(1 / 2))
    (hstrict : ∀ s > 0, φ s < 1) (hODE : ∀ s > 0, ProfileEquationAt φ s)
    (hcomp : ∀ y, φ (f y) ≤ metricScalarAt g y) : ∀ y, metricScalarAt g y = φ (f y) := by
  let S := {y : M | metricScalarAt g y = φ (f y)}
  have hFp (y : M) : ProfileEquationAt φ (f y) := by
    rcases eq_or_lt_of_le (hs.2.2.2.2.2.1 y) with h | h
    · rw [← h]
      unfold ProfileEquationAt
      rw [h₀, hp]
      ring
    · exact hODE _ h
  have hclosed : IsClosed S :=
    isClosed_eq (metricScalar_smooth g).continuous (hφ.continuous.comp f.contMDiff.continuous)
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change metricScalarAt g x = φ (f x) at hx
    by_cases hz : gradFun g f x = 0
    · have hR := scalar_eq_one_of_critical hs x hz
      have hfx : f x = 0 := by
        by_contra hne
        have hlt := hstrict _ (lt_of_le_of_ne (hs.2.2.2.2.2.1 x) (Ne.symm hne))
        rw [← hx, hR] at hlt
        exact lt_irrefl _ hlt
      exact critical_contact hs hφ h₀ hp x hfx hcomp (Eventually.of_forall hFp)
    · exact regular_contact hs hφ x hz hx hcomp (Eventually.of_forall hFp)
  obtain ⟨p, hfp⟩ := hs.2.2.2.2.2.2.1
  have hz := gradient_zero_at_tip hs p hfp
  have hne : S.Nonempty := ⟨p, (scalar_eq_one_of_critical hs p hz).trans (hfp ▸ h₀.symm)⟩
  let _ : ConnectedSpace M := hs.1
  have hS : S = univ := (show IsClopen S from ⟨hclosed, hopen⟩).eq_univ hne
  exact fun y => (show y ∈ S by rw [hS]; trivial)

omit [SigmaCompactSpace M] in
/-- The minimum set of the potential is discrete under zero-shift comparison. -/
theorem Local.discrete_zero_set (hs : PositiveSolitonChart g f)
    (hφ : ContDiff ℝ ∞ φ) (h₀ : φ 0 = 1) (hp : deriv φ 0 = -(1 / 2))
    (hcomp : ∀ y, φ (f y) ≤ metricScalarAt g y) : IsDiscrete {p : M | f p = 0} := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hfp
  have hnd := Local.morse_at_tip hs hφ h₀ hp hcomp p hfp
  obtain ⟨_, _, hnear⟩ := bound_by_gradient_at_morse g f f p hnd hfp
  obtain ⟨U, hU, hopen, hpU⟩ := mem_nhds_iff.mp hnear
  refine ⟨U, hopen, ?_⟩
  ext y
  constructor
  · intro hy
    exact (hU hy.1).2 (Local.gradient_zero_at_tip hs y hy.2)
  · rintro rfl
    exact ⟨hpU, hfp⟩

theorem discrete_zero_set (hs : NormalizedSmoothSoliton g f)
    (hφ : ContDiff ℝ ∞ φ) (h₀ : φ 0 = 1) (hp : deriv φ 0 = -(1 / 2))
    (hcomp : ∀ y, φ (f y) ≤ metricScalarAt g y) : IsDiscrete {p : M | f p = 0} :=
  Local.discrete_zero_set hs.toChart hφ h₀ hp hcomp

omit [SigmaCompactSpace M] in
/-- Scalar equality forces the trace-free tangential Ricci block to vanish in every
adapted orthonormal frame, without a second appeal to the maximum principle. -/
theorem Local.shear_zero_of_scalar_equality (hs : PositiveSolitonChart g f)
    (hφ : ContDiff ℝ ∞ φ) (heq : ∀ y, metricScalarAt g y = φ (f y))
    (p : M) (hODE : ProfileEquationAt φ (f p)) (q : ℝ) (hq : 0 < q)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (hb : IsMetricOrthonormal g p b) (hX : gradFun g f p = q • b 0) :
    levelShear (ricciMatrix g p b) = 0 := by
  have hw : difference g f hφ = ContMDiffMap.const (0 : ℝ) := by
    ext y
    exact sub_eq_zero.mpr (heq y)
  have hE := Local.exact_comparison hs hφ p hODE q hq b hb hX
  dsimp only at hE
  rw [hw, weightedLaplacian_const] at hE
  have hd (v : TangentSpace I₄ p) : dEval (fun _ : M => 0) p v = 0 := by
    unfold dEval
    rw [mfderiv_const]
    rfl
  have hT : tangentEnergy (fun _ : M => 0) p b = 0 := by simp [tangentEnergy, hd]
  change 0 + _ * dEval (fun _ : M => 0) p (gradFun g f p) - _ * 0 =
    _ * (0 : ℝ) ^ 2 - _ * (dEval (fun _ : M => 0) p (gradFun g f p) / q ^ 2) ^ 2 -
      tangentEnergy (fun _ : M => 0) p b / q ^ 2 - 2 * shearEnergy g p b at hE
  rw [hd, hT] at hE
  have hzero : shearEnergy g p b = 0 := by simpa using hE
  let S := levelShear (ricciMatrix g p b)
  ext i j
  have hi (a : Fin 3) : 0 ≤ ∑ l, S a l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : S i j ^ 2 ≤ ∑ l, S i l ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (S i l)) (Finset.mem_univ j)
  have h₂ : (∑ l, S i l ^ 2) ≤ ∑ k, ∑ l, S k l ^ 2 :=
    Finset.single_le_sum (fun k _ => hi k) (Finset.mem_univ i)
  change (∑ k, ∑ l, S k l ^ 2) = 0 at hzero
  rw [hzero] at h₂
  change S i j = 0
  nlinarith only [h₁.trans h₂, sq_nonneg (S i j)]

theorem shear_zero_of_scalar_equality (hs : NormalizedSmoothSoliton g f)
    (hφ : ContDiff ℝ ∞ φ) (heq : ∀ y, metricScalarAt g y = φ (f y))
    (p : M) (hODE : ProfileEquationAt φ (f p)) (q : ℝ) (hq : 0 < q)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (hb : IsMetricOrthonormal g p b) (hX : gradFun g f p = q • b 0) :
    levelShear (ricciMatrix g p b) = 0 :=
  Local.shear_zero_of_scalar_equality hs.toChart hφ heq p hODE q hq b hb hX

end BryantComparison
