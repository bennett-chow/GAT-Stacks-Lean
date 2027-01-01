/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MaximumPrinciple.ScaledDistanceSupport
import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak

/-! # Compact cutoff profile applied to a parabolic upper support -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem profile_operator_bound
    {B D H J a : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hH : 0 ≤ H) (hHJ : H ≤ J) {p e e' : ℝ}
    (hp : -B ≤ p) (he : e ≤ 0) (hebound : |e| ≤ D) (he'bound : |e'| ≤ D)
    (hB : 0 ≤ B) :
    e * (a * p) - e' * H ≤ D * (a * B + J) := by
  have hp' : -(a * B) ≤ a * p := by nlinarith [mul_le_mul_of_nonneg_left hp ha]
  have hfirst := mul_le_mul_of_nonpos_left hp' he
  have heb := (abs_le.mp hebound).1
  have he'b := (abs_le.mp he'bound).1
  have h1 : e * (a * p) ≤ D * (a * B) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ D + e) (mul_nonneg ha hB)]
  have h2 : -e' * H ≤ D * J := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ D + e') hH,
      mul_nonneg hD (sub_nonneg.mpr hHJ)]
  linarith

/-- A decreasing smooth cutoff profile converts an upper support into a lower
support with explicit parabolic and gradient-ratio errors. -/
theorem profile_lower_support
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    {T t a B J C : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hprofile : ∀ z : ℝ, (deriv DifferentialGeometry.Analysis.CutoffProfile.value z) ^ 2 ≤
      C * DifferentialGeometry.Analysis.CutoffProfile.value z)
    (x : M) (ρ d : ℝ → M → ℝ) (heq : ρ t x = d t x)
    (hupper : ∀ᶠ p in 𝓝[Icc 0 T ×ˢ (univ : Set M)] (t, x), d p.1 p.2 ≤ ρ p.1 p.2)
    (htime : DifferentiableWithinAt ℝ (fun s => ρ s x) (Icc 0 T) t)
    (hspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y)
    (hgrad : MDiffAt (T% fun y => gradientFun (G.metric t) (ρ t) y) x)
    (hnorm : (G.metric t).inner x (gradientFun (G.metric t) (ρ t) x)
      (gradientFun (G.metric t) (ρ t) x) ≤ J)
    (hop : -B ≤ parabolicOperatorWithDrift G T
      (fun _ y => (0 : TangentSpace I y)) ρ t x) :
    let φ := fun s y => DifferentialGeometry.Analysis.CutoffProfile.value (a * ρ s y)
    φ t x = DifferentialGeometry.Analysis.CutoffProfile.value (a * d t x) ∧
    (∀ᶠ p in 𝓝[Icc 0 T ×ˢ (univ : Set M)] (t, x),
      0 ≤ φ p.1 p.2 ∧
      φ p.1 p.2 ≤ DifferentialGeometry.Analysis.CutoffProfile.value (a * d p.1 p.2)) ∧
    DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 T) t ∧
    (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y) ∧
    MDiffAt (T% fun y => gradientFun (G.metric t) (φ t) y) x ∧
    parabolicOperatorWithDrift G T (fun _ y => (0 : TangentSpace I y)) φ t x ≤
      DifferentialGeometry.Analysis.CutoffProfile.derivBound * (a * B + a ^ 2 * J) ∧
    (G.metric t).inner x (gradientFun (G.metric t) (φ t) x)
      (gradientFun (G.metric t) (φ t) x) ≤ C * a ^ 2 * J * φ t x := by
  let u := fun s y => a * ρ s y
  let φ := fun s y => DifferentialGeometry.Analysis.CutoffProfile.value (u s y)
  have hv : Differentiable ℝ DifferentialGeometry.Analysis.CutoffProfile.value :=
    DifferentialGeometry.Analysis.CutoffProfile.contDiff.differentiable (by simp)
  have hv' : Differentiable ℝ (deriv DifferentialGeometry.Analysis.CutoffProfile.value) :=
    ((DifferentialGeometry.Analysis.CutoffProfile.contDiff.of_le
      (by decide : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).deriv' (n := 1)).differentiable
        (by simp)
  have hlin : Differentiable ℝ (fun q : ℝ => a * q) := differentiable_id.const_mul a
  have hlin' : Differentiable ℝ (deriv fun q : ℝ => a * q) := by
    have hh : (deriv fun q : ℝ => a * q) = fun _ => a :=
      funext fun q => (hasDerivAt_const_mul (x := q) a).deriv
    rw [hh]
    exact differentiable_const a
  have hut := htime.const_mul a
  have hus : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y := by
    filter_upwards [hspace] with y hy
    exact hy.const_smul a
  have hug : MDiffAt (T% fun y => gradientFun (G.metric t) (u t) y) x :=
    grad_comp_mdiffAt (G.metric t) hlin (hlin' (ρ t x)) hspace hgrad
  have hφt : DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 T) t := by
    with_unfolding_all exact (hv (u t x)).comp_differentiableWithinAt t hut
  have hφs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y := by
    filter_upwards [hus] with y hy
    exact (hv (u t y)).mdifferentiableAt.comp y hy
  have hφg : MDiffAt (T% fun y => gradientFun (G.metric t) (φ t) y) x :=
    grad_comp_mdiffAt (G.metric t) hv (hv' (u t x)) hus hug
  have hgu : gradientFun (G.metric t) (u t) x =
      a • gradientFun (G.metric t) (ρ t) x :=
    gradientFun_const_smul (G.metric t) a hspace.self_of_nhds
  have hgf : gradientFun (G.metric t) (φ t) x =
      deriv DifferentialGeometry.Analysis.CutoffProfile.value (u t x) •
        gradientFun (G.metric t) (u t) x :=
    gradientFun_comp (G.metric t) (hv (u t x)) hus.self_of_nhds
  have husq : (G.metric t).inner x (gradientFun (G.metric t) (u t) x)
      (gradientFun (G.metric t) (u t) x) ≤ a ^ 2 * J := by
    rw [hgu]
    simpa only [map_smul, smul_apply, smul_eq_mul, pow_two, mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left hnorm (sq_nonneg a)
  refine ⟨by dsimp only [φ, u]; rw [heq], ?_, hφt, hφs, hφg, ?_, ?_⟩
  · filter_upwards [hupper] with p hp
    exact ⟨(DifferentialGeometry.Analysis.CutoffProfile.mem_Icc _).1,
      DifferentialGeometry.Analysis.CutoffProfile.antitone_value
        (mul_le_mul_of_nonneg_left hp ha)⟩
  · have hc := parabolic_comp_nhds G T (fun _ y => (0 : TangentSpace I y))
      u t x hv (hv' (u t x)) hut hus hug
    have hs := parabolic_smul_nhds (G := G) T
      (fun _ y => (0 : TangentSpace I y)) a ρ t x hspace hgrad
    change parabolicOperatorWithDrift G T (fun _ y => (0 : TangentSpace I y)) φ t x = _
      at hc
    rw [hc, hs]
    exact profile_operator_bound ha DifferentialGeometry.Analysis.CutoffProfile.derivBound_nonneg
      (metric_inner_self_nonneg (G.metric t) x _) husq hop
      (DifferentialGeometry.Analysis.CutoffProfile.deriv_nonpos (u t x))
      (DifferentialGeometry.Analysis.CutoffProfile.abs_deriv_le_derivBound (u t x))
      (DifferentialGeometry.Analysis.CutoffProfile.abs_deriv2_le_derivBound (u t x)) hB
  · rw [hgf]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left husq
      (sq_nonneg (deriv DifferentialGeometry.Analysis.CutoffProfile.value (u t x)))
    have h2 := mul_le_mul_of_nonneg_right (hprofile (u t x)) (mul_nonneg (sq_nonneg a) hJ)
    nlinarith only [h1, h2]

end RicciFlow.Analysis.Parabolic
