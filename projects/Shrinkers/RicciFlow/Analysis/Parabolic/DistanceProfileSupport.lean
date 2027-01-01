/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: The DifferentialGeometry contributors, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalDissipation
import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile

/-!
# A distance-profile lower support with vanishing error

Adapted portions are Copyright 2026 The DifferentialGeometry contributors and
remain under Apache-2.0. The project header grants no additional license and
does not alter that existing license. See `licenses/DifferentialGeometry-Apache-2.0.txt`
and `licenses/DifferentialGeometry-NOTICE.txt` at the repository root.

The profile calculus follows the pinned Shi cutoff construction. Here the
unscaled distance has a lower heat-operator bound independent of its value.
The resulting error is O(1/w) + O(1/w²), which is retained explicitly.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.SmoothRiemannianMetric (metric_inner_smul_self)
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth nonnegative cutoff profiles turn actual distance upper supports
into lower supports with explicit gradient and heat errors. -/
theorem distanceProfile_lowerSupport
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    {T B w Csq : ℝ} (hw : 0 < w) (hB : 0 ≤ B) (hCsq : 0 ≤ Csq)
    (hsq : ∀ z, deriv CutoffProfile.value z ^ 2 ≤ Csq * CutoffProfile.value z)
    (d ρ : ℝ → M → ℝ) (t : ℝ) (x : M)
    (heq : ρ t x = d t x)
    (htime : DifferentiableWithinAt ℝ (fun s => ρ s x) (Icc 0 T) t)
    (hspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y)
    (hgrad : MDiffAt (T% fun y => gradientFun (G.metric t) (ρ t) y) x)
    (hunit : (G.metric t).inner x (gradientFun (G.metric t) (ρ t) x)
      (gradientFun (G.metric t) (ρ t) x) = 1)
    (hheat : -B ≤ parabolicOperatorWithDrift G T (fun _ _ => 0) ρ t x)
    (hupper : ∀ᶠ p in 𝓝[spacetimeSlab (M := M) T] (t, x), d p.1 p.2 ≤ ρ p.1 p.2) :
    Nonempty (ParabolicCutoffLowerSupportAt G T
      (Csq / w ^ 2 + CutoffProfile.derivBound * (B / w + 1 / w ^ 2))
      (fun s y => CutoffProfile.value (d s y / w)) t x) := by
  let u := fun s y => w⁻¹ * ρ s y
  let phi := fun s y => CutoffProfile.value (u s y)
  let ε := Csq / w ^ 2 + CutoffProfile.derivBound * (B / w + 1 / w ^ 2)
  have hCη := CutoffProfile.derivBound_nonneg
  have hu_time := htime.const_mul w⁻¹
  have hu_space : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y :=
    hspace.mono fun y hy => mdifferentiableAt_const.mul hy
  have hu_grad : MDiffAt (T% fun y => gradientFun (G.metric t) (u t) y) x :=
    mdifferentiableAt_gradientFun_const_mul (G.metric t) w⁻¹ hspace hgrad
  have hvalue : Differentiable ℝ CutoffProfile.value :=
    CutoffProfile.contDiff.differentiable (by simp)
  have hvalue' : DifferentiableAt ℝ (deriv CutoffProfile.value) (u t x) :=
    ((CutoffProfile.contDiff.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).deriv'
      (n := 1)).differentiable (by simp) _
  have hphi_time : DifferentiableWithinAt ℝ (fun s => phi s x) (Icc 0 T) t := by
    convert (hvalue (u t x)).comp_differentiableWithinAt t hu_time using 1
    rfl
  have hphi_space : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (phi t) y :=
    hu_space.mono fun y hy => (hvalue (u t y)).mdifferentiableAt.comp y hy
  have hphi_grad : MDiffAt (T% fun y => gradientFun (G.metric t) (phi t) y) x :=
    grad_comp_mdiffAt (G.metric t) hvalue hvalue' hu_space hu_grad
  have hgu : (G.metric t).inner x (gradientFun (G.metric t) (u t) x)
      (gradientFun (G.metric t) (u t) x) = 1 / w ^ 2 := by
    change (G.metric t).inner x (gradientFun (G.metric t) (w⁻¹ • ρ t) x)
      (gradientFun (G.metric t) (w⁻¹ • ρ t) x) = _
    rw [gradientFun_const_smul (G.metric t) w⁻¹ hspace.self_of_nhds,
      metric_inner_smul_self, hunit]
    ring
  refine ⟨{
    phi := phi
    eq_at := by dsimp [phi, u]; rw [heq]; congr 1; ring
    lower_nhds := ?_
    time_diff := hphi_time
    space_diff_nhds := hphi_space
    grad_diff := hphi_grad
    grad_sq_le := ?_
    parabolic_le := ?_ }⟩
  · filter_upwards [hupper] with p hp
    refine ⟨(CutoffProfile.mem_Icc _).1, ?_⟩
    apply CutoffProfile.antitone_value
    dsimp [u]
    rw [div_eq_mul_inv, mul_comm (d p.1 p.2)]
    exact mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hw.le)
  · have hgp : gradientFun (G.metric t) (phi t) x =
        deriv CutoffProfile.value (u t x) • gradientFun (G.metric t) (u t) x :=
      gradientFun_comp (G.metric t) (hvalue _) hu_space.self_of_nhds
    rw [hgp, metric_inner_smul_self, hgu]
    have hh := mul_le_mul_of_nonneg_right (hsq (u t x))
      (show 0 ≤ 1 / w ^ 2 by positivity)
    have hcost : Csq / w ^ 2 ≤ ε :=
      le_add_of_nonneg_right (by positivity)
    have hh' := mul_le_mul_of_nonneg_right hcost (CutoffProfile.mem_Icc (u t x)).1
    change _ ≤ ε * CutoffProfile.value (u t x)
    apply le_trans _ hh'
    convert hh using 1
    ring
  · have hpu := parabolic_smul_nhds (G := G) T (fun _ _ => 0) w⁻¹ ρ t x hspace hgrad
    have hcomp := parabolic_comp_nhds G T (fun _ _ => 0) u t x
      hvalue hvalue' hu_time hu_space hu_grad
    simp only [gradientAt] at hcomp
    rw [hgu] at hcomp
    change parabolicOperatorWithDrift G T (fun _ _ => 0) u t x =
      w⁻¹ * parabolicOperatorWithDrift G T (fun _ _ => 0) ρ t x at hpu
    rw [hpu] at hcomp
    have hneg := CutoffProfile.deriv_nonpos (u t x)
    have hb := mul_le_mul_of_nonpos_left hheat
      (mul_nonpos_of_nonpos_of_nonneg hneg (inv_nonneg.mpr hw.le))
    have hd₁ := (abs_le.mp (CutoffProfile.abs_deriv_le_derivBound (u t x))).1
    have hd₂ := (abs_le.mp (CutoffProfile.abs_deriv2_le_derivBound (u t x))).1
    have hb₁ := mul_le_mul_of_nonneg_right (neg_le_neg hd₁)
      (show 0 ≤ B / w from div_nonneg hB hw.le)
    have hb₂ := mul_le_mul_of_nonneg_right (neg_le_neg hd₂)
      (show 0 ≤ 1 / w ^ 2 by positivity)
    have hc : 0 ≤ Csq / w ^ 2 := by positivity
    change parabolicOperatorWithDrift G T (fun _ _ => 0) phi t x ≤ ε
    dsimp [ε]
    dsimp [phi] at *
    rw [div_eq_mul_inv B w] at hb₁ ⊢
    nlinarith only [hcomp, hb, hb₁, hb₂, hc]

end DifferentialGeometry.Analysis
