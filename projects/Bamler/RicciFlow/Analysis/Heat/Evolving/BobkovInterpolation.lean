/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientComparison
import RicciFlow.Geometry.Operator.GaussianProfile
import RicciFlow.Geometry.Operator.Gradient.Composition
import RicciFlow.Geometry.Operator.Gradient.ParametricRegularity
import Mathlib.Tactic.LinearCombination
import RicciFlow.Geometry.Operator.SquareRoot
/-! # Differential identities for the Bobkov interpolation field

The squared field uses the actual Gaussian profile, evolving metric and heat
solution. Exact heat evolution retains the full Hessian and metric defect.
Only interior time derivatives occur. No heat-kernel existence is asserted.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold ProbabilityTheory
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual squared Bobkov interpolation field with terminal time `t`. -/
def bobkovSquaredField (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ)
    (u : ℝ → M → ℝ) (r : ℝ) (x : M) : ℝ :=
  standardGaussianProfile (u r x) ^ 2 + 2 * (t - r) *
    (g r).inner x (gradientFun (g r) (u r) x) (gradientFun (g r) (u r) x)

/-- Interior probability values keep the field positive through terminal time. -/
theorem bobkovSquaredField_pos (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ) {r t : ℝ} (hrt : r ≤ t) {x : M}
    (hx : u r x ∈ Ioo (0 : ℝ) 1) : 0 < bobkovSquaredField g t u r x := by
  unfold bobkovSquaredField
  exact add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (standardGaussianProfile_pos hx))
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hrt))
      (metric_inner_self_nonneg (g r) x _))

/-- The nonnegative square root of the actual squared interpolation field. -/
def bobkovField (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ)
    (u : ℝ → M → ℝ) (r : ℝ) (x : M) : ℝ :=
  Real.sqrt (bobkovSquaredField g t u r x)

/-- At terminal time the field is the actual Gaussian profile, also at its zero endpoints. -/
theorem bobkovField_terminal (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ) (t : ℝ) (x : M) :
    bobkovField g t u t x = standardGaussianProfile (u t x) := by
  unfold bobkovField bobkovSquaredField
  simp only [sub_self, mul_zero, zero_mul, add_zero]
  by_cases hx : u t x ∈ Ioo (0 : ℝ) 1
  · exact Real.sqrt_sq (standardGaussianProfile_pos hx).le
  · simp [standardGaussianProfile,hx]

variable [I.Boundaryless] [T2Space M]

omit [T2Space M] in
/-- Joint interior smoothness follows from the actual metric and scalar field. -/
theorem bobkovSquaredField_contMDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (hi : ∀ r ∈ Ioo s t, ∀ y, u r y ∈ Ioo (0 : ℝ) 1) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (bobkovSquaredField g t u)) (Ioo s t ×ˢ univ) := by
  have hP : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => standardGaussianProfile (u p.1 p.2) ^ 2)
      (Ioo s t ×ˢ univ) := by
    intro p hp
    exact ((contDiffOn_standardGaussianProfile.contDiffAt
      (isOpen_Ioo.mem_nhds (hi p.1 hp.1 p.2))).contMDiffAt.comp_contMDiffWithinAt p
        (hu p hp)).pow 2
  have hN := RicciFlow.Geometry.Metric.Parameter.contMDiffOn_gradient_norm_sq g isOpen_Ioo
    (hg.contMDiffOn.mono (fun p hp =>
      ⟨⟨has.trans hp.1.1.le,hp.1.2.le.trans htb⟩,hp.2⟩)) hu
  exact hP.add ((contMDiffOn_const.mul (contMDiffOn_const.sub contMDiffOn_fst)).mul hN)

/-- Sharp intrinsic gradient bound, including zero remaining time. -/
theorem bobkovSquaredField_gradient_bound (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ) {r t : ℝ} (hrt : r ≤ t)
    (hu : ContMDiff I 𝓘(ℝ) ∞ (u r)) {x : M} (hx : u r x ∈ Ioo (0 : ℝ) 1) :
    (g r).inner x (gradientFun (g r) (bobkovSquaredField g t u r) x)
      (gradientFun (g r) (bobkovSquaredField g t u r) x) ≤
      4 * bobkovSquaredField g t u r x *
        (gaussianQuantile 0 1 (u r x) ^ 2 *
          (g r).inner x (gradientFun (g r) (u r) x) (gradientFun (g r) (u r) x) +
          2 * (t-r) * normSq0S (g r) x 2 (hessTensorAt (g r) (u r) x)) := by
  have h := gradient_comp_sq_add_gradient_sq_le (g r) hu
    (hasDerivAt_standardGaussianProfile hx).differentiableAt
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hrt))
  rw [(hasDerivAt_standardGaussianProfile hx).deriv, neg_sq] at h
  exact h


/-- Exact interior heat evolution before imposing a curvature sign. -/
theorem bobkovSquaredField_heat_evolution
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t r : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (hr : r ∈ Ioo s t) (hi : ∀ y, u r y ∈ Ioo (0 : ℝ) 1)
    (hforward : ∀ y : M, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y) r)
    (x : M) :
    deriv (fun q => bobkovSquaredField g t u q x) r -
      laplacian (LeviCivita (g r)) (g r) (bobkovSquaredField g t u r) x =
      -2 * gaussianQuantile 0 1 (u r x) ^ 2 *
        (g r).inner x (gradientFun (g r) (u r) x) (gradientFun (g r) (u r) x) -
      4 * (t-r) * normSq0S (g r) x 2 (hessTensorAt (g r) (u r) x) -
      2 * (t-r) *
        (deriv (fun q => (g q).inner x (gradientFun (g r) (u r) x)
          (gradientFun (g r) (u r) x)) r +
          2 * ricciTensor (g r) x (gradientFun (g r) (u r) x)
            (gradientFun (g r) (u r) x)) := by
  let P := fun q y => standardGaussianProfile (u q y) ^ 2
  let N := fun q y => (g q).inner y (gradientFun (g q) (u q) y) (gradientFun (g q) (u q) y)
  have huf : ContMDiff I 𝓘(ℝ) ∞ (u r) := by
    rw [← contMDiffOn_univ]
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨hr,mem_univ y⟩)
  have hP : ContMDiff I 𝓘(ℝ) ∞ (P r) := by
    intro y
    have h := (contDiffOn_standardGaussianProfile.contDiffAt
      (isOpen_Ioo.mem_nhds (hi y))).comp_contMDiffAt (huf y)
    exact h.pow 2
  have hN : ContMDiff I 𝓘(ℝ) ∞ (N r) := by
    have h := normGradSqFun_contMDiff (g r) huf
    change ContMDiff I 𝓘(ℝ) ∞
      (fun y => (g r).inner y (gradFun (g r) (u r) y) (gradFun (g r) (u r) y)) at h
    simpa only [← gradient_eq_gradFun] using h
  have hNj := RicciFlow.Geometry.Metric.Parameter.contMDiffOn_gradient_norm_sq g isOpen_Ioo
    (hg.contMDiffOn.mono (fun p hp =>
      ⟨⟨has.trans hp.1.1.le,hp.1.2.le.trans htb⟩,hp.2⟩)) hu
  have hNt : DifferentiableAt ℝ (fun q => N q x) r := by
    have h := hNj.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun q (hq : q ∈ Ioo s t) => ⟨hq, mem_univ x⟩)
    exact (h.contDiffOn.contDiffAt (Ioo_mem_nhds hr.1 hr.2)).differentiableAt (by simp)
  have hPt := (hasDerivAt_standardGaussianProfile_sq (hi x)).comp r (hforward x)
  simp only [Function.comp_def] at hPt
  have hcoeff : HasDerivAt (fun q => 2 * (t-q)) (-2) r := by
    convert ((hasDerivAt_const r t).sub (hasDerivAt_id r)).const_mul 2 using 1 <;> norm_num
  have hd := hPt.add (hcoeff.mul hNt.hasDerivAt)
  simp only [Pi.add_def, Pi.mul_def] at hd
  have hscaled : ContMDiff I 𝓘(ℝ) ∞ (fun y => 2*(t-r)*N r y) :=
    contMDiff_const.mul hN
  have hLap := laplacian_add_at (LeviCivita (g r)) (g r)
    (Eventually.of_forall (hP.mdifferentiable (by simp)))
    (Eventually.of_forall (hscaled.mdifferentiable (by simp)))
    (gradientFun_mdiffAt (g r) hP x) (gradientFun_mdiffAt (g r) hscaled x)
  have hscale : laplacian (LeviCivita (g r)) (g r) (fun y => 2*(t-r)*N r y) x =
      2*(t-r)*laplacian (LeviCivita (g r)) (g r) (N r) x :=
    laplacian_const_smul (LeviCivita (g r)) (g r) (2*(t-r))
      (hN.mdifferentiable (by simp)) (gradientFun_mdiffAt (g r) hN x)
  have hp := heat_standardGaussianProfile_sq (g r) (huf.of_le (by simp)) (hi x) (hforward x)
  have hn := heat_gradient_sq_evolution hg has htb u hu hr hforward x
  change deriv (fun q => P q x + 2*(t-q)*N q x) r -
    laplacian (LeviCivita (g r)) (g r) (fun y => P r y + 2*(t-r)*N r y) x = _
  rw [hd.deriv,hLap,hscale]
  dsimp only [P,N] at *
  rw [hPt.deriv] at hp
  linear_combination hp + 2 * (t-r) * hn
omit [T2Space M] in
/-- The positive interpolation field is jointly smooth at interior times. -/
theorem bobkovField_contMDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (hi : ∀ r ∈ Ioo s t, ∀ y, u r y ∈ Ioo (0 : ℝ) 1) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (bobkovField g t u)) (Ioo s t ×ˢ univ) := by
  have hF := bobkovSquaredField_contMDiffOn hg has htb u hu hi
  intro p hp
  exact (Real.contDiffAt_sqrt (bobkovSquaredField_pos g u hp.1.2.le
    (hi p.1 hp.1 p.2)).ne').contMDiffAt.comp_contMDiffWithinAt p (hF p hp)

/-- On a super-Ricci background the actual Bobkov field is a heat subsolution. -/
theorem bobkovField_subsolution
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t r : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (hi : ∀ q ∈ Ioo s t, ∀ y, u q y ∈ Ioo (0 : ℝ) 1)
    (hr : r ∈ Ioo s t)
    (hforward : ∀ y : M, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y) r)
    (hSR : ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    deriv (fun q => bobkovField g t u q x) r -
      laplacian (LeviCivita (g r)) (g r) (bobkovField g t u r) x ≤ 0 := by
  have hF := bobkovSquaredField_contMDiffOn hg has htb u hu hi
  have hFs : ContMDiff I 𝓘(ℝ) ∞ (bobkovSquaredField g t u r) := by
    rw [← contMDiffOn_univ]
    exact hF.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨hr,mem_univ y⟩)
  have hFt : DifferentiableAt ℝ (fun q => bobkovSquaredField g t u q x) r := by
    have h := hF.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun q (hq : q ∈ Ioo s t) => ⟨hq, mem_univ x⟩)
    exact (h.contDiffOn.contDiffAt (Ioo_mem_nhds hr.1 hr.2)).differentiableAt (by simp)
  have hpos := bobkovSquaredField_pos g u hr.2.le (hi r hr x)
  apply (heat_sqrt_nonpos_iff (g r) (hFs.of_le (by simp)) hpos hFt).mpr
  have hus : ContMDiff I 𝓘(ℝ) ∞ (u r) := by
    rw [← contMDiffOn_univ]
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨hr,mem_univ y⟩)
  have hgrad := bobkovSquaredField_gradient_bound g u hr.2.le hus (hi r hr x)
  have hheat := bobkovSquaredField_heat_evolution hg has htb u hu hr (hi r hr) hforward x
  have hdefect := hSR x (gradientFun (g r) (u r) x)
  have hD : 0 ≤ deriv (fun q => (g q).inner x (gradientFun (g r) (u r) x)
      (gradientFun (g r) (u r) x)) r +
      2 * ricciTensor (g r) x (gradientFun (g r) (u r) x)
        (gradientFun (g r) (u r) x) := by linarith
  have hmul := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (sub_nonneg.mpr hr.2.le)) hD
  have hbox : deriv (fun q => bobkovSquaredField g t u q x) r -
      laplacian (LeviCivita (g r)) (g r) (bobkovSquaredField g t u r) x ≤
      -2 * (gaussianQuantile 0 1 (u r x) ^ 2 *
        (g r).inner x (gradientFun (g r) (u r) x) (gradientFun (g r) (u r) x) +
        2 * (t-r) * normSq0S (g r) x 2 (hessTensorAt (g r) (u r) x)) := by
    rw [hheat]
    nlinarith only [hmul]
  have hh := mul_le_mul_of_nonneg_left hbox
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpos.le)
  nlinarith only [hh,hgrad]
end RicciFlow.Analysis.Heat.Evolving
