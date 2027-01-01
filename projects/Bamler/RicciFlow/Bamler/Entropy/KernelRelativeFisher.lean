/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelRelativeEntropy
import RicciFlow.Bamler.Entropy.KernelPotentialGradientEnergy
import RicciFlow.Geometry.Operator.Gradient.DifferenceControl

/-! # Actual two-kernel entropy and unequal-age Fisher estimates -/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- The actual logarithmic ratio gradient is the difference of normalized potentials. -/
theorem gradient_log_kernel_ratio_eq_potential_difference
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s U V : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hsU : s < U) (hsV : s < V) (hUb : U ≤ b) (hVb : V ≤ b)
    (p q x : M) :
    gradientFun (g s) (fun y => Real.log (K p U y s / K q V y s)) x =
      gradientFun (g s) (kernelPotential g K s V q) x -
        gradientFun (g s) (kernelPotential g K s U p) x := by
  have hi := kernelPotential_contMDiff hK has hsU hUb p
  have hj := kernelPotential_contMDiff hK has hsV hVb q
  have he : (fun y => Real.log (K p U y s / K q V y s)) =
      fun y => kernelPotential g K s V q y - kernelPotential g K s U p y -
        ((Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (U - s)) -
          (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (V - s))) := by
    funext y
    dsimp only [kernelPotential]
    rw [Real.log_div (hK.positive s U has hsU hUb p y).ne'
      (hK.positive s V has hsV hVb q y).ne']
    ring
  rw [he, gradientFun_sub (g s)
    ((hj.sub hi).mdifferentiable (by simp)).mdifferentiableAt mdifferentiableAt_const,
    gradientFun_const, sub_zero,
    gradientFun_sub (g s) (hj.mdifferentiable (by simp)).mdifferentiableAt
      (hi.mdifferentiable (by simp)).mdifferentiableAt]

/-- Reference-kernel LSI retains the exact correction for unequal backward ages. -/
theorem kernel_relative_entropy_le_age_weighted_gradient_difference
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s U V : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsU : s < U) (hsV : s < V) (hUb : U ≤ b) (hVb : V ≤ b)
    (hSR : ∀ t ∈ Ioo s V, ∀ (x : M) (W : TangentSpace I x),
      -2 * ricciTensor (g t) x W W ≤ deriv (fun r => (g r).inner x W W) t)
    (p q : M) :
    let νi := conjugateKernelMeasure g K U p s
    let νj := conjugateKernelMeasure g K V q s
    let fi := kernelPotential g K s U p
    let fj := kernelPotential g K s V q
    let h := fun x => K p U x s / K q V x s
    (∫ x, h x * Real.log (h x) ∂νj) ≤
      2 * (∫ x, normGradSqFun (g s) (fun y => (U - s) * fi y - (V - s) * fj y) x
        ∂νi) / (V - s) +
      2 * (U - V) ^ 2 / ((U - s) * (V - s)) *
        (∫ x, (U - s) * normGradSqFun (g s) fi x ∂νi) := by
  let νi := conjugateKernelMeasure g K U p s
  let fi := kernelPotential g K s U p
  let fj := kernelPotential g K s V q
  let d := normGradSqFun (g s) fi
  let z := normGradSqFun (g s) (fun y => fj y - fi y)
  let e := normGradSqFun (g s) (fun y => (U - s) * fi y - (V - s) * fj y)
  let : IsProbabilityMeasure νi := hK.isProbabilityMeasure_conjugate has hsU.le hUb p
  have hi : ContMDiff I 𝓘(ℝ, ℝ) ∞ fi := kernelPotential_contMDiff hK has hsU hUb p
  have hj : ContMDiff I 𝓘(ℝ, ℝ) ∞ fj := kernelPotential_contMDiff hK has hsV hVb q
  have hid : Integrable d νi :=
    (normGradSqFun_contMDiff (g s) hi).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiz : Integrable z νi :=
    (normGradSqFun_contMDiff (g s) (hj.sub hi)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hes : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun y => (U - s) * fi y - (V - s) * fj y) :=
    (contMDiff_const.mul hi).sub (contMDiff_const.mul hj)
  have hie : Integrable e νi :=
    (normGradSqFun_contMDiff (g s) hes).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlog (x : M) :
      gradientFun (g s) (fun y => Real.log (K p U y s)) x -
          gradientFun (g s) (fun y => Real.log (K q V y s)) x =
        gradientFun (g s) (fun y => fj y - fi y) x := by
    rw [← hK.gradient_log_kernelRatio has hsU hsV hUb hVb p q x,
      gradient_log_kernel_ratio_eq_potential_difference hK has hsU hsV hUb hVb p q x]
    exact (gradientFun_sub (g s) (hj.mdifferentiable (by simp)).mdifferentiableAt
      (hi.mdifferentiable (by simp)).mdifferentiableAt).symm
  have hlsi := hK.kernelRelativeEntropy_le_fisher has hsU hsV hUb hVb p q hg hSR
  dsimp only at hlsi
  simp_rw [hlog] at hlsi
  change _ ≤ (V - s) * ∫ x, z x ∂νi at hlsi
  have hp (x : M) : (V - s) ^ 2 * z x ≤
      2 * ((U - V) ^ 2 * d x) + 2 * e x := by
    have h := scaled_normGradSqFun_le_of_difference (g s) (x := x)
      (hi.mdifferentiable (by simp)).mdifferentiableAt
      ((hj.sub hi).mdifferentiable (by simp)).mdifferentiableAt (U - V) (V - s)
    have he : (fun y => (U - V) * fi y - (V - s) * (fj y - fi y)) =
        fun y => (U - s) * fi y - (V - s) * fj y := by
      funext y
      ring
    rw [he] at h
    exact h
  have hm := integral_mono (hiz.const_mul ((V - s) ^ 2))
    (((hid.const_mul ((U - V) ^ 2)).const_mul 2).add (hie.const_mul 2)) hp
  simp only [Pi.add_apply] at hm
  rw [integral_add ((hid.const_mul ((U - V) ^ 2)).const_mul 2) (hie.const_mul 2)] at hm
  simp only [integral_const_mul] at hm
  have hτi : 0 < U - s := sub_pos.mpr hsU
  have hτj : 0 < V - s := sub_pos.mpr hsV
  calc
    _ ≤ (V - s) * ∫ x, z x ∂νi := hlsi
    _ ≤ (2 * (∫ x, e x ∂νi) + 2 * (U - V) ^ 2 * (∫ x, d x ∂νi)) / (V - s) := by
      apply (le_div_iff₀ hτj).mpr
      nlinarith only [hm]
    _ = _ := by
      dsimp only [e, d, fi, fj, νi]
      rw [integral_const_mul]
      field_simp [ne_of_gt hτi, ne_of_gt hτj]

/-- Actual Ricci evolution and a signed scalar floor bound own Fisher information and entropy. -/
theorem kernel_relative_entropy_and_fisher_le_of_scalar_lower
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s U V Rmin : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsV : s < V) (hVU : V ≤ U) (hUb : U ≤ b)
    (hflow : Ioo a U ⊆ J.regular) (hcarrier : Icc a U ⊆ J.carrier)
    (p q : M) (hR : ∀ x, Rmin ≤ metricScalarAt (S.base.metric s) x) :
    let g := S.base.metric
    let νi := conjugateKernelMeasure g K U p s
    let νj := conjugateKernelMeasure g K V q s
    let fi := kernelPotential g K s U p
    let fj := kernelPotential g K s V q
    let h := fun x => K p U x s / K q V x s
    (∫ x, (U - s) * normGradSqFun (g s) fi x ∂νi) ≤
        (Module.finrank ℝ E : ℝ) / 2 - (U - s) * Rmin ∧
      (∫ x, h x * Real.log (h x) ∂νj) ≤
        2 * (∫ x, normGradSqFun (g s) (fun y => (U - s) * fi y - (V - s) * fj y) x
          ∂νi) / (V - s) +
        2 * (U - V) ^ 2 / ((U - s) * (V - s)) *
          ((Module.finrank ℝ E : ℝ) / 2 - (U - s) * Rmin) := by
  have hsU : s < U := hsV.trans_le hVU
  have hτi : 0 < U - s := sub_pos.mpr hsU
  have hτj : 0 < V - s := sub_pos.mpr hsV
  have hSR (r : ℝ) (hr : r ∈ Ioo s V) (x : M) (W : TangentSpace I x) :
      -2 * ricciTensor (S.base.metric r) x W W ≤
        deriv (fun t => (S.base.metric t).inner x W W) r := by
    have h := metricDerivAt S hS ⟨r, hflow ⟨has.trans_lt hr.1, hr.2.trans_le hVU⟩⟩ x W W
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric r) x (vec2 W W)) r at h
    simpa only [SolutionOn.family_metric, metricRicciAt_apply_eq_ricciTensor] using h.deriv.ge
  have hgE := kernelPotential_gradient_energy_le S hS hK hg has hsU hUb
    hflow hcarrier p hR
  have hF : (∫ x, (U - s) * normGradSqFun (S.base.metric s)
      (kernelPotential S.base.metric K s U p) x
      ∂conjugateKernelMeasure S.base.metric K U p s) ≤
        (Module.finrank ℝ E : ℝ) / 2 - (U - s) * Rmin := by
    rw [integral_const_mul]
    calc
      _ ≤ (U - s) * ((Module.finrank ℝ E : ℝ) / (2 * (U - s)) - Rmin) :=
        mul_le_mul_of_nonneg_left hgE hτi.le
      _ = _ := by field_simp [ne_of_gt hτi]
  have hH := kernel_relative_entropy_le_age_weighted_gradient_difference hK hg
    has hsU hsV hUb (hVU.trans hUb) hSR p q
  refine ⟨hF, hH.trans ?_⟩
  have hc : 0 ≤ 2 * (U - V) ^ 2 / ((U - s) * (V - s)) :=
    div_nonneg (by positivity) (mul_pos hτi hτj).le
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hF hc)

end RicciFlow.Bamler.Entropy
