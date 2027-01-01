/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Subsolution.Damping
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Analysis.Integration.Measure.MovingCompactSetIntegral

/-! # Removing damping from actual gradient energy -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Laplacian
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [I.Boundaryless] in
/-- Positive regularization does not affect the spatial gradient; removing
exponential damping costs only the upper time of the original slab. -/
theorem gradient_energy_le_regularized_damped
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    {a b t ℓ ε : ℝ} (hℓ : 0 ≤ ℓ) (ht : t ≤ b) :
    g.inner x (gradientFun g f x) (gradientFun g f x) ≤
      Real.exp (2 * ℓ * (b - a)) * g.inner x
        (gradientFun g (fun y => Real.exp (-ℓ * (t - a)) * (ε + f y)) x)
        (gradientFun g (fun y => Real.exp (-ℓ * (t - a)) * (ε + f y)) x) := by
  have hg : gradientFun g (fun y => Real.exp (-ℓ * (t - a)) * (ε + f y)) x =
      Real.exp (-ℓ * (t - a)) • gradientFun g f x := by
    change gradientFun g (Real.exp (-ℓ * (t - a)) • (fun y => ε + f y)) x = _
    rw [gradientFun_const_smul g _ (f := fun y => ε + f y) (mdifferentiableAt_const.add hf),
      gradientFun_add g (f := fun _ => ε) (h := f) mdifferentiableAt_const hf,
      gradientFun_const, zero_add]
  rw [hg]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have he : Real.exp (2 * ℓ * (b - a)) *
      (Real.exp (-ℓ * (t - a)) * Real.exp (-ℓ * (t - a))) =
      Real.exp (2 * ℓ * (b - t)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hfactor : 1 ≤ Real.exp (2 * ℓ * (b - t)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg (by norm_num) hℓ) (sub_nonneg.mpr ht))
  have hh := mul_le_mul_of_nonneg_right hfactor (metric_inner_self_nonneg g x (gradientFun g f x))
  rw [← he] at hh
  simpa only [one_mul, mul_assoc] using hh

variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual moving-volume gradient energy on a compact cylinder obeys
the same explicit damping-removal bound. All spatial and temporal integrability
is proved from qualitative regularity on that original compact cylinder. -/
theorem moving_gradient_energy_le_regularized_damped
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b c ℓ ε : ℝ} (hcb : c ≤ b) (hℓ : 0 ≤ ℓ)
    (hg : LocallySmoothOn g (Icc c b)) {K : Set M} (hK : IsCompact K)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc c b ×ˢ univ)) :
    (∫ t in c..b, ∫ x in K, (g t).inner x
      (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)
      ∂riemannianVolumeMeasure I M (g t)) ≤
      Real.exp (2 * ℓ * (b - a)) *
        (∫ t in c..b, ∫ x in K, (g t).inner x
          (gradientFun (g t) (fun y => Real.exp (-ℓ * (t - a)) * (ε + u t y)) x)
          (gradientFun (g t) (fun y => Real.exp (-ℓ * (t - a)) * (ε + u t y)) x)
          ∂riemannianVolumeMeasure I M (g t)) := by
  let v := fun t x => Real.exp (-ℓ * (t - a)) * (ε + u t x)
  have he : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => Real.exp (-ℓ * (z.1 - a))) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (contMDiff_fst.sub contMDiff_const))
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry v) (Icc c b ×ˢ univ) :=
    he.contMDiffOn.mul (contMDiffOn_const.add hu)
  have hreg (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry f) (Icc c b ×ˢ univ)) :=
    RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
      g hg.contMDiffOn hf
  have hc' (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry f) (Icc c b ×ˢ univ)) :=
    Integration.Measure.continuousOn_setIntegral_moving_volume_compact hg isCompact_Icc q hK
      (F := fun t x => (g t).inner x (gradientFun (g t) (f t) x)
        (gradientFun (g t) (f t) x))
      ((hreg f hf).continuousOn.mono (prod_mono_right (subset_univ K)))
  have hi (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry f) (Icc c b ×ˢ univ)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hcb).2 (hc' f hf).integrableOn_Icc
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hcb (hi u hu) ((hi v hv).const_mul _)
  intro t ht
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  have hslice (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry f) (Icc c b ×ˢ univ)) :=
    ((hreg f hf).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨ht, mem_univ x⟩)).integrableOn_compact hK
        (μ := riemannianVolumeMeasure I M (g t))
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hslice u hu) ((hslice v hv).const_mul _) hK.measurableSet
  intro x hx
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, mem_univ y⟩)
  exact gradient_energy_le_regularized_damped (g t) (hs.mdifferentiableAt (by simp)) hℓ ht.2

end RicciFlow.Analysis.Parabolic
