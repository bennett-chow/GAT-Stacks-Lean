/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.MixedHarmonicWeightedBound
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.RicciGradientIntegrability
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianIntegrability
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientIntegrability
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! Actual local mixed-Laplacian integrals controlled by diagonal energies. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}

/-- On a measurable subset of a compact smooth buffer, the original mixed
Laplacian is integrable and has an adjustable bound by the actual Hessian,
shifted Ricci and gradient energies. All integrability is derived locally. -/
theorem integral_abs_laplacian_inner_gradFun_le_weighted_energies
    [NeZero (Module.finrank ℝ E)] [IsFiniteMeasureOnCompacts μ]
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {S K U : Set M}
    (hS : MeasurableSet S) (hK : IsCompact K) (hU : IsOpen U)
    (hSK : S ⊆ K) (hKU : K ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hfh : ∀ y ∈ U, laplacian (LeviCivita g) g f y = 0)
    (hhh : ∀ y ∈ U, laplacian (LeviCivita g) g h y = 0)
    {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t) (hRic : ricciBoundedBelowOn g U (-κ)) :
    let Ef := normGradSqFun g f
    let Eh := normGradSqFun g h
    let Af := fun x => normSq0S g x 2 (hessTensorAt g f x) +
      (ricciTensor g x (gradFun g f x) (gradFun g f x) + κ * Ef x)
    let Ah := fun x => normSq0S g x 2 (hessTensorAt g h x) +
      (ricciTensor g x (gradFun g h x) (gradFun g h x) + κ * Eh x)
    let L := fun x => |laplacian (LeviCivita g) g
      (fun y => g.inner y (gradFun g f y) (gradFun g h y)) x|
    IntegrableOn L S μ ∧
      (∫ x in S, L x ∂μ) ≤ t⁻¹ * (∫ x in S, Af x ∂μ) +
        t * (∫ x in S, Ah x ∂μ) + κ * (∫ x in S, Ef x + Eh x ∂μ) := by
  dsimp only
  let Ef := normGradSqFun g f
  let Eh := normGradSqFun g h
  let Af := fun x => normSq0S g x 2 (hessTensorAt g f x) +
    (ricciTensor g x (gradFun g f x) (gradFun g f x) + κ * Ef x)
  let Ah := fun x => normSq0S g x 2 (hessTensorAt g h x) +
    (ricciTensor g x (gradFun g h x) (gradFun g h x) + κ * Eh x)
  let L := fun x => |laplacian (LeviCivita g) g
    (fun y => g.inner y (gradFun g f y) (gradFun g h y)) x|
  have hEf : IntegrableOn Ef S μ := integrableOn_inner_gradFun_of_contMDiffOn g hU hK hKU hSK
    (hf.of_le (by simp)) (hf.of_le (by simp))
  have hEh : IntegrableOn Eh S μ := integrableOn_inner_gradFun_of_contMDiffOn g hU hK hKU hSK
    (hh.of_le (by simp)) (hh.of_le (by simp))
  have hAf : IntegrableOn Af S μ :=
    (integrableOn_normSq_hessTensorAt_of_contMDiffOn g hU hK hKU hSK hf).add
      ((integrableOn_ricci_grad_pair_of_contMDiffOn g hU hK hKU hSK hf hf).add
        (hEf.const_mul κ))
  have hAh : IntegrableOn Ah S μ :=
    (integrableOn_normSq_hessTensorAt_of_contMDiffOn g hU hK hKU hSK hh).add
      ((integrableOn_ricci_grad_pair_of_contMDiffOn g hU hK hKU hSK hh hh).add
        (hEh.const_mul κ))
  have hL : IntegrableOn L S μ := by
    have hc := (contMDiffOn_laplacian_leviCivita g hU
      (contMDiffOn_inner_gradFun g hU hf hh)).continuousOn.abs.mono hKU
    exact (hc.integrableOn_compact hK).mono_set hSK
  refine ⟨hL, ?_⟩
  change (∫ x in S, L x ∂μ) ≤ t⁻¹ * (∫ x in S, Af x ∂μ) +
    t * (∫ x in S, Ah x ∂μ) + κ * (∫ x in S, Ef x + Eh x ∂μ)
  calc
    _ ≤ ∫ x in S, t⁻¹ * Af x + t * Ah x + κ * (Ef x + Eh x) ∂μ := by
      apply setIntegral_mono_on hL
        (((hAf.const_mul _).add (hAh.const_mul _)).add ((hEf.add hEh).const_mul _)) hS
      intro x hx
      exact abs_laplacian_inner_gradFun_le_weighted_energies
        g hU hf hh hfh hhh hκ ht hRic (hKU (hSK hx))
    _ = _ := by
      have hs := integral_add
        (f := fun x => t⁻¹ * Af x + t * Ah x) (g := fun x => κ * (Ef x + Eh x))
        ((hAf.const_mul t⁻¹).add (hAh.const_mul t)) ((hEf.add hEh).const_mul κ)
      have hs' := integral_add (f := fun x => t⁻¹ * Af x) (g := fun x => t * Ah x)
        (hAf.const_mul t⁻¹) (hAh.const_mul t)
      rw [hs, hs', integral_const_mul, integral_const_mul, integral_const_mul]
end DifferentialGeometry
