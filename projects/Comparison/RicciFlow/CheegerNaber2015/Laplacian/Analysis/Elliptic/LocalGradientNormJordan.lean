/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormJordan
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalGradientNormL1Density

/-! Scalar absolutely continuous Jordan measures on the original harmonic open domain. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

/-- On the entire original open harmonic domain, the scalar gradient length
has native Jordan measures with no singular parts. It need not be smooth at
critical points, and no cutoff or global harmonic extension is required. -/
theorem exists_absolutelyContinuous_jordan_measures_gradient_norm_on_open
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g U (-κ)) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    letI : MeasurableSpace U := borel U
    let q := fun x => Real.sqrt (normGradSqFun g u x)
    let μ := riemannianVolumeMeasure I U (g.restrictOpen U)
    ∃ P N : Measure U, P.Regular ∧ N.Regular ∧
      IsFiniteMeasureOnCompacts P ∧ IsFiniteMeasureOnCompacts N ∧ P ⟂ₘ N ∧
      N ≤ μ.withDensity (fun x : U => ENNReal.ofReal (κ * q (x : M))) ∧
      P ≪ μ ∧ N ≪ μ ∧ P.singularPart μ = 0 ∧ N.singularPart μ = 0 ∧
      ∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x : U, q (x : M) * ΔG (g.restrictOpen U) φ x ∂μ) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let f : U → ℝ := fun x => u (x : M)
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := by
    intro x
    exact contMDiffAt_subtype_iff.mpr (hu.contMDiffAt (U.isOpen.mem_nhds x.property))
  have hh (x : U) : laplacian (LeviCivita (g.restrictOpen U)) (g.restrictOpen U) f x = 0 := by
    rw [laplacian_restrictOpen_of_contMDiffOn g U U.isOpen hu x x.property]
    exact hharm x x.property
  have hr : ricciBoundedBelowOn (g.restrictOpen U) univ (-κ) := by
    intro x _ v
    simp only [ricciTensor_restrictOpen, mfderiv_subtype_val_apply]
    exact hRic (x : M) x.property v
  have hgrad (x : U) : normGradSqFun (g.restrictOpen U) f x = normGradSqFun g u (x : M) :=
    normGradSqFun_restrictOpen_of_mdifferentiableAt g U x
      ((hu.contMDiffAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt (by simp))
  have ht := exists_absolutelyContinuous_jordan_measures_gradient_norm_of_harmonic
    (g.restrictOpen U) hf hh hκ hr
  dsimp only at ht ⊢
  simpa only [hgrad] using ht
end DifferentialGeometry
