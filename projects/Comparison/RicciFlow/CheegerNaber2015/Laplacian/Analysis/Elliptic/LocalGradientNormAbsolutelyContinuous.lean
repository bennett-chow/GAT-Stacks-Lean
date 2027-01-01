/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormAbsolutelyContinuous
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalWeightedHessian

/-! Scalar absolute continuity on the original open harmonic domain. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- A function smooth and harmonic only on its original open domain constructs
an absolutely continuous gradient-length Laplacian correction measure there.
The open submanifold uses the restricted original metric; the integrand is the
original ambient gradient energy, and no extension of the function is assumed. -/
theorem exists_absolutelyContinuous_measure_gradient_norm_on_open
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g U (-κ)) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    letI : MeasurableSpace U := borel U
    ∃ ν : Measure U, ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ν ≪ riemannianVolumeMeasure I U (g.restrictOpen U) ∧
      ν {x | normGradSqFun g u (x : M) = 0} = 0 ∧
      ∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x, Real.sqrt (normGradSqFun g u (x : M)) * ΔG (g.restrictOpen U) φ x
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) = (∫ x, φ x ∂ν) -
            κ * ∫ x, Real.sqrt (normGradSqFun g u (x : M)) * φ x
              ∂riemannianVolumeMeasure I U (g.restrictOpen U) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let f : U → ℝ := fun x => u x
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
  have hgrad (x : U) : normGradSqFun (g.restrictOpen U) f x =
      normGradSqFun g u (x : M) :=
    normGradSqFun_restrictOpen_of_mdifferentiableAt g U x
      ((hu.contMDiffAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt (by simp))
  obtain ⟨ν, hνr, hνf, hνac, hνcrit, hν⟩ :=
    exists_absolutelyContinuous_measure_laplacian_gradient_norm_of_harmonic
      (g.restrictOpen U) hf hh hκ hr
  simp only [hgrad] at hνcrit hν
  exact ⟨ν, hνr, hνf, hνac, hνcrit, hν⟩

end DifferentialGeometry
