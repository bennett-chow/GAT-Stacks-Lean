/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorRegularMeasure
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExteriorRestriction

/-! Regular correction measures on the entire original open harmonic domain. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Locally smooth original harmonic maps construct a regular locally finite
correction measure on their entire open domain, with the original wedge and
Hessian fields and singular support on the original zero-set boundary. -/
theorem exists_regular_measure_harmonic_exterior_on_open
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (hharm : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    {L κ : ℝ} (hL0 : 0 ≤ L) (hκ : 0 ≤ κ)
    (hL : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (hRic : ricciBoundedBelowOn g U (-κ)) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    letI : MeasurableSpace U := borel U
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖;
    let b := fun x => (k : ℝ) * κ * q x +
      L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x);
    ∃ ν : Measure U, ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      (ν.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U)))
        (frontier {x : U | q (x : M) = 0})ᶜ = 0 ∧
      ∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x : U, q (x : M) * ΔG (g.restrictOpen U) φ x
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) +
          (∫ x : U, b (x : M) * φ x
            ∂riemannianVolumeMeasure I U (g.restrictOpen U)) = ∫ x, φ x ∂ν := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace I : U → Type _) :=
    ⟨(g.restrictOpen U).toRiemannianMetric⟩
  let f : Fin k → U → ℝ := fun a x => u a (x : M)
  have hf (a : Fin k) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f a) := by
    intro x
    exact contMDiffAt_subtype_iff.mpr ((hu a).contMDiffAt (U.isOpen.mem_nhds x.property))
  have hh (a : Fin k) (x : U) :
      laplacian (LeviCivita (g.restrictOpen U)) (g.restrictOpen U) (f a) x = 0 := by
    rw [laplacian_restrictOpen_of_contMDiffOn g U U.isOpen (hu a) x x.property]
    exact hharm a x x.property
  have hr : ricciBoundedBelowOn (g.restrictOpen U) univ (-κ) := by
    intro x _ v
    simp only [ricciTensor_restrictOpen, mfderiv_subtype_val_apply]
    exact hRic (x : M) x.property v
  have hgrad (a : Fin k) (x : U) :
      normGradSqFun (g.restrictOpen U) (f a) x = normGradSqFun g (u a) (x : M) :=
    normGradSqFun_restrictOpen_of_mdifferentiableAt g U x
      (((hu a).contMDiffAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt (by simp))
  have hLf (x : U) (a : Fin k) : Real.sqrt ((g.restrictOpen U).inner x
      (gradFun (g.restrictOpen U) (f a) x) (gradFun (g.restrictOpen U) (f a) x)) ≤ L := by
    change Real.sqrt (normGradSqFun (g.restrictOpen U) (f a) x) ≤ L
    rw [hgrad]
    exact hL (x : M) x.property a
  have hq (x : U) := norm_exterior_mfderiv_restrictOpen g U u hu x
  have hH (a : Fin k) (x : U) := normSq_hessTensorAt_restrictOpen_of_contMDiffOn g U (hu a) x
  obtain ⟨ν, hνr, hνf, hνs, hν⟩ :=
    exists_regular_measure_harmonic_exterior_on_univ (g.restrictOpen U) f hf hh hL0 hκ hLf hr
  dsimp only [f] at hνs hν
  simp only [hq, hH] at hνs hν
  exact ⟨ν, hνr, hνf, hνs, hν⟩
end DifferentialGeometry
