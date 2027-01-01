/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalGradientNormJordan
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExteriorDegreeOne
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.LocallyFiniteJordanUniqueness

/-! Every whole-domain degree-one harmonic-wedge Jordan pair has zero singular part. -/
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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The native Jordan pair for a degree-one original harmonic wedge is
absolutely continuous on the entire harmonic open domain, independent of
which construction produced it. Its positive and negative singular parts vanish. -/
theorem jordan_measures_degree_one_harmonic_exterior_absolutelyContinuous
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (u : Fin 1 → M → ℝ) (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (hharm : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g U (-κ)) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    letI : MeasurableSpace U := borel U
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ 1 (show Fin 1 → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖;
    let μ := riemannianVolumeMeasure I U (g.restrictOpen U)
    ∀ (P N : Measure U) [P.Regular] [N.Regular], P ⟂ₘ N →
      (∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x : U, q (x : M) * ΔG (g.restrictOpen U) φ x ∂μ) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N) →
      P ≪ μ ∧ N ≪ μ ∧ P.singularPart μ = 0 ∧ N.singularPart μ = 0 := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro P N _ _ hPN ht
  obtain ⟨P', N', hPr, hNr, _, _, hPN', _, hPac, hNac, hPs, hNs, ht'⟩ :=
    exists_absolutelyContinuous_jordan_measures_gradient_norm_on_open
      g U (hu 0) (hharm 0) hκ hRic
  let : P'.Regular := hPr
  let : N'.Regular := hNr
  have heq : P = P' ∧ N = N' := jordan_measures_eq_of_integral_eq_smooth_compact
    hPN hPN' (fun φ hφ => by
      rw [← ht φ hφ, ← ht' φ hφ]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        have hq := norm_exterior_mfderiv_degree_one_eq_gradient_length g u (x : M)
        simpa only using! congrArg (fun r : ℝ => r * ΔG (g.restrictOpen U) φ x) hq)
  rw [heq.1, heq.2]
  exact ⟨hPac, hNac, hPs, hNs⟩
end DifferentialGeometry
