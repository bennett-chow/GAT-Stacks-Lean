/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorJordan
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.CutoffJordanVariation
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorVariationEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalLaplacianSingularSupport
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LaplacianMeasure

/-! Quantitative bounds for the actual entire-domain harmonic-wedge variation. -/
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
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The whole-domain harmonic-wedge Jordan pair satisfies the explicit
Gram/Hessian variation bound on each inner open set with a supplied cutoff.
Both entire-domain measures are constructed from the original harmonic functions. -/
theorem exists_locallyFinite_jordan_harmonic_exterior_variation_le
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ a, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u a))
    (hharm : ∀ a x, laplacian (LeviCivita g) g (u a) x = 0)
    {L κ : ℝ} (hL0 : 0 ≤ L) (hκ : 0 ≤ κ)
    (hL : ∀ x a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (hRic : ricciBoundedBelowOn g univ (-κ))
    (η : C^∞⟮I, M; ℝ⟯) {K : Set M} (hK : IsCompact K)
    (hηK : tsupport (η : M → ℝ) ⊆ K) (hη0 : ∀ x, 0 ≤ η x)
    (hη1 : ∀ x, η x ≤ 1) {D ε τ : ℝ} (hΔ : ∀ x ∈ K, |ΔG g η x| ≤ D)
    (hgram : (∫ x in K, |Matrix.det (Matrix.of fun a b : Fin k =>
      g.inner x (gradFun g (u a) x) (gradFun g (u b) x)) - 1|
        ∂riemannianVolumeMeasure I M g) ≤ ε * (riemannianVolumeMeasure I M g).real K)
    (hhess : (∫ x in K, ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)
      ∂riemannianVolumeMeasure I M g) ≤ τ * (riemannianVolumeMeasure I M g).real K)
    {A : Set M} (hA : IsOpen A) (hηone : EqOn (η : M → ℝ) (fun _ => 1) A) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖;
    let b := fun x => (k : ℝ) * κ * q x +
      L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x);
    ∃ P N : Measure M, P.Regular ∧ N.Regular ∧
      IsFiniteMeasureOnCompacts P ∧ IsFiniteMeasureOnCompacts N ∧ P ⟂ₘ N ∧
      N ≤ (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (b x)) ∧
      N.singularPart (riemannianVolumeMeasure I M g) = 0 ∧
      P.singularPart (riemannianVolumeMeasure I M g) (frontier {x | q x = 0})ᶜ = 0 ∧
      (P + N) A ≤ ENNReal.ofReal
        ((D * ε + 2 * (k : ℝ) * κ * (1 + ε) +
          2 * L ^ (k - 2) * (k : ℝ) * τ) * (riemannianVolumeMeasure I M g).real K) ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let q : M → ℝ := fun x =>
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖
  obtain ⟨P, N, hPr, hNr, hPf, hNf, hPN, hN, hNs, hPs, ht⟩ :=
    exists_locallyFinite_jordan_harmonic_exterior_on_univ g u hu hharm hL0 hκ hL hRic
  let : P.Regular := hPr
  let : N.Regular := hNr
  obtain ⟨σ, _, _, _, _, hσmass, hσ⟩ :=
    exists_local_signed_measure_harmonic_exterior_variation_le_gram_hessian
      g u isOpen_univ (fun a => (hu a).contMDiffOn) (fun a x _ => hharm a x)
      hL0 hκ (fun x _ a => hL x a) hRic η hK (subset_univ _) hηK hη0 hη1 hΔ hgram hhess
  have hvar := (jordan_variation_restrict_eq_and_le_cutoff_laplacian
    g q hPN ht η hA hηone hσ).2
  exact ⟨P, N, hPr, hNr, hPf, hNf, hPN, hN, hNs, hPs, hvar.trans hσmass, ht⟩
end DifferentialGeometry
