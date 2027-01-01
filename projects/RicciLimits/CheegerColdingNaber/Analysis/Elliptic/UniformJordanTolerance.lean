/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.HarmonicExteriorDistribution
import CheegerColdingNaber.Analysis.Elliptic.LocalHarmonicExteriorJordanNormalized
import CheegerColdingNaber.Geometry.Metric.UniformGradientGramDetIntegral
import CheegerColdingNaber.Analysis.Elliptic.UniformJordanEntries
import CheegerColdingNaber.Analysis.Elliptic.VariationCoefficient

/-! Normalized entire-domain variation in the original ambient volume. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A positive tolerance is chosen before the manifold, metric and maps.
Actual original-domain Gram-entry and Hessian errors below that tolerance
force the whole-domain Jordan variation below the prescribed target, provided
the fixed cutoff and relative-volume bounds hold. -/
theorem exists_pos_uniform_jordan_normalized_variation_lt
    (k : ℕ) {L D V θ : ℝ} (hL0 : 0 ≤ L) (hD : 0 ≤ D) (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (u : Fin k → M → ℝ)
    (_ : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (_ : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    (_ : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (_ : ricciBoundedBelowOn g U (-δ))
    (η : C^∞⟮I, M; ℝ⟯) {K : Set M} (_ : IsCompact K) (_ : K ⊆ U)
    (_ : tsupport (η : M → ℝ) ⊆ K) (_ : ∀ x, 0 ≤ η x)
    (_ : ∀ x, η x ≤ 1) (_ : ∀ x ∈ K, |ΔG g η x| ≤ D),
    letI : MeasurableSpace M := borel M
    ∀ (_ : (∑ a : Fin k, ∑ b : Fin k, ∫ x in K,
      |g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0|
        ∂riemannianVolumeMeasure I M g) ≤ δ * (riemannianVolumeMeasure I M g).real K)
    (_ : (∫ x in K, ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)
      ∂riemannianVolumeMeasure I M g) ≤ δ * (riemannianVolumeMeasure I M g).real K)
    {A : Set M} (_ : IsOpen A) (_ : EqOn (η : M → ℝ) (fun _ => 1) A)
    (_ : 0 < (riemannianVolumeMeasure I M g).real A)
    (_ : (riemannianVolumeMeasure I M g).real K ≤
      V * (riemannianVolumeMeasure I M g).real A),
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    letI : MeasurableSpace U := borel U
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖;
    let b := fun x => (k : ℝ) * δ * q x +
      L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x);
    ∃ P N : Measure U, P.Regular ∧ N.Regular ∧
      IsFiniteMeasureOnCompacts P ∧ IsFiniteMeasureOnCompacts N ∧ P ⟂ₘ N ∧
      N ≤ (riemannianVolumeMeasure I U (g.restrictOpen U)).withDensity
        (fun x : U => ENNReal.ofReal (b (x : M))) ∧
      N.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U)) = 0 ∧
      P.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U))
        (frontier {x : U | q (x : M) = 0})ᶜ = 0 ∧
      ((P + N) ((Subtype.val : U → M) ⁻¹' A)).toReal /
        (riemannianVolumeMeasure I M g).real A < θ ∧
      ∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x : U, q (x : M) * ΔG (g.restrictOpen U) φ x
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  obtain ⟨C, _, hbound⟩ := exists_nonneg_uniform_jordan_normalized_variation_bound_of_gram_entries
    (I := I) k hL0
  obtain ⟨δ, hδ, hδ1, hsmall⟩ := Real.exists_pos_harmonic_wedge_variation_coefficient_lt
    k L C D V hθ
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ g U u hu hharm hL hRic η K hK hKU hηK hη0 hη1 hΔ
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro hentries hhess A hA hηone hApos hvol
  obtain ⟨P, N, hPr, hNr, hPf, hNf, hPN, hN, hNs, hPs, hmass, ht⟩ :=
    hbound M g U u hu hharm (le_of_lt hδ) hL hRic η hK hKU hηK hη0 hη1
      hΔ hentries hhess hA hηone hApos hvol hD (le_of_lt hδ) (le_of_lt hδ)
  exact ⟨P, N, hPr, hNr, hPf, hNf, hPN, hN, hNs, hPs, hmass.trans_lt hsmall, ht⟩
end DifferentialGeometry
