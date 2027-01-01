/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalHarmonicExteriorJordanNormalized
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.UniformGradientGramDetIntegral
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExteriorRestriction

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
/-- A single k,L constant converts aggregate original Gram-entry errors into
normalized whole-domain variation bounds on every manifold with the given model.
No metric, domain, cutoff, or manifold is chosen before the constant. -/
theorem exists_nonneg_uniform_jordan_normalized_variation_bound_of_gram_entries
    (k : ℕ) {L : ℝ} (hL0 : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (u : Fin k → M → ℝ)
    (_ : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (_ : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    {κ : ℝ} (_ : 0 ≤ κ)
    (_ : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (_ : ricciBoundedBelowOn g U (-κ))
    (η : C^∞⟮I, M; ℝ⟯) {K : Set M} (_ : IsCompact K) (_ : K ⊆ U)
    (_ : tsupport (η : M → ℝ) ⊆ K) (_ : ∀ x, 0 ≤ η x)
    (_ : ∀ x, η x ≤ 1) {D ε τ : ℝ} (_ : ∀ x ∈ K, |ΔG g η x| ≤ D),
    letI : MeasurableSpace M := borel M
    ∀ (_ : (∑ a : Fin k, ∑ b : Fin k, ∫ x in K,
      |g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0|
        ∂riemannianVolumeMeasure I M g) ≤ ε * (riemannianVolumeMeasure I M g).real K)
    (_ : (∫ x in K, ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)
      ∂riemannianVolumeMeasure I M g) ≤ τ * (riemannianVolumeMeasure I M g).real K)
    {A : Set M} (_ : IsOpen A) (_ : EqOn (η : M → ℝ) (fun _ => 1) A)
    (_ : 0 < (riemannianVolumeMeasure I M g).real A)
    {V : ℝ} (_ : (riemannianVolumeMeasure I M g).real K ≤
      V * (riemannianVolumeMeasure I M g).real A)
    (_ : 0 ≤ D) (_ : 0 ≤ ε) (_ : 0 ≤ τ),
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
    ∃ P N : Measure U, P.Regular ∧ N.Regular ∧
      IsFiniteMeasureOnCompacts P ∧ IsFiniteMeasureOnCompacts N ∧ P ⟂ₘ N ∧
      N ≤ (riemannianVolumeMeasure I U (g.restrictOpen U)).withDensity
        (fun x : U => ENNReal.ofReal (b (x : M))) ∧
      N.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U)) = 0 ∧
      P.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U))
        (frontier {x : U | q (x : M) = 0})ᶜ = 0 ∧
      ((P + N) ((Subtype.val : U → M) ⁻¹' A)).toReal /
        (riemannianVolumeMeasure I M g).real A ≤
        V * (D * (C * ε) + 2 * (k : ℝ) * κ * (1 + C * ε) +
          2 * L ^ (k - 2) * (k : ℝ) * τ) ∧
      ∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x : U, q (x : M) * ΔG (g.restrictOpen U) φ x
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  obtain ⟨C, hC, hdet⟩ := exists_nonneg_integral_gradient_gram_det_error_le_entries_uniform
    (I := I) k hL0
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ g U u hu hharm κ hκ hL hRic η K hK hKU hηK hη0 hη1 D ε τ hΔ
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro hentries hhess A hA hηone hApos V hvol hD hε hτ
  have hgram : (∫ x in K, |Matrix.det (Matrix.of fun a b : Fin k =>
      g.inner x (gradFun g (u a) x) (gradFun g (u b) x)) - 1|
      ∂riemannianVolumeMeasure I M g) ≤
      (C * ε) * (riemannianVolumeMeasure I M g).real K := by
    calc
      _ ≤ C * ∑ a, ∑ b, ∫ x in K,
          |g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0|
          ∂riemannianVolumeMeasure I M g :=
        hdet M g u U.isOpen hu hK hKU (fun x hx => hL x (hKU hx))
      _ ≤ C * (ε * (riemannianVolumeMeasure I M g).real K) :=
        mul_le_mul_of_nonneg_left hentries hC
      _ = _ := by ring
  exact exists_locallyFinite_jordan_harmonic_exterior_on_open_normalized_variation_le
    g U u hu hharm hL0 hκ hL hRic η hK hKU hηK hη0 hη1 hΔ hgram hhess
    hA hηone hApos hvol hD (mul_nonneg hC hε) hτ
end DifferentialGeometry
