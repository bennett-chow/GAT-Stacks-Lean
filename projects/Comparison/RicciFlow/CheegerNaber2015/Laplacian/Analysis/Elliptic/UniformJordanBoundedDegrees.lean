/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalHarmonicExteriorJordanNormalized
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.UniformGradientGramDetIntegral
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.UniformJordanSquareTolerance
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramSquareMean
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianIntegrability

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
/-- One positive tolerance works simultaneously for every exterior degree
up to a fixed bound. It is chosen before the degree, manifold, metric, domain
and harmonic maps, while geometric cutoff and volume-ratio bounds remain explicit. -/
theorem exists_pos_uniform_jordan_normalized_variation_lt_all_degrees
    (n : ℕ) {L D V θ : ℝ} (hL0 : 0 ≤ L) (hD : 0 ≤ D) (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (k : ℕ), k ≤ n →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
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
    ∀ (_ : ∀ a b : Fin k, (∫ x in K,
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real K)
    (_ : ∀ a : Fin k, (∫ x in K, normSq0S g x 2 (hessTensorAt g (u a) x)
      ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real K)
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
    ∃ P N : Measure U, P.Regular ∧ N.Regular ∧
      IsFiniteMeasureOnCompacts P ∧ IsFiniteMeasureOnCompacts N ∧ P ⟂ₘ N ∧
      N ≪ riemannianVolumeMeasure I U (g.restrictOpen U) ∧
      N.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U)) = 0 ∧
      P.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U))
        (frontier {x : U | q (x : M) = 0})ᶜ = 0 ∧
      ((P + N) ((Subtype.val : U → M) ⁻¹' A)).toReal /
        (riemannianVolumeMeasure I M g).real A < θ ∧
      ∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x : U, q (x : M) * ΔG (g.restrictOpen U) φ x
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  classical
  have hh (i : Fin (n + 1)) := exists_pos_uniform_jordan_normalized_variation_lt_of_square_mean
    (I := I) i.val (V := V) hL0 hD hθ
  choose ds hds hds1 hgood using hh
  let δ := Finset.univ.inf' Finset.univ_nonempty ds
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr (fun i _ => hds i)
  have hle (i : Fin (n + 1)) : δ ≤ ds i := Finset.inf'_le _ (Finset.mem_univ i)
  have hδ1 : δ ≤ 1 := (hle 0).trans (hds1 0)
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro k hk M _ _ _ _ _ g U u hu hharm hL hRic η K hK hKU hηK hη0 hη1 hΔ
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro hsquare hhess A hA hηone hApos hvol
  let i : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hRi : ricciBoundedBelowOn g U (-(ds i)) := by
    intro x hx v
    exact (mul_le_mul_of_nonneg_right (neg_le_neg (hle i))
      (metric_inner_self_nonneg g x v)).trans (hRic x hx v)
  have hsq : δ ^ 2 ≤ ds i ^ 2 := pow_le_pow_left₀ (le_of_lt hδ) (hle i) 2
  have he (a b : Fin k) : (∫ x in K,
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤ ds i ^ 2 * (riemannianVolumeMeasure I M g).real K :=
    (hsquare a b).trans (mul_le_mul_of_nonneg_right hsq measureReal_nonneg)
  have hH (a : Fin k) : (∫ x in K, normSq0S g x 2 (hessTensorAt g (u a) x)
      ∂riemannianVolumeMeasure I M g) ≤ ds i ^ 2 * (riemannianVolumeMeasure I M g).real K :=
    (hhess a).trans (mul_le_mul_of_nonneg_right hsq measureReal_nonneg)
  obtain ⟨P, N, hPr, hNr, hPf, hNf, hPN, hN, hNs, hPs, hmass, ht⟩ :=
    hgood i M g U u hu hharm hL hRi η hK hKU hηK hη0 hη1 hΔ he hH hA hηone hApos hvol
  exact ⟨P, N, hPr, hNr, hPf, hNf, hPN,
    (Measure.absolutelyContinuous_of_le hN).trans (withDensity_absolutelyContinuous _ _),
    hNs, hPs, hmass, ht⟩
end DifferentialGeometry
