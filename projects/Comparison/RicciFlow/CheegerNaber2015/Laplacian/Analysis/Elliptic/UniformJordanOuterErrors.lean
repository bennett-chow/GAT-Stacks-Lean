/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalHarmonicExteriorJordanNormalized
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.UniformGradientGramDetIntegral
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.UniformJordanBoundedDegrees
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
/-- Original outer-domain integral errors restrict to the compact cutoff
region with a uniform loss. One positive tolerance works before choosing any
degree up to n, manifold or maps. All integrability and relative-volume inputs
are explicit; the Ricci error may have a fixed dimensional coefficient. -/
theorem exists_pos_uniform_jordan_variation_lt_of_outer_errors
    (n : ℕ) {L D V R W θ : ℝ} (hL0 : 0 ≤ L) (hD : 0 ≤ D)
    (hR : 0 ≤ R) (hW : 0 ≤ W) (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (k : ℕ), k ≤ n →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (u : Fin k → M → ℝ)
    (_ : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (_ : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    (_ : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (_ : ricciBoundedBelowOn g U (-(R * δ)))
    (η : C^∞⟮I, M; ℝ⟯) {B K : Set M} (_ : IsCompact K) (_ : K ⊆ U) (_ : K ⊆ B)
    (_ : tsupport (η : M → ℝ) ⊆ K) (_ : ∀ x, 0 ≤ η x)
    (_ : ∀ x, η x ≤ 1) (_ : ∀ x ∈ K, |ΔG g η x| ≤ D),
    letI : MeasurableSpace M := borel M
    ∀ (_ : ∀ a b : Fin k, IntegrableOn (fun x =>
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2)
        B (riemannianVolumeMeasure I M g))
    (_ : ∀ a : Fin k, IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g (u a) x))
      B (riemannianVolumeMeasure I M g))
    (_ : ∀ a b : Fin k, (∫ x in B,
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real B)
    (_ : ∀ a : Fin k, (∫ x in B, normSq0S g x 2 (hessTensorAt g (u a) x)
      ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real B)
    (_ : (riemannianVolumeMeasure I M g).real B ≤
      W * (riemannianVolumeMeasure I M g).real K)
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
  obtain ⟨t, ht, ht1, hgood⟩ := exists_pos_uniform_jordan_normalized_variation_lt_all_degrees
    (I := I) n (V := V) hL0 hD hθ
  let a := R + W + 1
  have ha1 : 1 ≤ a := by dsimp [a]; linarith
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  let δ := t / a
  have hδ : 0 < δ := div_pos ht ha
  have hδa : δ * a = t := div_mul_cancel₀ t (ne_of_gt ha)
  have hδt : δ ≤ t := by nlinarith [mul_nonneg (le_of_lt hδ) (sub_nonneg.mpr ha1)]
  have hRδ : R * δ ≤ t := by dsimp [a] at hδa; nlinarith [mul_nonneg hW hδ.le]
  have hWa : W ≤ a ^ 2 := by
    have hWa' : W ≤ a := by dsimp [a]; linarith
    nlinarith
  have hsq : δ ^ 2 * W ≤ t ^ 2 := by
    calc
      _ ≤ δ ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left hWa (sq_nonneg _)
      _ = t ^ 2 := by rw [← mul_pow, hδa]
  refine ⟨δ, hδ, hδt.trans ht1, ?_⟩
  intro k hk M _ _ _ _ _ g U u hu hharm hL hRic η B K hK hKU hKB hηK hη0 hη1 hΔ
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure I M g
  dsimp only
  intro hGi hHi hsquare hhess hvolB A hA hηone hApos hvol
  have hRi : ricciBoundedBelowOn g U (-t) := by
    intro x hx v
    exact (mul_le_mul_of_nonneg_right (neg_le_neg hRδ)
      (metric_inner_self_nonneg g x v)).trans (hRic x hx v)
  have hmass : δ ^ 2 * μ.real B ≤ t ^ 2 * μ.real K := by
    calc
      _ ≤ δ ^ 2 * (W * μ.real K) := mul_le_mul_of_nonneg_left hvolB (sq_nonneg _)
      _ = (δ ^ 2 * W) * μ.real K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq measureReal_nonneg
  have he (i j : Fin k) : (∫ x in K,
      (g.inner x (gradFun g (u i) x) (gradFun g (u j) x) - if i = j then 1 else 0) ^ 2 ∂μ) ≤
      t ^ 2 * μ.real K :=
    (setIntegral_mono_set (hGi i j) (Eventually.of_forall (fun _ => sq_nonneg _))
      (Eventually.of_forall hKB)).trans ((hsquare i j).trans hmass)
  have hH (i : Fin k) : (∫ x in K, normSq0S g x 2 (hessTensorAt g (u i) x) ∂μ) ≤
      t ^ 2 * μ.real K :=
    (setIntegral_mono_set (hHi i) (Eventually.of_forall (fun x => normSq0S_nonneg g x 2 _))
      (Eventually.of_forall hKB)).trans ((hhess i).trans hmass)
  exact hgood k hk M g U u hu hharm hL hRi η hK hKU hηK hη0 hη1 hΔ he hH
    hA hηone hApos hvol
end DifferentialGeometry
