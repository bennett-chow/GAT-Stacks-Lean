/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalHarmonicExteriorJordanNormalized
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.UniformGradientGramDetIntegral
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.UniformJordanSquareMean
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
/-- With fixed cutoff and volume-ratio bounds, a positive square-mean
error tolerance is chosen before every manifold and original harmonic family.
The conclusion concerns the entire-domain native Jordan variation. -/
theorem exists_pos_uniform_jordan_normalized_variation_lt_of_square_mean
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
  obtain ⟨C, _, hbound⟩ := exists_nonneg_uniform_jordan_normalized_variation_bound_of_square_mean
    (I := I) k hL0
  let F : ℝ → ℝ := fun δ =>
    V * (D * (C * ((k : ℝ) ^ 2 * δ)) + 2 * (k : ℝ) * δ * (1 + C * ((k : ℝ) ^ 2 * δ)) +
      2 * L ^ (k - 2) * (k : ℝ) * ((k : ℝ) * δ ^ 2))
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hc0 : ContinuousAt F 0 := hc.continuousAt
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp hc0 θ hθ
  let δ := min (r / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
  have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hb := h (x := δ) (by simpa [Real.dist_eq, abs_of_pos hδ] using hδr)
  have hz : F 0 = 0 := by simp [F]
  rw [hz, Real.dist_eq, sub_zero] at hb
  have hsmall : F δ < θ := (le_abs_self _).trans_lt hb
  refine ⟨δ, hδ, min_le_right _ _, ?_⟩
  intro M _ _ _ _ _ g U u hu hharm hL hRic η K hK hKU hηK hη0 hη1 hΔ
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro hsquare hhess A hA hηone hApos hvol
  obtain ⟨P, N, hPr, hNr, hPf, hNf, hPN, hN, hNs, hPs, hmass, ht⟩ :=
    hbound M g U u hu hharm (le_of_lt hδ) hL hRic η hK hKU hηK hη0 hη1
      hΔ hsquare hhess hA hηone hApos hvol hD (le_of_lt hδ)
  exact ⟨P, N, hPr, hNr, hPf, hNf, hPN, hN, hNs, hPs, hmass.trans_lt hsmall, ht⟩
end DifferentialGeometry
