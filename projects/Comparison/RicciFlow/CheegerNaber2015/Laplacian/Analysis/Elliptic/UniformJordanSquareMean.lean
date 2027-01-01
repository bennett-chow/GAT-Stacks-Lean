/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalHarmonicExteriorJordanNormalized
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.UniformGradientGramDetIntegral
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.UniformJordanEntries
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
/-- Separate square-mean errors of the actual original Gram entries and
Hessians control the entire-domain Jordan variation. The constant is chosen
before the manifold, metric, domain and maps. -/
theorem exists_nonneg_uniform_jordan_normalized_variation_bound_of_square_mean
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
    (_ : ∀ x, η x ≤ 1) {D δ : ℝ} (_ : ∀ x ∈ K, |ΔG g η x| ≤ D),
    letI : MeasurableSpace M := borel M
    ∀ (_ : ∀ a b : Fin k, (∫ x in K,
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real K)
    (_ : ∀ a : Fin k, (∫ x in K, normSq0S g x 2 (hessTensorAt g (u a) x)
      ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real K)
    {A : Set M} (_ : IsOpen A) (_ : EqOn (η : M → ℝ) (fun _ => 1) A)
    (_ : 0 < (riemannianVolumeMeasure I M g).real A)
    {V : ℝ} (_ : (riemannianVolumeMeasure I M g).real K ≤
      V * (riemannianVolumeMeasure I M g).real A)
    (_ : 0 ≤ D) (_ : 0 ≤ δ),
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
        V * (D * (C * ((k : ℝ) ^ 2 * δ)) + 2 * (k : ℝ) * κ * (1 + C * ((k : ℝ) ^ 2 * δ)) +
          2 * L ^ (k - 2) * (k : ℝ) * ((k : ℝ) * δ ^ 2)) ∧
      ∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x : U, q (x : M) * ΔG (g.restrictOpen U) φ x
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  obtain ⟨C, hC, hbound⟩ := exists_nonneg_uniform_jordan_normalized_variation_bound_of_gram_entries
    (I := I) k hL0
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ g U u hu hharm κ hκ hL hRic η K hK hKU hηK hη0 hη1 D δ hΔ
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  dsimp only
  intro hsquare hhess A hA hηone hApos V hvol hD hδ
  have hAK : A ⊆ K := by
    intro x hx
    apply hηK
    apply subset_tsupport
    change η x ≠ 0
    rw [hηone hx]
    exact one_ne_zero
  have hKpos : 0 < μ.real K := hApos.trans_le (measureReal_mono hAK hK.measure_lt_top.ne)
  have hentries := sum_integral_abs_gradient_gram_error_le_of_square_mean
    g u U.isOpen hu hK hKU hδ hKpos hsquare
  have hH : (∫ x in K, ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x) ∂μ) ≤
      ((k : ℝ) * δ ^ 2) * μ.real K := by
    rw [integral_finsetSum _ (fun a _ =>
      integrableOn_normSq_hessTensorAt_of_contMDiffOn g U.isOpen hK hKU (Subset.rfl) (hu a))]
    calc
      _ ≤ ∑ _a : Fin k, δ ^ 2 * μ.real K := Finset.sum_le_sum (fun a _ => hhess a)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  exact hbound M g U u hu hharm hκ hL hRic η hK hKU hηK hη0 hη1 hΔ
    hentries hH hA hηone hApos hvol hD (mul_nonneg (sq_nonneg _) hδ) (by positivity)
end DifferentialGeometry
