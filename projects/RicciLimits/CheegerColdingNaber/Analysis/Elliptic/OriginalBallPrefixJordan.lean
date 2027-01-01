/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalPrefixJordan
import CheegerColdingNaber.Geometry.Comparison.HigherOrderBallVolume
import CheegerColdingNaber.Analysis.Elliptic.HarmonicExteriorDistribution
import CheegerColdingNaber.Analysis.Elliptic.LocalHarmonicExteriorJordanNormalized
import CheegerColdingNaber.Geometry.Metric.UniformGradientGramDetIntegral
import CheegerColdingNaber.Analysis.Elliptic.UniformJordanOuterErrors
import CheegerColdingNaber.Analysis.Elliptic.DegreeOneJordanAbsolute
import CheegerColdingNaber.Geometry.Metric.GradientGramSquareMean
import CheegerColdingNaber.Geometry.Metric.HessianIntegrability

/-! Normalized entire-domain variation in the original ambient volume. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Original B2/B3/2 balls have dimension-only variation tolerances for every
first-prefix wedge, conditional only on the supplied absolute-Laplacian cutoff
bound and explicit original-map component/error data. This does not construct
that geometric cutoff and does not silently choose a vector-gradient norm. -/
theorem exists_pos_original_ball_prefix_jordan_variation_lt
    {D θ : ℝ} (hD : 0 ≤ D) (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (k : ℕ), k ≤ Module.finrank ℝ E →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (o : M),
    let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g o 2,
      isOpen_lt (continuous_riemannianEDist g o) continuous_const⟩
    ∀ (u : Fin k → M → ℝ)
    (_ : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (_ : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    (_ : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ 1 + δ)
    (_ : ricciBoundedBelowOn g U (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)))
    (η : C^∞⟮I, M; ℝ⟯) (_ : HasCompactSupport (η : M → ℝ))
    (_ : tsupport (η : M → ℝ) ⊆ U)
    (_ : ∀ x, 0 ≤ η x) (_ : ∀ x, η x ≤ 1)
    (_ : ∀ x ∈ tsupport (η : M → ℝ), |ΔG g η x| ≤ D)
    (_ : EqOn (η : M → ℝ) (fun _ => 1) (riemannianBallOf g o (3 / 2))),
    letI : MeasurableSpace M := borel M
    ∀ (_ : ∀ a b : Fin k, IntegrableOn (fun x =>
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2)
        U (riemannianVolumeMeasure I M g))
    (_ : ∀ a : Fin k, IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g (u a) x))
      U (riemannianVolumeMeasure I M g))
    (_ : ∀ a b : Fin k, (∫ x in U,
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real U)
    (_ : ∀ a : Fin k, 4 * (∫ x in U, normSq0S g x 2 (hessTensorAt g (u a) x)
      ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real U),
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ k),
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    letI : MeasurableSpace U := borel U
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ ℓ (show Fin ℓ → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u (Fin.castLE hℓ a)) x)‖;
    ∃ P N : Measure U, P.Regular ∧ N.Regular ∧
      IsFiniteMeasureOnCompacts P ∧ IsFiniteMeasureOnCompacts N ∧ P ⟂ₘ N ∧
      N ≪ riemannianVolumeMeasure I U (g.restrictOpen U) ∧
      N.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U)) = 0 ∧
      P.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U))
        (frontier {x : U | q (x : M) = 0})ᶜ = 0 ∧
      ((P + N) ((Subtype.val : U → M) ⁻¹' riemannianBallOf g o (3 / 2))).toReal /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (3 / 2)) < θ ∧
      (ℓ = 1 → P.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U)) = 0) ∧
      ∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x : U, q (x : M) * ΔG (g.restrictOpen U) φ x
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  let C := hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) 2 /
    hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) (3 / 2)
  have hC : 0 < C := div_pos
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
  obtain ⟨δ, hδ, hδ1, hgood⟩ := exists_pos_uniform_original_prefix_jordan_variation_lt
    (I := I) (Module.finrank ℝ E) (L := 2) (V := C) (R := ((Module.finrank ℝ E - 1 : ℕ) : ℝ))
    (by norm_num) hD (Nat.cast_nonneg _) hC.le hθ
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro k hk M _ _ _ _ _ _ _ g hg o
  dsimp only
  intro u hu hharm hL hRic η hηc hηU hη0 hη1 hΔ hηone
  let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g o 2,
    isOpen_lt (continuous_riemannianEDist g o) continuous_const⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hGi hHi hG hH ℓ hℓ
  have hAK : riemannianBallOf g o (3 / 2) ⊆ tsupport (η : M → ℝ) := by
    intro x hx
    apply subset_tsupport
    change η x ≠ 0
    rw [hηone hx]
    exact one_ne_zero
  obtain ⟨_, hApos, _, hKA, hBK⟩ := higher_order_original_ball_volume_constants
    g hg o hδ1 hRic hAK hηU
  have hR : ricciBoundedBelowOn g U
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * δ)) := by
    simpa only [mul_neg] using! hRic
  exact hgood k hk M g U u hu hharm
    (fun x hx a => (hL x hx a).trans (by linarith)) hR
    η hηc hηU hηU Subset.rfl hη0 hη1 hΔ hGi hHi hG
    (fun a => by
      have hh := hH a
      have hc : 0 ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real U :=
        mul_nonneg (sq_nonneg _) measureReal_nonneg
      nlinarith)
    hBK (isOpen_lt (continuous_riemannianEDist g o) continuous_const)
    hηone hApos hKA ℓ hℓ
end DifferentialGeometry
