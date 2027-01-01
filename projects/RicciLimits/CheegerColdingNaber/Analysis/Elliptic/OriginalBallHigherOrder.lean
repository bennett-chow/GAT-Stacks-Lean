/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalBallPrefixJordan
import CheegerColdingNaber.Analysis.Elliptic.OriginalBallAlphaHessian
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
/-- One positive exponent and one tolerance give both the scalar weighted
Hessian and every original-prefix Jordan estimate on the same original balls.
The absolute-Laplacian cutoff remains supplied uniform geometric data. -/
theorem exists_pos_original_ball_higher_order_estimates :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ {D θ : ℝ}, 0 ≤ D → 0 < θ →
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
    (∀ a : Fin k,
      let H := fun x => normSq0S g x 2 (hessTensorAt g (u a) x) /
        Real.sqrt (normGradSqFun g (u a) x) ^ (1 + α)
      IntegrableOn H (riemannianBallOf g o (3 / 2)) (riemannianVolumeMeasure I M g) ∧
        (∫ x in riemannianBallOf g o (3 / 2), H x ∂riemannianVolumeMeasure I M g) /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (3 / 2)) < θ) ∧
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
  obtain ⟨α, hα, hα1, hs⟩ := exists_pos_original_ball_dimensional_alpha_hessian_lt (I := I)
  refine ⟨α, hα, hα1, ?_⟩
  intro D θ hD hθ
  obtain ⟨ds, hds, hds1, hscalar⟩ := hs hD hθ
  obtain ⟨dw, hdw, hdw1, hwedge⟩ :=
    exists_pos_original_ball_prefix_jordan_variation_lt (I := I) hD hθ
  let δ := min ds dw
  have hδ : 0 < δ := lt_min hds hdw
  have hδs : δ ≤ ds := min_le_left _ _
  have hδw : δ ≤ dw := min_le_right _ _
  refine ⟨δ, hδ, hδs.trans hds1, ?_⟩
  intro k hk M _ _ _ _ _ _ _ g hg o
  dsimp only
  intro u hu hharm hL hRic η hηc hηU hη0 hη1 hΔ hηone
  let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g o 2,
    isOpen_lt (continuous_riemannianEDist g o) continuous_const⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hGi hHi hG hH
  have hRicd {d : ℝ} (hd : δ ≤ d) : ricciBoundedBelowOn g U
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-d)) := by
    intro x hx v
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (neg_le_neg hd) (Nat.cast_nonneg _))
      (metric_inner_self_nonneg g x v)).trans (hRic x hx v)
  have hsmall {d : ℝ} (hd : δ ≤ d) :
      δ ^ 2 * (riemannianVolumeMeasure I M g).real U ≤
        d ^ 2 * (riemannianVolumeMeasure I M g).real U :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hd 2) measureReal_nonneg
  constructor
  · intro a
    have hAi : IntegrableOn (fun x => (normGradSqFun g (u a) x - 1) ^ 2)
        U (riemannianVolumeMeasure I M g) := by
      simpa only [normGradSqFun_def, ite_eq_left rfl] using! hGi a a
    have hA : (∫ x in U, (normGradSqFun g (u a) x - 1) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤ ds ^ 2 * (riemannianVolumeMeasure I M g).real U := by
      simpa only [normGradSqFun_def, ite_eq_left rfl] using! (hG a a).trans (hsmall hδs)
    exact hscalar M g hg o (u a) (hu a) (hharm a) (hRicd hδs)
      η hηc hηU hη0 hη1 hΔ hηone hAi hA
  · exact hwedge k hk M g hg o u hu hharm
      (fun x hx a => (hL x hx a).trans (by linarith)) (hRicd hδw)
      η hηc hηU hη0 hη1 hΔ hηone hGi hHi
      (fun a b => (hG a b).trans (hsmall hδw))
      (fun a => (hH a).trans (hsmall hδw))
end DifferentialGeometry
