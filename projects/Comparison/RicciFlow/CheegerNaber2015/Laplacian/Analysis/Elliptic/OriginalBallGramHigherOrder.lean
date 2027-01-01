/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.OriginalBallGramPrefix
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.BoundedGradientGramIntegrability
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.OriginalBallRicciAlphaHessian
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HigherOrderBallVolume
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalHarmonicExteriorJordanNormalized
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.UniformGradientGramDetIntegral
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.UniformJordanOuterErrors
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.DegreeOneJordanAbsolute
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramSquareMean
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianIntegrability

/-! Normalized entire-domain variation in the original ambient volume. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- One positive exponent and one tolerance give both the scalar weighted
Hessian and every original-prefix Jordan estimate from only original Gram
errors on the same balls. The component gradient bound is fixed in advance;
Ricci control constructs the cutoff, and Bochner energy derives the Hessian
errors. No Hessian estimate or integrability assumption is supplied. -/
theorem exists_pos_original_ball_higher_order_of_gradient_gram_error
    (hn : 2 ≤ Module.finrank ℝ E) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ {L θ : ℝ}, 0 ≤ L → 0 < θ →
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
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (_ : ricciBoundedBelowOn g U (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ))),
    letI : MeasurableSpace M := borel M
    ∀ (_ : ∀ a b : Fin k, (∫ x in U,
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2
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
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨α, hα, hα1, hs⟩ :=
    exists_pos_original_ball_ricci_dimensional_alpha_hessian_lt (I := I) hn
  refine ⟨α, hα, hα1, ?_⟩
  intro L θ hL0 hθ
  obtain ⟨ds, hds, hds1, hscalar⟩ := hs hθ
  obtain ⟨dw, hdw, hdw1, hwedge⟩ :=
    exists_pos_original_ball_prefix_variation_of_gradient_gram_error (I := I) hn hL0 hθ
  let δ := min ds dw
  have hδ : 0 < δ := lt_min hds hdw
  have hδs : δ ≤ ds := min_le_left _ _
  have hδw : δ ≤ dw := min_le_right _ _
  refine ⟨δ, hδ, hδs.trans hds1, ?_⟩
  intro k hk M _ _ _ _ _ _ _ g hg o
  dsimp only
  intro u hu hharm hL hRic
  let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g o 2,
    isOpen_lt (continuous_riemannianEDist g o) continuous_const⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hG
  have hm := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 2)
  have hGi (a b : Fin k) := integrableOn_gradient_inner_sub_sq_of_bounded
    (μ := riemannianVolumeMeasure I M g) g U.isOpen hm.2.lt_top (hu a) (hu b) hL0
    (fun x hx => hL x hx a) (fun x hx => hL x hx b) (if a = b then 1 else 0)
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
      hAi hA
  · exact hwedge k hk M g hg o u hu hharm
      hL (hRicd hδw) (fun a b => (hG a b).trans (hsmall hδw))
end DifferentialGeometry
