/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalBallHigherOrder
import CheegerColdingNaber.Geometry.Metric.GradientComponentOperator
import Mathlib.MeasureTheory.Function.L2Space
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
/-- Actual vector-valued map data, an operator-norm bound and genuine L2
membership give both original-ball conclusions with one tolerance. All scalar
component bounds and original energy integrability are derived. -/
theorem exists_pos_original_ball_higher_order_estimates_of_memLp :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ {D θ : ℝ}, 0 ≤ D → 0 < θ →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (k : ℕ), k ≤ Module.finrank ℝ E →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (o : M),
    let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g o 2,
      isOpen_lt (continuous_riemannianEDist g o) continuous_const⟩
    ∀ (u : M → EuclideanSpace ℝ (Fin k))
    (_ : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ u U)
    (_ : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (fun y => u y a) x = 0)
    (_ : ∀ x ∈ U,
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      ‖(show TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin k) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) u x)‖ ≤ 1 + δ)
    (_ : ricciBoundedBelowOn g U (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)))
    (η : C^∞⟮I, M; ℝ⟯) (_ : HasCompactSupport (η : M → ℝ))
    (_ : tsupport (η : M → ℝ) ⊆ U)
    (_ : ∀ x, 0 ≤ η x) (_ : ∀ x, η x ≤ 1)
    (_ : ∀ x ∈ tsupport (η : M → ℝ), |ΔG g η x| ≤ D)
    (_ : EqOn (η : M → ℝ) (fun _ => 1) (riemannianBallOf g o (3 / 2))),
    letI : MeasurableSpace M := borel M
    ∀ (_ : ∀ a b : Fin k, MemLp (fun x =>
      g.inner x (gradFun g (fun y => u y a) x) (gradFun g (fun y => u y b) x) -
        if a = b then 1 else 0) 2 ((riemannianVolumeMeasure I M g).restrict U))
    (_ : ∀ a : Fin k, MemLp (fun x =>
      Real.sqrt (normSq0S g x 2 (hessTensorAt g (fun y => u y a) x)))
      2 ((riemannianVolumeMeasure I M g).restrict U))
    (_ : ∀ a b : Fin k, (∫ x in U,
      (g.inner x (gradFun g (fun y => u y a) x) (gradFun g (fun y => u y b) x) -
        if a = b then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real U)
    (_ : ∀ a : Fin k, 4 * (∫ x in U,
      normSq0S g x 2 (hessTensorAt g (fun y => u y a) x)
      ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real U),
    (∀ a : Fin k,
      let H := fun x => normSq0S g x 2 (hessTensorAt g (fun y => u y a) x) /
        Real.sqrt (normGradSqFun g (fun y => u y a) x) ^ (1 + α)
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
        fun a => mfderiv I 𝓘(ℝ, ℝ) (fun y => u y (Fin.castLE hℓ a)) x)‖;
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
  obtain ⟨α, hα, hα1, hchoose⟩ := exists_pos_original_ball_higher_order_estimates (I := I)
  refine ⟨α, hα, hα1, ?_⟩
  intro D θ hD hθ
  obtain ⟨δ, hδ, hδ1, hgood⟩ := hchoose hD hθ
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro k hk M _ _ _ _ _ _ _ g hg o
  dsimp only
  intro u hu hharm hL hRic η hηc hηU hη0 hη1 hΔ hηone
  let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g o 2,
    isOpen_lt (continuous_riemannianEDist g o) continuous_const⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hG2 hH2 hG hH
  have huc (a : Fin k) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => u y a) U :=
    (EuclideanSpace.proj a).contDiff.contMDiff.comp_contMDiffOn hu
  have hcomp (x : M) (hx : x ∈ U) (a : Fin k) :
      Real.sqrt (g.inner x (gradFun g (fun y => u y a) x)
        (gradFun g (fun y => u y a) x)) ≤ 1 + δ := by
    have hh := sqrt_inner_grad_component_le_norm_mfderiv g u
      ((hu.contMDiffAt (U.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)) a
    exact hh.trans (hL x hx)
  have hHi (a : Fin k) : IntegrableOn
      (fun x => normSq0S g x 2 (hessTensorAt g (fun y => u y a) x)) U
      (riemannianVolumeMeasure I M g) := by
    simpa only [Real.sq_sqrt (normSq0S_nonneg g _ _ _)] using! (hH2 a).integrable_sq
  exact hgood k hk M g hg o (fun a y => u y a) huc hharm hcomp hRic
    η hηc hηU hη0 hη1 hΔ hηone (fun a b => (hG2 a b).integrable_sq) hHi hG hH
end DifferentialGeometry
