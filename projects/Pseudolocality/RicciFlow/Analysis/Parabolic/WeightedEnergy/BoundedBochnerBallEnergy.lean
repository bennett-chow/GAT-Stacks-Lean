/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.BochnerBallEnergy
import RicciFlow.Analysis.Integration.Measure.BoundedMovingCylinder
import RicciFlow.Analysis.Parabolic.WeightedEnergy.SignedBallGradientEnergy

/-! # Volume-normalized local Hessian energy from a gradient bound -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Flow
open DifferentialGeometry.Analysis.Parabolic.Energy
open DifferentialGeometry.Analysis.Laplacian
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The local actual gradient-square bound gives an explicit Hessian-energy
bound with the retained reference-ball volume. No noncollapse, injectivity or
curvature-derivative bound is assumed. -/
theorem bounded_bochner_ball_hessian_energy_le
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b c d τ C L S G : ℝ} (hflow : IsRicciFlowOn g (Icc a b))
    (hac : a < c) (hcτ : c < τ) (hτd : τ ≤ d) (hdb : d < b)
    (hC : 0 < C) (hL : 0 < L) (hS : 0 ≤ S) (hG : 0 ≤ G)
    (o : M) {r ρ R : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (hρR : ρ < R)
    (hK : IsCompact (riemannianClosedBallOf q o R))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x) t)
    (hbound : ∀ t ∈ Icc c d, ∀ x ∈ riemannianClosedBallOf q o R,
      normGradSqFun (g t) (u t) x ≤ G)
    (hlower : ∀ t ∈ Icc c d, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc c d, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hscalar : ∀ t ∈ Ioo c d, ∀ x ∈ riemannianClosedBallOf q o R,
      -S ≤ DifferentialGeometry.Geometry.Curvature.metricScalarAt (g t) x) :
    (∫ t in τ..d, ∫ x in riemannianClosedBallOf q o r,
      chartHessFrobeniusSq (g t) (u t) x ∂riemannianVolumeMeasure I M (g t)) ≤
      (4 * (C * (R - ρ)⁻¹ ^ 2) + S + 2 * (timeCutoffDerivConstant / (τ - c))) *
        ((d - c) * Real.sqrt (L ^ Module.finrank ℝ E) * G *
          (riemannianVolumeMeasure I M q).real (riemannianClosedBallOf q o R)) := by
  have hcd : c ≤ d := hcτ.le.trans hτd
  have hsub : Icc c d ⊆ Ioo a b := fun t ht => ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
  have hg := hflow.metric_local_extension.contMDiffOn.mono
    (prod_mono_left Ioo_subset_Icc_self)
  have hclosed := hflow.metric_local_extension.mono (hsub.trans Ioo_subset_Icc_self)
  have hF :=
    (RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
      g hg hu).continuousOn.mono (prod_mono hsub (subset_univ (riemannianClosedBallOf q o R)))
  have hmass := Integration.Measure.bounded_moving_cylinder_square_integral_le q g
    hcd hclosed hL hK (fun t x => Real.sqrt (normGradSqFun (g t) (u t) x))
    (Real.continuous_sqrt.comp_continuousOn hF) (A := Real.sqrt G)
    (fun t ht x hx => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hbound t ht x hx)) hupper
  simp only [Real.sq_sqrt (normGradSqFun_nonneg _ _ _), Real.sq_sqrt hG] at hmass
  have he := bochner_ball_hessian_energy_le q g hflow hac hcτ hτd hdb hC hL hS
    o hr hrρ hρR hK u hu heq hlower hupper hscalar
  have hcost : 0 ≤ 4 * (C * (R - ρ)⁻¹ ^ 2) + S +
      2 * (timeCutoffDerivConstant / (τ - c)) := by
    have htime := div_nonneg timeCutoffDerivConstant_nonneg (sub_nonneg.mpr hcτ.le)
    positivity
  exact he.trans (mul_le_mul_of_nonneg_left hmass hcost)

end RicciFlow.Analysis.Parabolic
