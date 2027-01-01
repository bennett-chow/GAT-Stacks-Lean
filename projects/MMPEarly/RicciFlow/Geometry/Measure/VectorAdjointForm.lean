/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.CovariantRegularity
import RicciFlow.Geometry.Metric.Family.CurvatureContinuity
import DifferentialGeometry.Geometry.Metric.Family.Stationary
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Physical adjoint form on a finite smooth vector core

The connection, Ricci and scalar-volume terms are retained in the actual
Riemannian integral. Locality and fixed compact support give the integral
domains; joint metric regularity gives operator-norm time continuity.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open MeasureTheory
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
omit [I.Boundaryless] [T2Space M] in
private theorem covariant_eq_zero_off_support (g₀ : SmoothRiemannianMetric I M)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {x : M}
    (hx : x ∉ tsupport (U : ∀ y, TangentSpace I y)) :
    (LeviCivita g₀).toFun U x = 0 := by
  have he := (LeviCivita g₀).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (U.contMDiff.mdifferentiable (by simp) x) (mdifferentiableAt_zeroSection ..)
    univ_mem (notMem_tsupport_iff_eventuallyEq.mp hx)
  change (LeviCivita g₀) U x = (LeviCivita g₀) 0 x at he
  simpa using he

private def vectorCovariantAt (g₀ : SmoothRiemannianMetric I M) (x : M) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[ℝ]
      (TangentSpace I x →ₗ[ℝ] TangentSpace I x) where
  toFun U := ((LeviCivita g₀).toFun U x).toLinearMap
  map_add' U W := by
    have he := (LeviCivita g₀).isCovariantDerivativeOnUniv.add
      (U.contMDiff.mdifferentiable (by simp) x) (W.contMDiff.mdifferentiable (by simp) x)
    exact congrArg ContinuousLinearMap.toLinearMap he
  map_smul' a U := by
    have he := (LeviCivita g₀).isCovariantDerivativeOnUniv.smul_const a
      (U.contMDiff.mdifferentiable (by simp) x)
    exact congrArg ContinuousLinearMap.toLinearMap he

private def vectorEvaluationAt (x : M) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[ℝ] TangentSpace I x where
  toFun U := U x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def vectorAdjointDensityBilin (g₀ : SmoothRiemannianMetric I M) (x : M) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[ℝ] ℝ :=
  ((MetricFiberData.hom (tangentMetricData g₀ x).metric
      (tangentMetricData g₀ x).metric).flat.toLinearMap.compl₁₂
        (vectorCovariantAt g₀ x) (vectorCovariantAt g₀ x) +
    (ricciTensorBilin g₀ x).compl₁₂ (vectorEvaluationAt x) (vectorEvaluationAt x)) +
      metricScalarAt g₀ x • (tangentMetricData g₀ x).metric.flat.toLinearMap.compl₁₂
        (vectorEvaluationAt x) (vectorEvaluationAt x)

private theorem vectorAdjointDensityBilin_apply (g₀ : SmoothRiemannianMetric I M)
    (U W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    vectorAdjointDensityBilin g₀ x U W =
      (MetricFiberData.hom (tangentMetricData g₀ x).metric
        (tangentMetricData g₀ x).metric).inner
        ((LeviCivita g₀).toFun U x).toLinearMap ((LeviCivita g₀).toFun W x).toLinearMap +
      ricciTensor g₀ x (U x) (W x) + metricScalarAt g₀ x * g₀.inner x (U x) (W x) := rfl
private theorem vectorAdjointDensityBilin_continuousOn (hg : MetricFamilySmoothOn D g)
    (U W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContinuousOn (fun p : ℝ × M => vectorAdjointDensityBilin (g p.1) p.2 U W)
      (D.regular ×ˢ (univ : Set M)) := by
  have he := (hg.covariantEnergyPair_jointContMDiffOn U W).continuousOn.comp
    (continuous_snd.prodMk continuous_fst).continuousOn
    (fun p (hp : p ∈ D.regular ×ˢ (univ : Set M)) => ⟨hp.2, hp.1⟩)
  have hm : ContinuousOn (fun p : ℝ × M => (g p.1).inner p.2 (U p.2) (W p.2))
      (D.regular ×ˢ (univ : Set M)) := by
    intro p hp
    have hp' := hg.pairSmoothAt (x := p.2) (D.regular_isOpen.mem_nhds hp.1) ![U, W]
    exact hp'.continuousAt.continuousWithinAt
  apply ((he.add (hg.ricciPair_continuousOn U W)).add
    (hg.metricScalar_continuousOn.mul hm)).congr
  intro p _
  exact (vectorAdjointDensityBilin_apply (g p.1) U W p.2).symm

private theorem vectorAdjointDensityBilin_zero_off_support
    (g₀ : SmoothRiemannianMetric I M)
    (U W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {x : M}
    (hx : x ∉ tsupport (U : ∀ y, TangentSpace I y)) :
    vectorAdjointDensityBilin g₀ x U W = 0 := by
  have hU0 : U x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
  rw [vectorAdjointDensityBilin_apply, covariant_eq_zero_off_support g₀ U hx, hU0,
    (ricciTensor g₀ x).map_zero₂ (W x), (g₀.inner x).map_zero₂ (W x)]
  simp [MetricFiberData.inner]

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem integrable_vectorAdjointDensityBilin
    (g₀ : SmoothRiemannianMetric I M)
    (U W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ y, TangentSpace I y)) :
    Integrable (fun x => vectorAdjointDensityBilin g₀ x U W)
      (riemannianVolumeMeasure I M g₀) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g₀) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g₀
  have hfamily := vectorAdjointDensityBilin_continuousOn
    (metricFamilySmoothOn_stationary g₀ (RealTimeInterval.univ 0)) U W
  have hc : Continuous (fun x => vectorAdjointDensityBilin g₀ x U W) := by
    rw [← continuousOn_univ]
    apply hfamily.comp (f := fun x : M => ((0 : ℝ), x))
      (continuous_const.prodMk continuous_id).continuousOn
    intro x _
    exact ⟨by simp [RealTimeInterval.univ], mem_univ x⟩
  apply hc.integrable_of_hasCompactSupport
  exact HasCompactSupport.intro hU
    (fun x hx => vectorAdjointDensityBilin_zero_off_support g₀ U W hx)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The actual weak form of the reversed-time adjoint vector operator on a finite smooth core. -/
def vectorAdjointForm (g₀ : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ
    (fun u v => ∫ x, vectorAdjointDensityBilin g₀ x (J u) (J v)
      ∂riemannianVolumeMeasure I M g₀)
    (fun u₁ u₂ v => by
      simp only [J.map_add, map_add, LinearMap.add_apply]
      exact integral_add (integrable_vectorAdjointDensityBilin g₀ _ _ (hJ u₁))
        (integrable_vectorAdjointDensityBilin g₀ _ _ (hJ u₂)))
    (fun a u v => by
      simp only [J.map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact integral_const_mul _ _)
    (fun u v₁ v₂ => by
      simp only [J.map_add, map_add]
      exact integral_add (integrable_vectorAdjointDensityBilin g₀ _ _ (hJ u))
        (integrable_vectorAdjointDensityBilin g₀ _ _ (hJ u)))
    (fun a u v => by
      simp only [J.map_smul, map_smul, smul_eq_mul]
      exact integral_const_mul _ _)).toContinuousBilinearMap

/-- Evaluation of the adjoint form retains the connection, Ricci and scalar-volume terms. -/
@[simp] theorem vectorAdjointForm_apply (g₀ : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (u v : V) :
    vectorAdjointForm g₀ J hJ u v =
      ∫ x, (MetricFiberData.hom (tangentMetricData g₀ x).metric
        (tangentMetricData g₀ x).metric).inner
        ((LeviCivita g₀).toFun (J u) x).toLinearMap
        ((LeviCivita g₀).toFun (J v) x).toLinearMap +
      ricciTensor g₀ x (J u x) (J v x) +
      metricScalarAt g₀ x * g₀.inner x (J u x) (J v x)
        ∂riemannianVolumeMeasure I M g₀ := rfl

/-- The physical adjoint form is continuous in operator norm on regular time. -/
theorem vectorAdjointForm_continuousOn (hg : MetricFamilySmoothOn D g)
    {K : Set ℝ} (hK : K ⊆ D.regular)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) :
    ContinuousOn (fun t => vectorAdjointForm (g t) J hJ) K := by
  rw [continuousOn_clm_apply]
  intro u
  rw [continuousOn_clm_apply]
  intro v
  apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
  · intro α i j
    apply ((chartGramMatrix_joint_contMDiffOn g D.regular
      (fun p hp => (hg.metricCLMSmoothAt
        (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt) α i j).continuousOn).mono
    exact Set.prod_mono hK subset_rfl
  · exact (vectorAdjointDensityBilin_continuousOn hg (J u) (J v)).mono
      (Set.prod_mono hK subset_rfl)
  · exact hJ u
  · intro t _ x hx
    exact vectorAdjointDensityBilin_zero_off_support (g t) (J u) (J v) hx
end DifferentialGeometry.Integral.Measure
end
