/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.FunctionalAnalysis.BilinearCoercivity
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity
import DifferentialGeometry.Geometry.Metric.Evaluation
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
import DifferentialGeometry.Geometry.Metric.Family.Regularity.DifferentialOperator
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Physical mass on a finite smooth vector core

Both the fibre pairing and the volume are supplied by the actual Riemannian metric.
An injective compactly supported smooth core has positive mass. Smooth time dependence
gives a continuous bounded bilinear form and uniform coercivity on compact regular
time sets. The constant can depend on the finite core; no full H1 coercivity is claimed.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private theorem integrable_vector_pair
    (g : SmoothRiemannianMetric I M)
    (U W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x)) :
    Integrable (fun x => g.inner x (U x) (W x)) (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  apply (contMDiff_metric_inner g U W).continuous.integrable_of_hasCompactSupport
  exact HasCompactSupport.intro hU fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx]
    exact (g.inner x).map_zero₂ (W x)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The actual metric and volume mass form on a finite-dimensional compactly supported core. -/
def vectorGalerkinMass (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ
    (fun u v => ∫ x, g.inner x (J u x) (J v x) ∂riemannianVolumeMeasure I M g)
    (fun u₁ u₂ v => by
      simp only [J.map_add, ContMDiffSection.coe_add, Pi.add_apply]
      calc
        _ = ∫ x, g.inner x (J u₁ x) (J v x) + g.inner x (J u₂ x) (J v x)
            ∂riemannianVolumeMeasure I M g := integral_congr_ae
              (Eventually.of_forall fun x => (g.inner x).map_add₂ _ _ _)
        _ = _ := integral_add (integrable_vector_pair g _ _ (hJ u₁))
          (integrable_vector_pair g _ _ (hJ u₂)))
    (fun a u v => by
      simp only [J.map_smul, ContMDiffSection.coe_smul, Pi.smul_apply, smul_eq_mul]
      calc
        _ = ∫ x, a * g.inner x (J u x) (J v x)
            ∂riemannianVolumeMeasure I M g := integral_congr_ae
              (Eventually.of_forall fun x => (g.inner x).map_smul₂ _ _ _)
        _ = _ := integral_const_mul _ _)
    (fun u v₁ v₂ => by
      simp only [J.map_add, ContMDiffSection.coe_add, Pi.add_apply]
      calc
        _ = ∫ x, g.inner x (J u x) (J v₁ x) + g.inner x (J u x) (J v₂ x)
            ∂riemannianVolumeMeasure I M g := integral_congr_ae
              (Eventually.of_forall fun x => (g.inner x (J u x)).map_add _ _)
        _ = _ := integral_add (integrable_vector_pair g _ _ (hJ u))
          (integrable_vector_pair g _ _ (hJ u)))
    (fun a u v => by
      simp only [J.map_smul, ContMDiffSection.coe_smul, Pi.smul_apply, smul_eq_mul]
      calc
        _ = ∫ x, a * g.inner x (J u x) (J v x)
            ∂riemannianVolumeMeasure I M g := integral_congr_ae
              (Eventually.of_forall fun x => (g.inner x (J u x)).map_smul _ _)
        _ = _ := integral_const_mul _ _)).toContinuousBilinearMap

/-- Evaluation of the canonical mass form is the physical metric-volume integral. -/
@[simp] theorem vectorGalerkinMass_apply (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (u v : V) :
    vectorGalerkinMass g J hJ u v =
      ∫ x, g.inner x (J u x) (J v x) ∂riemannianVolumeMeasure I M g := rfl
/-- An injective smooth core has strictly positive physical mass at every nonzero vector. -/
theorem vectorGalerkinMass_pos (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J) {v : V} (hv : v ≠ 0) :
    0 < vectorGalerkinMass g J hJ v v := by
  let : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure g
  have hfield : J v ≠ 0 := fun hz => hv (hJi (hz.trans J.map_zero.symm))
  have hex : ∃ x : M, J v x ≠ 0 := by
    by_contra! h
    exact hfield (ContMDiffSection.ext h)
  obtain ⟨x, hx⟩ := hex
  exact integral_pos_of_integrable_nonneg_nonzero
    (contMDiff_metric_inner g (J v) (J v)).continuous
    (integrable_vector_pair g _ _ (hJ v))
    (fun y => metric_inner_self_nonneg g y (J v y)) (ne_of_gt (g.pos x _ hx))

/-- Both the fibre metric and its Riemannian volume vary continuously in the mass form. -/
theorem vectorGalerkinMass_continuousOn
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn D G.metric) {K : Set ℝ} (hK : K ⊆ D.regular)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) :
    ContinuousOn (fun t => vectorGalerkinMass (G.metric t) J hJ) K := by
  rw [continuousOn_clm_apply]
  intro u
  rw [continuousOn_clm_apply]
  intro v
  apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support G.metric
    (hG.chartGramMatrix_continuousOn hK)
    (fun t x => (G.metric t).inner x (J u x) (J v x))
  · intro p hp
    exact (hG.pairSmoothAt
      (D.regular_isOpen.mem_nhds (hK hp.1)) ![J u, J v]).continuousAt.continuousWithinAt
  · exact hJ u
  · intro t ht x hx
    rw [image_eq_zero_of_notMem_tsupport hx]
    exact ((G.metric t).inner x).map_zero₂ (J v x)

/-- The actual mass form is uniformly coercive on each fixed finite core and compact time set. -/
theorem exists_pos_mul_norm_sq_le_vectorGalerkinMass
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn D G.metric) {K : Set ℝ} (hK : IsCompact K)
    (hKreg : K ⊆ D.regular)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ K, ∀ v : V,
      c * ‖v‖ ^ 2 ≤ vectorGalerkinMass (G.metric t) J hJ v v :=
  exists_pos_mul_norm_sq_le_bilinear_of_isCompact hK
    (fun t => vectorGalerkinMass (G.metric t) J hJ)
    (vectorGalerkinMass_continuousOn hG hKreg J hJ)
    (fun t _ _ hv => vectorGalerkinMass_pos (G.metric t) J hJ hJi hv)
end DifferentialGeometry.Integral.Measure
end

