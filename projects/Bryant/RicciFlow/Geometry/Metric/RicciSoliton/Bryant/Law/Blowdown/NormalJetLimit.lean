/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.RicciJetConvergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.NormalRepresentatives
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.PuncturedGerm
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MetricJetLimit

/-! # Genuine finite-scale chart jets and the punctured limit -/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2
local notation "UTwo" => Tensor0SField (I := I₄) (M := puncturedBlowdown) ∞ 2
variable {ι : Type*} {L : Filter ι}

omit [T3Space M] in
theorem eventually_normalChart_valid (C : NormalEndChart g f) {R t : ι → ℝ} {y : ι → Cart}
    {T : ℝ} {Y : Cart} (hR : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T)) (hy : Tendsto y L (𝓝 Y))
    (hT : T < 1) (hY : Y ≠ 0) : ∀ᶠ i in L, 0 < R i ∧ (t i, y i) ∈ normalSpacetimeDomain C (R i) :=
  (eventually_moving_levels C hR ht hy hT hY (show 0 < 1-T by linarith)
    (show 1-T < 2-T by linarith)).mono (fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩)

set_option backward.isDefEq.respectTransparency false in
theorem normalData_metricJets (C : NormalEndChart g f) {R m t : ι → ℝ} {y : ι → Cart}
    {A : ι → Two} {T : ℝ} {Y : Cart} {U : UTwo} (hT : T < 1)
    (hv : ∀ᶠ i in L, 0 < R i ∧ (t i, y i) ∈ normalSpacetimeDomain C (R i))
    (Q : PullbackGerm puncturedChart (puncturedShrinkingMetric T hT) U {Y})
    (hj : ∀ k : ℕ, Tendsto (fun i => iteratedFDeriv ℝ k (polarGramModel C (R i) (t i)) (y i)) L
      (𝓝 (iteratedFDeriv ℝ k (polarCylinderMetricForm T) Y))) :
    JetsConverge L y Y
      (fun i => euclideanGram (normalEuclideanData C (R i) (m i) (t i) (A i) (y i)).1)
      (euclideanGram Q.metric) := by
  let D i := normalEuclideanData C (R i) (m i) (t i) (A i) (y i)
  have hs (m : SmoothRiemannianMetric I₄ Cart) (z : Cart) : ContDiffAt ℝ ∞ (euclideanGram m) z :=
    (contDiff_metric_inner m).contDiffAt
  refine ⟨.of_forall (fun i => hs (D i).1 (y i)),hs Q.metric Y,fun k => ?_⟩
  have he : euclideanGram Q.metric =ᶠ[𝓝 Y] polarCylinderMetricForm T := by
    filter_upwards [Q.region.isOpen.mem_nhds (Q.covers (mem_singleton Y))] with z hz
    have hz' : z ≠ 0 := by
      have h := Q.inside hz
      rwa [puncturedChart_source] at h
    ext u v
    rw [polarCylinderMetricForm_apply hT hz']
    exact (Q.punctured_metric hz u v).trans (by
      rw [puncturedChart_apply hz']
      exact puncturedShrinkingMetric_inner hT _ _ _)
  rw [(he.iteratedFDeriv ℝ k).self_of_nhds]
  apply (hj k).congr'
  filter_upwards [hv] with i hi
  have heᵢ := (normalEuclideanData_germs (A := A i) (m := m i) C hi).1
  exact ((heᵢ.iteratedFDeriv ℝ k).self_of_nhds).symm

set_option backward.isDefEq.respectTransparency false in
theorem normalData_tensorJets (C : NormalEndChart g f) {R m t : ι → ℝ} {y : ι → Cart}
    {A : ι → Two} {T : ℝ} {Y : Cart} {U : Cart → CartesianBilinear} (hT : T < 1)
    (hU : ContDiffOn ℝ ∞ U (puncturedBlowdown : Set Cart))
    (hv : ∀ᶠ i in L, 0 < R i ∧ (t i, y i) ∈ normalSpacetimeDomain C (R i))
    (Q : PullbackGerm puncturedChart (puncturedShrinkingMetric T hT) (puncturedTensor U hU) {Y})
    (hj : ∀ k : ℕ, Tendsto (fun i => iteratedFDeriv ℝ k
      (normalMovingForm C (R i) (m i) (t i) (A i)) (y i)) L (𝓝 (iteratedFDeriv ℝ k U Y)))
    (v : Fin 2 → Cart) :
    JetsConverge L y Y (fun i z => (normalEuclideanData C (R i) (m i) (t i) (A i) (y i)).2 z v)
      (fun z => Q.tensor z v) := by
  let F i := normalMovingForm C (R i) (m i) (t i) (A i)
  have hY : Y ∈ puncturedBlowdown := by
    have h := Q.inside (Q.covers (mem_singleton Y))
    rwa [puncturedChart_source] at h
  have hf : JetsConverge L y Y F U := by
    refine ⟨?_,hU.contDiffAt (puncturedBlowdown.isOpen.mem_nhds hY),hj⟩
    filter_upwards [hv] with i hi
    have h := (normalMovingForm_contDiffOn C hi.1 (m i) (A i)).contDiffAt
      ((normalSpacetimeDomain_isOpen C (R i)).mem_nhds hi.2)
    exact h.comp (y i) (contDiffAt_const.prodMk contDiffAt_id)
  apply ((hf.clm (ContinuousLinearMap.apply ℝ _ (v 0))).clm
    (ContinuousLinearMap.apply ℝ ℝ (v 1))).congr
  · filter_upwards [hv] with i hi
    exact ((normalEuclideanData_germs (A := A i) (m := m i) C hi).2 v).symm
  · filter_upwards [Q.region.isOpen.mem_nhds (Q.covers (mem_singleton Y))] with z hz
    have hz' : z ≠ 0 := by
      have h := Q.inside hz
      rwa [puncturedChart_source] at h
    apply Eq.trans _ (Q.punctured_tensor hz v).symm
    rw [puncturedChart_apply hz']
    rfl

end BryantLaw
