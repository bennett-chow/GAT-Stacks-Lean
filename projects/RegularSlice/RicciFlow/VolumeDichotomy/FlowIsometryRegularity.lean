/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import RicciFlow.Bamler.MetricFlow.RegularSliceDistance
import RicciFlow.Bamler.Spacetime.TimeIndependence
import RicciFlow.MeasureTheory.WassersteinOne.Isometry
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! # Spacetime regularity is invariant under flow isometries -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Bamler Bamler.MetricFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F G : MetricFlow.{u} I}

/-- The map on actual spacetime points underlying a flow isometry. -/
def flowIsometrySpaceTime (e : FlowIsometry F G) (z : F.SpaceTime) : G.SpaceTime :=
  ⟨z.time,e.slice z.time z.point⟩

/-- Kernel transport preserves each P-star ball with its original radius and
its original common past base time. -/
theorem flowIsometry_mem_parabolicBall (e : FlowIsometry F G) (z w : F.SpaceTime)
    (r : ℝ≥0) (hb : (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) :
    w ∈ F.parabolicBall z r hb ↔ flowIsometrySpaceTime e w ∈
      G.parabolicBall (flowIsometrySpaceTime e z) r hb := by
  let b : I := ⟨(z.time : ℝ) - (r ^ 2 : ℝ≥0),hb⟩
  have hmap (s t : I) (hst : s ≤ t) (x : F.Slice t) :
      (F.kernelProbability s t hst x).map (e.slice s) =
        G.kernelProbability s t hst (e.slice t x) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact e.map_kernel s t hst x
  have cost (a t u : I) (ht : a ≤ t) (hu : a ≤ u) (x : F.Slice t) (y : F.Slice u) :
      wassersteinOnePrimal (G.kernelProbability a t ht (e.slice t x))
        (G.kernelProbability a u hu (e.slice u y)) =
      wassersteinOnePrimal (F.kernelProbability a t ht x) (F.kernelProbability a u hu y) := by
    rw [← hmap a t ht x,← hmap a u hu y]
    exact wassersteinOnePrimal_map_eq_of_measurableEmbedding _ _ (e.slice a).isometry
      (e.slice a).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hzb : b ≤ z.time := sub_le_self _ (NNReal.coe_nonneg _)
  constructor <;> rintro ⟨hl,hu,hd⟩ <;> refine ⟨hl,hu,?_⟩
  · exact (cost b z.time w.time hzb hl z.point w.point).trans_lt hd
  · exact (cost b z.time w.time hzb hl z.point w.point).symm.trans_lt hd

/-- The natural spacetime topology uses the same parabolic balls and is
therefore respected even without a left-accumulation assumption. -/
def flowIsometrySpaceTimeHomeomorph (e : FlowIsometry F G) : F.SpaceTime ≃ₜ G.SpaceTime := by
  have hcont {P Q : MetricFlow.{u} I} (a : FlowIsometry P Q) :
      Continuous (flowIsometrySpaceTime a) := by
    rw [continuous_def]
    intro O hO x hx
    obtain ⟨r,hr,ho⟩ := (Q.isOpen_natural_iff O).mp hO _ hx
    exact ⟨r,hr,fun ρ hρ hρr hb y hy => ho ρ hρ hρr hb
      ((flowIsometry_mem_parabolicBall a x y ρ hb).mp hy)⟩
  exact {
    toFun := flowIsometrySpaceTime e
    invFun := flowIsometrySpaceTime e.symm
    left_inv := fun ⟨t,x⟩ => by
      exact congrArg (MetricFlow.SpaceTime.mk t) ((e.slice t).symm_apply_apply x)
    right_inv := fun ⟨t,x⟩ => by
      exact congrArg (MetricFlow.SpaceTime.mk t) ((e.slice t).apply_symm_apply x)
    continuous_toFun := hcont e
    continuous_invFun := hcont e.symm }

attribute [local instance] borelOf

/-- On a left-accumulating slice the actual regular chart is a measurable
embedding, including when its carrier is noncompact. -/
theorem regularChart_slice_measurableEmbedding (φ : F.RegularChart) (t : φ.times)
    (ht : IsLeftAccumulationTime I (t : ℝ)) : MeasurableEmbedding (φ.slice t) := by
  have := borelSpace_borelOf φ.Carrier
  have hc : Continuous (φ.slice t) := by
    apply EMetric.continuous_iff'.2
    intro p ε hε
    have hd : Continuous (fun y => riemannianEDistOf (φ.metric t) p y) :=
      Riemannian.continuous_riemannianEDist _ _
    have hl : ∀ᶠ y in 𝓝 p, riemannianEDistOf (φ.metric t) p y < ε := by
      apply hd.continuousAt.eventually_lt_const
      simpa only [riemannianEDistOf_self] using hε
    filter_upwards [hl] with y hy
    rw [edist_comm]
    exact (φ.edist_slice_le_riemannianEDistOf t p y).trans_lt hy
  have h := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc (φ.injective_slice t)
    (φ.isOpenMap_slice t.2 ht)
  exact h.measurableEmbedding

private theorem comap_comp_measurableEquiv {A B D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace D] (e : A ≃ᵐ B) (f : D → A) (hf : MeasurableEmbedding f) (ν : Measure B) :
    ν.comap (e ∘ f) = (ν.map e.symm).comap f := by
  rw [e.map_symm]
  exact (Measure.comap_comap (fun _ => hf.measurableSet_image.mpr) e.injective
    (fun _ => e.measurableEmbedding.measurableSet_image.mpr) ν).symm

set_option backward.isDefEq.respectTransparency true in
/-- Push forward an entire regular chart, including both heat equations and
its conjugate densities. The manifold, metric, time interval and dimension
in the new chart are exactly those of the old chart. -/
def transportFlowRegularChart (e : FlowIsometry F G)
    (hleft : ∀ t ∈ I, IsLeftAccumulationTime I t) (φ : F.RegularChart) : G.RegularChart where
  dim := φ.dim
  Carrier := φ.Carrier
  times := φ.times
  ordConnected_times := φ.ordConnected_times
  times_subset := φ.times_subset
  metric := φ.metric
  isRicciFlowOn := φ.isRicciFlowOn
  slice t := e.slice _ ∘ φ.slice t
  isOpenEmbedding := (flowIsometrySpaceTimeHomeomorph e).isOpenEmbedding.comp φ.isOpenEmbedding
  localIsometry t p := by
    obtain ⟨U,hU,hd⟩ := φ.localIsometry t p
    exact ⟨U,hU,fun a ha b hb => ((e.slice _).isometry.edist_eq _ _).trans (hd a ha b hb)⟩
  heat J hJ ho hl v hv u hu := by
    let e' := e.restrict (hJ.trans φ.times_subset)
    obtain ⟨C,hC⟩ := hv
    exact φ.heat J hJ ho hl (e'.comapHeatFlow v) ⟨C,fun t y => hC t (e'.slice t y)⟩ u hu
  conjugate J hJ ho hr μ := by
    let e' := e.restrict (hJ.trans φ.times_subset)
    obtain ⟨v,hv,hd,hPDE⟩ := φ.conjugate J hJ ho hr (e'.symm.mapConjugateHeatFlow μ)
    refine ⟨v,hv,?_,hPDE⟩
    intro t ht
    let t' : J := ⟨t,ht⟩
    let t₀ : φ.times := ⟨t,hJ ht⟩
    let eₜ := (e'.slice t').toHomeomorph.toMeasurableEquiv
    have hφ := regularChart_slice_measurableEmbedding φ t₀ (hleft _ (φ.times_subset t₀.2))
    have heq := comap_comp_measurableEquiv eₜ (φ.slice t₀) hφ (μ.probability t' : Measure _)
    apply heq.trans
    have hμ := FlowIsometry.mapConjugateHeatFlow_probability e'.symm μ t'
    have hh := hd t ht
    rw [hμ] at hh
    exact hh

/-- Genuine spacetime regularity, with the very same spatial dimension, is
preserved in both directions by a metric-flow isometry. -/
theorem flowIsometry_hasLocalDimension_iff (e : FlowIsometry F G)
    (hleft : ∀ t ∈ I, IsLeftAccumulationTime I t) (z : F.SpaceTime) (n : ℕ) :
    F.HasLocalDimension z n ↔ G.HasLocalDimension (flowIsometrySpaceTime e z) n := by
  have h {P Q : MetricFlow.{u} I} (a : FlowIsometry P Q) (w : P.SpaceTime)
      (hreg : P.HasLocalDimension w n) : Q.HasLocalDimension (flowIsometrySpaceTime a w) n := by
    obtain ⟨φ,hφ,ht,u,rfl⟩ := hreg
    exact ⟨transportFlowRegularChart a hleft φ,hφ,ht,u,rfl⟩
  refine ⟨h e z,fun hr => ?_⟩
  have hh := h e.symm _ hr
  have he : flowIsometrySpaceTime e.symm (flowIsometrySpaceTime e z) = z :=
    (flowIsometrySpaceTimeHomeomorph e).left_inv z
  rwa [he] at hh

theorem flowIsometry_isRegularPoint_iff (e : FlowIsometry F G)
    (hleft : ∀ t ∈ I, IsLeftAccumulationTime I t) (z : F.SpaceTime) :
    F.IsRegularPoint z ↔ G.IsRegularPoint (flowIsometrySpaceTime e z) := by
  rw [isRegularPoint_iff_exists_hasLocalDimension,isRegularPoint_iff_exists_hasLocalDimension]
  exact exists_congr (flowIsometry_hasLocalDimension_iff e hleft z)

end RicciFlow.VolumeDichotomy

