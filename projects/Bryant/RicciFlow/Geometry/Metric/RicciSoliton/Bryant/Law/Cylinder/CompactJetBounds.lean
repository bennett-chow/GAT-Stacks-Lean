/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.NormalizedTensorJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.ExhaustingCompactness

/-! # Compact spacetime estimates for the actual rescaled fields -/

noncomputable section
open Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

/-- Local bounds for a family, with point and index allowed to vary together,
give eventual uniform bounds on each compact set. -/
theorem compact_bound_of_product_bounds {ι X : Type*} [TopologicalSpace X] {L : Filter ι}
    {F : ι → X → ℝ} {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ B : ℝ, ∀ᶠ q : ι × X in L ×ˢ 𝓝 x, F q.1 q.2 ≤ B) :
    ∃ B : ℝ, ∀ᶠ i in L, ∀ x ∈ K, F i x ≤ B := by
  apply hK.induction_on (p := fun S => ∃ B : ℝ, ∀ᶠ i in L, ∀ x ∈ S, F i x ≤ B)
  · exact ⟨0,.of_forall fun _ _ hx => hx.elim⟩
  · rintro S T hST ⟨B,hB⟩
    exact ⟨B,hB.mono fun _ hi x hx => hi x (hST hx)⟩
  · rintro S T ⟨B,hB⟩ ⟨D,hD⟩
    refine ⟨max B D,?_⟩
    filter_upwards [hB,hD] with i hi hi'
    exact fun x hx => hx.elim (fun hy => (hi x hy).trans (le_max_left ..))
      (fun hy => (hi' x hy).trans (le_max_right ..))
  · intro x hx
    obtain ⟨B,hB⟩ := h x hx
    obtain ⟨u,hu,v,hv,he⟩ := eventually_prod_iff.mp hB
    exact ⟨{z | v z},mem_nhdsWithin_of_mem_nhds hv,B,hu.mono fun _ hi _ hz => he hi hz⟩

/-- The interior time interval and the punctured Euclidean realization of the cylinder. -/
def polarSpacetime : Set (ℝ × Cart) := Ioo (0 : ℝ) 1 ×ˢ {0}ᶜ

theorem polarSpacetime_isOpen : IsOpen polarSpacetime :=
  isOpen_Ioo.prod isClosed_singleton.isOpen_compl

theorem stationary_tensor_compact_jet_bounds (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates) (hrd : C.UniformRoundLimit) (ha : C.BoundedAngularMetricJets)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {R m : ℕ → ℝ} {A : ℕ → Two} (hR : Tendsto R atTop atTop)
    (hA : ∀ i, SteadyStabilityEquation g (-f) (A i))
    (hstrip : NormalizedStripBounds atTop g f R m A) (v w : Cart) :
    SpacetimeSpatialBounds polarSpacetime
      (fun i t x => normalMovingTensor C (R i) (m i) t (A i) x v w) := by
  intro k K hK hKD
  apply compact_bound_of_product_bounds hK
  intro p hp
  obtain ⟨ht,hy⟩ := hKD hp
  obtain ⟨B,_,hB⟩ := normalMovingTensor_spatial_jets C hs hc hrd ha hscalar (hR.comp tendsto_fst)
    (continuous_fst.continuousAt.tendsto.comp tendsto_snd)
    (continuous_snd.continuousAt.tendsto.comp tendsto_snd) ht hy (fun i => hA i.1)
    (hstrip.comp tendsto_fst) k v w
  exact ⟨B,hB.mono fun _ hi => hi k le_rfl⟩

theorem rescaled_metric_compact_jet_bounds (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates) (hrd : C.UniformRoundLimit) (ha : C.BoundedAngularMetricJets)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    SpacetimeSpatialBounds polarSpacetime (fun i t => polarGramModel C (R i) t) := by
  intro k K hK hKD
  apply compact_bound_of_product_bounds hK
  intro p hp
  obtain ⟨ht,hy⟩ := hKD hp
  obtain ⟨B,_,hB⟩ := polarGramModel_spatial_jets C hs hc hrd ha hscalar (hR.comp tendsto_fst)
    (continuous_fst.continuousAt.tendsto.comp tendsto_snd)
    (continuous_snd.continuousAt.tendsto.comp tendsto_snd) ht.2 hy k
  exact ⟨B,hB.mono fun _ hi => hi k le_rfl⟩

end BryantLaw
