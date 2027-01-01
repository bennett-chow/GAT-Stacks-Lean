/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.SmoothMinimizer
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.LengthSpace
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadySegmentIndex
import RicciFlow.Topology.MetricSpace.EndsOfSegments
import RicciFlow.Topology.MetricSpace.LengthSpaceSegments
import DifferentialGeometry.Geometry.Curve.Reparametrization

/-! # Connectedness at infinity for an exhausting isolated steady orbifold

Test the second variation on minimizing subsegments between regular endpoints.
Density then recovers the full underlying exterior, including its singular
points. No global bound on the number or positions of singular points is used.
-/
noncomputable section
open Filter Set Manifold Bundle MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
namespace BryantOrbifold

/-- Every neighborhood of every orbifold point contains regular points,
because the punctured uniformizing ball consists of regular lifts. -/
theorem Atlas.dense_regularOpen {X : Type*} [TopologicalSpace X] (A : Atlas X) :
    Dense (A.regularOpen : Set X) := by
  intro p
  apply mem_closure_iff_nhds.mpr
  intro U hU
  let c := A.chart p
  have h : c.project ⁻¹' U ∈ 𝓝 c.origin :=
    c.continuous_project.continuousAt ((A.center p).symm ▸ hU)
  have hv : Subtype.val '' (c.project ⁻¹' U) ∈ 𝓝 (0 : V) :=
    (ballOpen c.radius).isOpen.isOpenMap_subtype_val.image_mem_nhds h
  obtain ⟨_,⟨v,hv',rfl⟩,hneq⟩ :=
    mem_closure_iff_nhds.mp (dense_compl_singleton (0 : V) 0) _ hv
  exact ⟨c.project v,hv',A.regular_off_center p v hneq⟩

namespace RiemannianMetric
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [ProperSpace X]
    {A : Atlas X} (g : RiemannianMetric A)

/-- A proper isolated steady orbifold whose outward potential exhausts has
a single end, in the form of preconnected cocompact neighborhoods.
The soliton equation is needed only on the full smooth regular manifold. -/
theorem exists_preconnected_cocompact_of_steady_exhaustion [Nonempty X]
    (hd : ∀ x y, edist x y = g.lengthEDist x y) (f : SmoothFunction A)
    (hs : gradientRicciSoliton g.regularMetric (-f.regularPotential) 0)
    (hf : Tendsto f (cocompact X) atTop) :
    ∀ U ∈ cocompact X, ∃ W ∈ cocompact X, W ⊆ U ∧ IsPreconnected W := by
  let o : X := Classical.choice ‹Nonempty X›
  have hseg : HasArclengthSegments X :=
    Metric.exists_arclength_segment_of_isLengthSpace (g.isLengthSpace_of_chain_metric hd)
  apply Metric.exists_preconnected_cocompact_of_segment_means_on_dense o f f.continuous hf
    A.regularOpen A.dense_regularOpen (3/2)
  intro x hx y hy hxy
  let x' : A.regularOpen := ⟨x,hx⟩
  let y' : A.regularOpen := ⟨y,hy⟩
  obtain ⟨γ,L,hL,h0,h1,hγ,hgeo,hu,hi⟩ := g.exists_smooth_regular_minimizer hd hseg x' y'
    (fun h => hxy (congrArg Subtype.val h))
  refine ⟨fun t => (γ t).val,L,hL,congrArg Subtype.val h0,congrArg Subtype.val h1,hi,?_⟩
  intro c R hR hRc hcL
  let b := c - R
  let σ (t : ℝ) := γ (t + b)
  have hσ : ContMDiff 𝓘(ℝ, ℝ) model ∞ σ := hγ.comp (contMDiff_id.add contMDiff_const)
  have htime (t : ℝ) (ht : t ∈ Icc 0 (2*R)) : t+b ∈ Icc 0 L := by
    dsimp [b]
    constructor <;> linarith [ht.1,ht.2]
  have hgeo' : IsGeodesicOn g.regularMetric σ (Icc 0 (2*R)) := by
    intro t ht
    have h := hasGeodesicEquationAt_comp_affine (c := 1) (d := b) (t := t)
      (g := g.regularMetric) (γ := γ) (by simpa only [one_mul] using hgeo (t+b) (htime t ht))
    simpa only [one_mul] using h
  have hunit (t : ℝ) (ht : t ∈ Icc 0 (2*R)) : g.regularMetric.inner (σ t)
      (mfderiv 𝓘(ℝ, ℝ) model σ t 1) (mfderiv 𝓘(ℝ, ℝ) model σ t 1) = 1 := by
    dsimp only [σ]
    have h := mfderiv_comp_add_apply_one t b (hγ.mdifferentiableAt (by simp))
    exact (congrArg (fun v : TangentSpace model (γ (t+b)) =>
      g.regularMetric.inner (γ (t+b)) v v) h).trans (hu _ (htime t ht))
  have hlen : dist (σ 0).val (σ (2*R)).val = 2*R := by
    dsimp only [σ]
    rw [hi _ (htime 0 (left_mem_Icc.mpr (by positivity)))
      _ (htime (2*R) (right_mem_Icc.mpr (by positivity)))]
    rw [zero_add,show b - (2*R+b) = -(2*R) by ring,abs_neg,abs_of_pos (by positivity)]
  have hσc : σ R = γ c := by dsimp [σ,b]; congr 1; ring
  have hmean := BryantBlueprint.SphericalEnd.steady_segment_integral_le g.regularMetric
    f.regularPotential hs hR hσ hgeo' (fun η hη hη0 hηe => by
      have h := g.dist_val_le_arcLength hd g.regularMetric (fun _ _ => le_rfl)
        (show 0 ≤ 2*R by positivity) hη
      rw [hη0,hηe,hlen] at h
      rw [arcLength_eq_sub_of_unit_on _ (by positivity) hunit,sub_zero]
      exact h) hunit
  rw [hσc] at hmean
  refine le_trans (le_of_eq ?_) hmean
  apply intervalIntegral.integral_congr
  intro t _
  change f (γ (c-R+t)).val = f (γ (t+b)).val
  rw [add_comm (c-R) t]

end RiemannianMetric
end BryantOrbifold
