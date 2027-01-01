import RicciFlow.CheegerNaber2015.FourManifold.FixedRound.Parameters
import RicciFlow.CheegerNaber2015.FourManifold.RadialDistance.Local
import RicciFlow.CheegerNaber2015.FourManifold.RadialDistance.Orbit

/-! Two-point orbit-space distance agreement around every point of every true radial shell. -/
noncomputable section
open Set Manifold Filter TopologicalSpace Metric Function Metric.SplitCone
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {Y : Type*} [MetricSpace Y] {b : Y} {a c : ℝ}
namespace RoundRadialModel

/-- Around every interior polar parameter, all pairs of original ambient distances coincide
with their true Euclidean orbit-space distances, for the same classified quotient. -/
theorem local_orbit_distance (M : RoundRadialModel b) [Fintype M.quotient.ρ.range]
    (D : RadialDilation M.region (a ^ 2) (c ^ 2)) (ha : 0 < a) (ha₁ : a < 1) (hc₁ : 1 < c)
    (p : positiveRadius × M.quotient.Q) (hp : a < p.1.val ∧ p.1.val < c) :
    ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V, dist (M.parameters D x).val (M.parameters D y).val =
      dist (quotientRay M.quotient x.1 x.2) (quotientRay M.quotient y.1 y.2) := by
  let := M.region.atlas
  let := M.region.manifold
  let := M.quotient.proj_surjective.compactSpace M.quotient.proj_smooth.continuous
  let O : Opens (positiveRadius × M.quotient.Q) := ⟨{p | a < p.1.val ∧ p.1.val < c},
    isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_fst)⟩
  obtain ⟨V,hV,h₁⟩ := exists_local_distance_of_isometric_differential_on
    (smoothConeMetric M.quotient.gQuot) M.region.metric O (M.smooth_parameters D)
    (by simp) (M.parameters_isometric_differential D ha ha₁ hc₁) p hp
  obtain ⟨W,hW,h₂⟩ := M.region.localDistance (M.parameters D p)
  obtain ⟨B,hB,h₃⟩ := exists_round_orbit_polar_distance M.quotient p
  refine ⟨(V ∩ M.parameters D ⁻¹' W) ∩ B,inter_mem (inter_mem hV
    ((M.smooth_parameters D).continuous.continuousAt.preimage_mem_nhds hW)) hB,?_⟩
  intro x hx y hy
  have h := (h₂ _ hx.1.2 _ hy.1.2).symm.trans
    ((h₁ _ hx.1.1 _ hy.1.1).symm.trans (h₃ _ hx.2 _ hy.2))
  have hh : dist (M.parameters D x) (M.parameters D y) =
      dist (quotientRay M.quotient x.1 x.2) (quotientRay M.quotient y.1 y.2) := by
    simpa only [edist_dist,ENNReal.toReal_ofReal dist_nonneg] using congrArg ENNReal.toReal h
  exact hh

end RoundRadialModel
end DifferentialGeometry.FourManifold
