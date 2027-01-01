/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.NoSingularMidpoint
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PointedLimits
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import RicciFlow.Geometry.Metric.EuclideanDistance

/-! # Regularity of an isolated orbifold presenting a round cylindrical slice

Every point of the product lies in the interior of a minimizing axial line.
We use the intrinsic distance of the product tensor, as in the tangent-flow
hypothesis, and the chain distance of the orbifold presentation.
-/
noncomputable section
open Set MeasureTheory Manifold BryantBlueprint DifferentialGeometry DifferentialGeometry.Geometry
open Bamler
open scoped Manifold ContDiff Topology ENNReal

namespace BryantBlueprint

/-- Axial lines minimize in the intrinsic distance of the shrinking cylinder. -/
theorem cylinderSliceEDist_axial (t : Iio (0 : ℝ)) (θ : RoundLink) (s u : ℝ) :
    cylinderSliceEDist t (θ,s) (θ,u) = edist s u := by
  unfold cylinderSliceEDist cylinderSliceMetric Metric.cylinderMetric
  rw [riemannianEDistOf_prod_right]
  exact RicciFlow.Geometry.riemannianEDistOf_euclideanMetric s u

end BryantBlueprint

namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [MetricSpace X] {A : Atlas X} (g : RiemannianMetric A)

/-- An isolated orbifold with its chain metric cannot have a singular point
if its metric space is the full round cylindrical slice. -/
theorem regular_of_round_slice (hd : ∀ x y, edist x y = g.lengthEDist x y)
    (t : Iio (0 : ℝ)) (e : X ≃ RoundCylinder)
    (he : ∀ x y, edist x y = cylinderSliceEDist t (e x) (e y)) (p : X) : A.Regular p := by
  let γ : ℝ → X := fun u => e.symm ((e p).1, u)
  have hax (s u : ℝ) : edist (γ s) (γ u) = edist s u := by
    rw [he]
    simpa only [γ, Equiv.apply_symm_apply] using cylinderSliceEDist_axial t (e p).1 s u
  have hiso : Isometry γ := hax
  have hreg := g.regular_of_minimizing_interval (a := (e p).2 - 1) (b := (e p).2 + 1)
    hiso.continuous.continuousOn (by
      intro s _ u _
      rw [← hd, hax, edist_dist, Real.dist_eq]) (t := (e p).2) (by constructor <;> linarith)
  simpa [γ] using hreg

/-- An isometric isolated orbifold presentation of a strictly negative slice
of the prescribed tangent is everywhere regular, for each such presentation. -/
theorem regular_of_round_tangent_slice {Q : MetricFlowPair (Iic (0 : ℝ))}
    (hq : HasRoundThreeCylinderSlices Q) (t : Iio (0 : ℝ)) (ht : (t : ℝ) ∈ Q.times)
    (ι : X ≃ Q.flow.Slice ⟨t, ht⟩) (hι : Isometry ι)
    (hd : ∀ x y, edist x y = g.lengthEDist x y) (p : X) : A.Regular p := by
  obtain ⟨_, e, he⟩ := hq t
  exact g.regular_of_round_slice hd t (ι.trans e)
    (fun x y => (hι x y).symm.trans (he (ι x) (ι y))) p

/-- The physical regularity theorem uses a future-continuous representative.
At almost every negative time its slice still excludes isolated orbifold
singularities in any isometric presentation by the chain metric. -/
theorem ae_regular_of_round_tangent_representative {Q V : MetricFlowPair (Iic (0 : ℝ))}
    (hq : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry V)
    (hd : ∀ x y, edist x y = g.lengthEDist x y) :
    ∀ᵐ r : ℝ, r < 0 → ∀ ht : r ∈ V.times,
      ∀ ι : X ≃ V.flow.Slice ⟨r, ht⟩, Isometry ι → ∀ p, A.Regular p := by
  have hcommon : ∀ᵐ r : ℝ, r ∈ Q.times → r ∈ e.times := by
    rw [MeasureTheory.ae_iff]
    exact MeasureTheory.measure_mono_null (fun _ h => by simpa using h) e.null_left
  filter_upwards [hcommon] with r h
  intro hr ht ι hι p
  let t : Iio (0 : ℝ) := ⟨r, hr⟩
  obtain ⟨hQ, _, _⟩ := hq t
  let j : Q.flow.Slice ⟨r, hQ⟩ ≃ᵢ V.flow.Slice ⟨r, ht⟩ := e.iso.slice ⟨r, h hQ⟩
  exact g.regular_of_round_tangent_slice hq t hQ (ι.trans j.symm.toEquiv)
    (j.symm.isometry.comp hι) hd p

end BryantOrbifold.RiemannianMetric
