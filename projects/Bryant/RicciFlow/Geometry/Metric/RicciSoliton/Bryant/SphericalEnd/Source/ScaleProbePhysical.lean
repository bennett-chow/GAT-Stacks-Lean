/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeTangent
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NestedPhysicalRows
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryHeat

/-! # The rescaled two-point observable in stationary geometric coordinates

The inclusion of the pointed support pushes the distinguished mass to
the original terminal kernel and rescales every sampled distance by the
same factor. This identifies the intrinsic observable with an integral on
one fixed spatial manifold or orbifold, including when support is a proper subset.
-/
open Set Filter MeasureTheory Bamler MetricFlow
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u

/-- A measurable distance similarity transports every pair-distance
probe, with the similarity ratio appearing in its distance multiplier. -/
theorem pairDistanceProbe_eq_of_similarity
    {X : Type*} {Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {p : X → Y}
    (hp : Measurable p) (hmap : μ.toMeasure.map p = ν) {l : ℝ}
    (hd : ∀ x y, dist x y = l * dist (p x) (p y)) (φ : ℝ →ᵇ ℝ) (c : ℝ) :
    pairDistanceProbe φ c μ = pairDistanceProbe φ (c * l) ν := by
  rw [probe_eq_integral_of_marginal φ (c * l) ν μ hp hmap]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change φ (c * dist z.1 z.2) = φ ((c * l) * dist (p z.1) (p z.2))
  rw [hd, mul_assoc]

/-- Exact slice formula in the physical coordinates of an ancient geometric
presentation whose prescribed length distance is its spatial metric. -/
theorem sliceDistanceProbe_eq_stationary
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates X F)
    (hd : ∀ s x y, edist (e s x) (e s y) = edist x y)
    (t : Iio (0 : ℝ)) (p : X) (l : ℝ≥0) [NeZero l]
    (s : (F.rescaledPointedPair t (e t p) l).times) (φ : ℝ →ᵇ ℝ) (c : ℝ → ℝ) :
    sliceDistanceProbe (F.rescaledPointedPair t (e t p) l) φ c s =
      pairDistanceProbe φ (c s * (l : ℝ))
        (backwardProbabilityIn e t p ⟨F.pointedPhysicalTime t (e t p) l s,
          F.pointedPhysicalTime_lt_pole t (e t p) l s⟩) := by
  classical
  let := (e t).isEmbedding.secondCountableTopology
  let θ := F.pointedPhysicalTime t (e t p) l s
  let P := F.rescaledPointedPair t (e t p) l
  let k := F.pointedPhysicalPoint t (e t p) l s
  let v := (e θ).symm
  have hθ := F.pointedPhysicalTime_lt_pole t (e t p) l s
  have hk := F.measurable_pointedPhysicalPoint t (e t p) l s
  have hm := F.map_pointedPhysicalPoint_probability t (e t p) l s
  rw [sliceDistanceProbe, dite_eq_left s.property]
  apply pairDistanceProbe_eq_of_similarity _ _ (p := v ∘ k) (v.measurable.comp hk)
  · change (P.conjugate.probability s).toMeasure.map (v ∘ k) =
      (F.kernel θ t hθ.le (e t p)).map v
    rw [← Measure.map_map v.measurable hk, hm]
  · intro x y
    have he : edist (k x) (k y) = edist (v (k x)) (v (k y)) := by
      simpa [v] using hd θ (v (k x)) (v (k y))
    have h := F.edist_pointedPhysicalPoint t (e t p) l s x y
    change edist x y = (l : ℝ≥0∞) * edist (k x) (k y) at h
    rw [he] at h
    simpa only [← dist_edist, ENNReal.toReal_mul, ENNReal.coe_toReal,
      Function.comp_apply] using congrArg ENNReal.toReal h

end
end BryantBlueprint.SphericalEnd
