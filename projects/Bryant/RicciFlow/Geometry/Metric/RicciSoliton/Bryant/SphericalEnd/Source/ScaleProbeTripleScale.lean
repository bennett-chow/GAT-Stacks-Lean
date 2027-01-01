/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeTripleTangent
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeContinuity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NestedPhysicalRows
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryHeat

/-! # The rescaled three-point observable in stationary geometric coordinates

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

/-- A measurable distance similarity transports every three-point distance
probe, with the similarity ratio appearing in its distance multiplier. -/
theorem tripleDistanceProbe_eq_of_similarity
    {X : Type*} {Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {p : X → Y}
    (hp : Measurable p) (hmap : μ.toMeasure.map p = ν) {l : ℝ}
    (hd : ∀ x y, dist x y = l * dist (p x) (p y)) (φ : Triple ℝ →ᵇ ℝ) (c : ℝ) :
    tripleDistanceProbe φ c μ = tripleDistanceProbe φ (c * l) ν := by
  rw [tripleProbe_eq_integral_of_marginal φ (c * l) ν μ hp hmap]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change φ (tripleDistances c z) = _
  simp only [tripleDistances, hd, mul_assoc]

/-- Exact slice formula in the physical coordinates of an ancient geometric
presentation whose prescribed length distance is its spatial metric. -/
theorem sliceTripleDistanceProbe_eq_stationary
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates X F)
    (hd : ∀ s x y, edist (e s x) (e s y) = edist x y)
    (t : Iio (0 : ℝ)) (p : X) (l : ℝ≥0) [NeZero l]
    (s : (F.rescaledPointedPair t (e t p) l).times) (φ : Triple ℝ →ᵇ ℝ) (c : ℝ → ℝ) :
    sliceTripleDistanceProbe (F.rescaledPointedPair t (e t p) l) φ c s =
      tripleDistanceProbe φ (c s * (l : ℝ))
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
  rw [sliceTripleDistanceProbe, dite_eq_left s.property]
  apply tripleDistanceProbe_eq_of_similarity _ _ (p := v ∘ k) (v.measurable.comp hk)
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

private theorem physical_time_reciprocal (s : Ioi (0 : ℝ)) (t u : ℝ) :
    (u - (-((reciprocalBlowdownScale s : ℝ) ^ 2 * t))) /
      (reciprocalBlowdownScale s : ℝ) ^ 2 = t + u * (s : ℝ) ^ 2 := by
  change (u - (-((s : ℝ)⁻¹ ^ 2 * t))) / (s : ℝ)⁻¹ ^ 2 = _
  have hs : (s : ℝ) ≠ 0 := ne_of_gt s.2
  field_simp [hs]
  ring

section Ancient
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates X F)
  (hd : ∀ s x y, edist (e s x) (e s y) = edist x y)
  (t : Iio (0 : ℝ)) (p : X) (hμ : Continuous (backwardProbabilityIn e t p))

private def clippedPhysicalTime (b : ℝ) (hb : b < 0) (z : Ioi (0 : ℝ) × ℝ) : Iio (t : ℝ) :=
  ⟨(t : ℝ) + min z.2 b * (z.1 : ℝ) ^ 2,
    add_lt_of_neg_right _ (mul_neg_of_neg_of_pos
      ((min_le_right _ _).trans_lt hb) (sq_pos_of_pos z.1.2))⟩

private theorem continuous_clippedPhysicalTime {b : ℝ} (hb : b < 0) :
    Continuous (clippedPhysicalTime t b hb) := by
  apply Continuous.subtype_mk
  fun_prop

include hd in
private theorem sliceTripleDistanceProbe_reciprocal_eq (φ : Triple ℝ →ᵇ ℝ)
    (c : ℝ → ℝ) {b : ℝ} (hb : b < 0) (z : Ioi (0 : ℝ) × ℝ) (hz : z.2 ≤ b) :
    sliceTripleDistanceProbe (F.rescaledPointedPair t (e t p)
      (reciprocalBlowdownScale z.1)) φ c z.2 =
      tripleDistanceProbe φ (c z.2 * (z.1 : ℝ)⁻¹)
        (backwardProbabilityIn e t p (clippedPhysicalTime t b hb z)) := by
  let l := reciprocalBlowdownScale z.1
  have hdif : (t : ℝ) + z.2 * (z.1 : ℝ) ^ 2 < t :=
    add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (hz.trans_lt hb) (sq_pos_of_pos z.1.2))
  have hm : z.2 ∈ (F.rescaledPointedPair t (e t p) l).times := by
    change (z.2 - (-((l : ℝ) ^ 2 * t))) / (l : ℝ) ^ 2 ∈ Iio 0 ∩ Iio (t : ℝ)
    rw [physical_time_reciprocal]
    exact ⟨hdif.trans t.2, hdif⟩
  have hh := sliceTripleDistanceProbe_eq_stationary e hd t p l ⟨z.2, hm⟩ φ c
  apply hh.trans
  congr 2
  apply Subtype.ext
  change (z.2 - (-((l : ℝ) ^ 2 * t))) / (l : ℝ) ^ 2 = (t : ℝ) + min z.2 b * (z.1 : ℝ) ^ 2
  rw [physical_time_reciprocal, min_eq_left hz]

include hd hμ in
/-- On a fixed negative slab the intrinsic, time-averaged probe of the
rescaled pointed support is a continuous function of the reciprocal
scale, directly from narrow continuity of the stationary kernel. -/
theorem continuous_reciprocal_slabTripleDistanceProbe (φ : Triple ℝ →ᵇ ℝ)
    (c : ℝ → ℝ) (hc : Continuous c) {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    Continuous fun s : Ioi (0 : ℝ) => ∫ u in Ioc a b,
      sliceTripleDistanceProbe (F.rescaledPointedPair t (e t p)
      (reciprocalBlowdownScale s)) φ c u := by
  let := (e t).isEmbedding.secondCountableTopology
  let k := fun z : Ioi (0 : ℝ) × ℝ => c z.2 * (z.1 : ℝ)⁻¹
  have hk : Continuous k := (hc.comp continuous_snd).mul
    ((continuous_subtype_val.comp continuous_fst).inv₀ fun z => z.1.2.ne')
  let μ := backwardProbabilityIn e t p ∘ clippedPhysicalTime t b hb
  have h : Continuous fun s : Ioi (0 : ℝ) => ∫ u in a..b,
      tripleDistanceProbe φ (k (s,u)) (μ (s,u)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s u => tripleDistanceProbe φ (k (s,u)) (μ (s,u)))
    ((continuous_tripleDistanceProbe φ).comp (hk.prodMk (hμ.comp
      (continuous_clippedPhysicalTime t hb)))) a b
  apply h.congr
  intro s
  rw [intervalIntegral.integral_of_le hab]
  apply setIntegral_congr_fun measurableSet_Ioc
  exact fun u hu => (sliceTripleDistanceProbe_reciprocal_eq e hd t p φ c hb (s,u) hu.2).symm

include hd hμ in
/-- The intrinsic stationary observations meet the time-integrability
hypothesis of weak tangent transfer at every positive reciprocal scale. -/
theorem integrableOn_reciprocal_sliceTripleDistanceProbe (φ : Triple ℝ →ᵇ ℝ)
    (c : ℝ → ℝ) (hc : Continuous c) (s : Ioi (0 : ℝ)) {a b : ℝ} (hb : b < 0) :
    IntegrableOn
      (sliceTripleDistanceProbe (F.rescaledPointedPair t (e t p) (reciprocalBlowdownScale s)) φ c)
      (Ioc a b) := by
  let := (e t).isEmbedding.secondCountableTopology
  let P := fun u : ℝ => tripleDistanceProbe φ (c u * (s : ℝ)⁻¹)
    (backwardProbabilityIn e t p (clippedPhysicalTime t b hb (s, u)))
  have hP : Continuous P := (continuous_tripleDistanceProbe φ).comp
    ((hc.mul continuous_const).prodMk (hμ.comp ((continuous_clippedPhysicalTime t hb).comp
      (continuous_const.prodMk continuous_id))))
  apply (hP.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
  exact fun u hu => (sliceTripleDistanceProbe_reciprocal_eq e hd t p φ c hb (s,u) hu.2).symm

end Ancient
end
end BryantBlueprint.SphericalEnd
