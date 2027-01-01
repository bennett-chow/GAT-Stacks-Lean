/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbePhysical

/-! # Continuity across all positive blow-down scales

Write the spatial multiplier as the reciprocal of a positive parameter
`s`. A fixed negative rescaled time `u` has physical time `t + u*s²`.
The formula gives continuous variation in `s` without a marked identification
between two different tangent flows. -/
open Set Filter MeasureTheory Bamler MetricFlow
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u

/-- Spatial blow-down multiplier for the reciprocal scale parameter. -/
def reciprocalBlowdownScale (s : Ioi (0 : ℝ)) : ℝ≥0 :=
  ⟨(s : ℝ)⁻¹, inv_nonneg.mpr s.2.le⟩

instance (s : Ioi (0 : ℝ)) : NeZero (reciprocalBlowdownScale s) :=
  ⟨fun h => (inv_ne_zero s.2.ne') (congrArg ((↑) : ℝ≥0 → ℝ) h)⟩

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
private theorem sliceDistanceProbe_reciprocal_eq (φ : ℝ →ᵇ ℝ)
    (c : ℝ → ℝ) {b : ℝ} (hb : b < 0) (z : Ioi (0 : ℝ) × ℝ) (hz : z.2 ≤ b) :
    sliceDistanceProbe (F.rescaledPointedPair t (e t p) (reciprocalBlowdownScale z.1)) φ c z.2 =
      pairDistanceProbe φ (c z.2 * (z.1 : ℝ)⁻¹)
        (backwardProbabilityIn e t p (clippedPhysicalTime t b hb z)) := by
  let l := reciprocalBlowdownScale z.1
  have hdif : (t : ℝ) + z.2 * (z.1 : ℝ) ^ 2 < t :=
    add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (hz.trans_lt hb) (sq_pos_of_pos z.1.2))
  have hm : z.2 ∈ (F.rescaledPointedPair t (e t p) l).times := by
    change (z.2 - (-((l : ℝ) ^ 2 * t))) / (l : ℝ) ^ 2 ∈ Iio 0 ∩ Iio (t : ℝ)
    rw [physical_time_reciprocal]
    exact ⟨hdif.trans t.2, hdif⟩
  have hh := sliceDistanceProbe_eq_stationary e hd t p l ⟨z.2, hm⟩ φ c
  apply hh.trans
  congr 2
  apply Subtype.ext
  change (z.2 - (-((l : ℝ) ^ 2 * t))) / (l : ℝ) ^ 2 = (t : ℝ) + min z.2 b * (z.1 : ℝ) ^ 2
  rw [physical_time_reciprocal, min_eq_left hz]

include hd hμ in
/-- On a fixed negative slab the intrinsic, time-averaged probe of the
rescaled pointed support is a continuous function of the reciprocal
scale, directly from narrow continuity of the stationary kernel. -/
theorem continuous_reciprocal_slabDistanceProbe (φ : ℝ →ᵇ ℝ)
    (c : ℝ → ℝ) (hc : Continuous c) {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    Continuous fun s : Ioi (0 : ℝ) => ∫ u in Ioc a b,
      sliceDistanceProbe (F.rescaledPointedPair t (e t p) (reciprocalBlowdownScale s)) φ c u := by
  let := (e t).isEmbedding.secondCountableTopology
  let k := fun z : Ioi (0 : ℝ) × ℝ => c z.2 * (z.1 : ℝ)⁻¹
  have hk : Continuous k := (hc.comp continuous_snd).mul
    ((continuous_subtype_val.comp continuous_fst).inv₀ fun z => z.1.2.ne')
  have h := continuous_slab_pairDistanceProbe φ k
    (backwardProbabilityIn e t p ∘ clippedPhysicalTime t b hb) hk
    (hμ.comp (continuous_clippedPhysicalTime t hb)) a b
  apply h.congr
  intro s
  rw [intervalIntegral.integral_of_le hab]
  apply setIntegral_congr_fun measurableSet_Ioc
  exact fun u hu => (sliceDistanceProbe_reciprocal_eq e hd t p φ c hb (s,u) hu.2).symm

include hd hμ in
/-- The intrinsic stationary observations meet the time-integrability
hypothesis of weak tangent transfer at every positive reciprocal scale. -/
theorem integrableOn_reciprocal_sliceDistanceProbe (φ : ℝ →ᵇ ℝ)
    (c : ℝ → ℝ) (hc : Continuous c) (s : Ioi (0 : ℝ)) {a b : ℝ} (hb : b < 0) :
    IntegrableOn
      (sliceDistanceProbe (F.rescaledPointedPair t (e t p) (reciprocalBlowdownScale s)) φ c)
      (Ioc a b) := by
  let := (e t).isEmbedding.secondCountableTopology
  let P := fun u : ℝ => pairDistanceProbe φ (c u * (s : ℝ)⁻¹)
    (backwardProbabilityIn e t p (clippedPhysicalTime t b hb (s, u)))
  have hP : Continuous P := (continuous_pairDistanceProbe φ).comp
    ((hc.mul continuous_const).prodMk (hμ.comp ((continuous_clippedPhysicalTime t hb).comp
      (continuous_const.prodMk continuous_id))))
  apply (hP.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
  exact fun u hu => (sliceDistanceProbe_reciprocal_eq e hd t p φ c hb (s,u) hu.2).symm

end Ancient
end
end BryantBlueprint.SphericalEnd
