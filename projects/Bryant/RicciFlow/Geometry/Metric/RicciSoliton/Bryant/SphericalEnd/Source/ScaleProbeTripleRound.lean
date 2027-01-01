/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeMeasuredTriangle
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeProductBound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeTripleTangent

/-! # The intrinsic three-distance observations of the measured round cylinder -/
open Set MeasureTheory Real Bamler MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u
private abbrev τ₁ : Iio (0 : ℝ) := ⟨-1, by norm_num⟩

/-- The normalized distance observable is independent of time for a
measured round shrinking cylinder, using its distinguished probability
and intrinsic metric at each actual time. -/
theorem normalized_round_sliceTripleDistanceProbe {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hQ : IsRoundShrinkingCylinder Q) (φ : Triple ℝ →ᵇ ℝ) (c : ℝ → ℝ)
    (t : Iio (0 : ℝ)) (hc : c t = (Real.sqrt (-t : ℝ))⁻¹) :
    sliceTripleDistanceProbe Q φ c t = sliceTripleDistanceProbe Q φ (fun _ => 1) (-1) := by
  classical
  obtain ⟨h, e, hg, hm⟩ := hQ
  let a := Real.sqrt (-t : ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr t.2)
  let u : Q.times := ⟨t, h t.2⟩
  let u₁ : Q.times := ⟨τ₁, h τ₁.2⟩
  let f := e t ∘ roundTimeDilation t
  have hf : Measurable f := (e t).measurable.comp (roundTimeDilation t).continuous.measurable
  have hmap : Measure.map f (cylinderConjugate (-1)) = (Q.conjugate.probability u).toMeasure := by
    rw [← hm t, ← roundTimeDilation_map_measure t,
      Measure.map_map (e t).measurable (roundTimeDilation t).continuous.measurable]
  have hdist (x y : RoundCylinder) : dist (f x) (f y) = a * dist (e τ₁ x) (e τ₁ y) := by
    change dist (e t (roundTimeDilation t x)) (e t (roundTimeDilation t y)) = _
    rw [dist_edist, hg.distance, roundTimeDilation_edist, ← hg.distance τ₁ x y,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, ← dist_edist]
  simp only [sliceTripleDistanceProbe, dite_eq_left (h t.2), dite_eq_left (h τ₁.2)]
  rw [tripleProbe_eq_integral_of_marginal φ (c t) (Q.conjugate.probability u)
      (cylinderConjugate (-1))
      hf hmap,
    tripleProbe_eq_integral_of_marginal φ 1 (Q.conjugate.probability u₁) (cylinderConjugate (-1))
      (e τ₁).measurable (hm τ₁)]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change φ (tripleDistances (c t) (f z.1, f z.2.1, f z.2.2)) =
    φ (tripleDistances 1 (e τ₁ z.1, e τ₁ z.2.1, e τ₁ z.2.2))
  simp only [tripleDistances, hdist, hc, one_mul]
  change φ (a⁻¹ * (a * _), a⁻¹ * (a * _), a⁻¹ * (a * _)) = _
  simp only [inv_mul_cancel_left₀ ha.ne']

/-- In a measured shrinking round cylinder, the intrinsic integral on
each genuine negative time slab is its length times the time-one
observation. In particular the time integrability for weak tangent
transfer holds for this actual model. -/
theorem round_slabTripleDistanceProbe {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hQ : IsRoundShrinkingCylinder Q) (φ : Triple ℝ →ᵇ ℝ) {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    IntegrableOn (sliceTripleDistanceProbe Q φ (roundSlabMultiplier b)) (Ioc a b) ∧
      (∫ u in Ioc a b, sliceTripleDistanceProbe Q φ (roundSlabMultiplier b) u) =
      (b - a) * sliceTripleDistanceProbe Q φ (fun _ => 1) (-1) := by
  have he : EqOn (sliceTripleDistanceProbe Q φ (roundSlabMultiplier b))
      (fun _ => sliceTripleDistanceProbe Q φ (fun _ => 1) (-1)) (Ioc a b) := fun u hu =>
    normalized_round_sliceTripleDistanceProbe hQ φ _ ⟨u, hu.2.trans_lt hb⟩
      (by simp [roundSlabMultiplier, min_eq_left hu.2])
  constructor
  · exact (integrableOn_const measure_Ioc_lt_top.ne).congr_fun he.symm measurableSet_Ioc
  · rw [setIntegral_congr_fun measurableSet_Ioc he, setIntegral_const]
    simp [Real.volume_real_Ioc_of_le hab, smul_eq_mul]

/-- The rank-one round cylinder has no triangle in the larger window. -/
theorem round_large_triangleWindow_zero {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hQ : IsRoundShrinkingCylinder Q) :
    sliceTripleDistanceProbe Q (triangleWindowTest ⟨2 * π, by positivity⟩) (fun _ => 1) (-1) =
      0 := by
  let : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
  let : ConnectedSpace RoundLink := Subtype.connectedSpace
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp : 1 < Module.finrank ℝ (Euc 4))) 0 (by norm_num : 0 ≤ (1 : ℝ)))
  obtain ⟨ht, e, he⟩ := hQ.roundSlices τ₁
  rw [sliceTripleDistanceProbe, dite_eq_left ht]
  let G := scaleMetric (-4 * (τ₁ : ℝ)) (by norm_num [τ₁]) (roundMetric (E := Euc 4) (n := 3))
  apply measured_bounded_cylinder_triangleWindow_zero G _ _ e (fun x y => ?_)
  · intro x y
    dsimp [G, τ₁]
    rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      round_length_distance_eq_arccos]
    change _ ≤ 2 * π
    norm_num
    exact Real.arccos_le_pi _
  · rw [dist_edist, he]
    rfl

/-- Any two measured round tangents give exactly the same unit-time
three-distance observation; both use the prescribed distinguished law. -/
theorem round_sliceTripleDistanceProbe_eq {Q Q' : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hQ : IsRoundShrinkingCylinder Q) (hQ' : IsRoundShrinkingCylinder Q')
    (φ : Triple ℝ →ᵇ ℝ) :
    sliceTripleDistanceProbe Q φ (fun _ => 1) (-1) =
      sliceTripleDistanceProbe Q' φ (fun _ => 1) (-1) := by
  classical
  obtain ⟨ht, e, hd, hm⟩ := hQ
  obtain ⟨ht', e', hd', hm'⟩ := hQ'
  simp only [sliceTripleDistanceProbe, dite_eq_left (ht τ₁.2), dite_eq_left (ht' τ₁.2)]
  rw [tripleProbe_eq_integral_of_marginal φ 1 (Q.conjugate.probability ⟨τ₁, ht τ₁.2⟩)
      (cylinderConjugate (-1)) (e τ₁).measurable (hm τ₁),
    tripleProbe_eq_integral_of_marginal φ 1 (Q'.conjugate.probability ⟨τ₁, ht' τ₁.2⟩)
      (cylinderConjugate (-1)) (e' τ₁).measurable (hm' τ₁)]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  have hh (x y : RoundCylinder) : dist (e τ₁ x) (e τ₁ y) = dist (e' τ₁ x) (e' τ₁ y) := by
    rw [dist_edist, hd.distance, ← hd'.distance, ← dist_edist]
  simp only [tripleDistances, one_mul]
  exact congrArg φ (Prod.ext (hh _ _) (Prod.ext (hh _ _) (hh _ _)))

end
end BryantBlueprint.SphericalEnd
