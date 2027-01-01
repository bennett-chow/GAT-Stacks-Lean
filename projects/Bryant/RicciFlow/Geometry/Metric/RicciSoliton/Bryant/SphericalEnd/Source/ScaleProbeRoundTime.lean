/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbePhysical
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.RoundCylinder
import DifferentialGeometry.Geometry.Metric.Pullback.Completeness
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

/-! # The observed distance law on the canonical shrinking round cylinder

Axial dilation by `sqrt (-t)` sends the time-minus-one canonical measure to
the time-`t` measure. It rescales the intrinsic product *length* distance
by the same number, using the product tensor and its exact pullback.
This verifies that normalization removes all time dependence in the slab
test for the actual measured shrinking cylinder.
-/
open Set Filter MeasureTheory Manifold Bamler
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped NNReal ENNReal Topology BoundedContinuousFunction Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev PC := (𝓡 3).prod 𝓘(ℝ, ℝ)
private abbrev τ₁ : Iio (0 : ℝ) := ⟨-1, by norm_num⟩

private def realDilation (a : ℝ) (ha : 0 < a) : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ where
  toFun x := a * x
  invFun x := a⁻¹ * x
  left_inv x := by field_simp
  right_inv x := by field_simp
  contMDiff_toFun := (contDiff_const.mul contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.mul contDiff_id).contMDiff

private theorem realDilation_mfderiv (a : ℝ) (ha : 0 < a) (x v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (realDilation a ha) x v = a * v := by
  rw [mfderiv_eq_fderiv]
  have h : HasDerivAt (fun x : ℝ => a * x) a x := by simpa using (hasDerivAt_id x).const_mul a
  change fderiv ℝ (fun x : ℝ => a * x) x v = _
  rw [h.hasFDerivAt.fderiv]
  simp [mul_comm]

/-- The canonical time-minus-one to time-`t` spatial dilation. -/
def roundTimeDilation (t : Iio (0 : ℝ)) : RoundCylinder ≃ₘ⟮PC, PC⟯ RoundCylinder :=
  (Diffeomorph.refl (𝓡 3) RoundLink ∞).prodCongr
    (realDilation (Real.sqrt (-t : ℝ)) (Real.sqrt_pos.mpr (neg_pos.mpr t.2)))

/-- The spherical directions are fixed and the axial derivative has the parabolic length scale. -/
theorem roundTimeDilation_mfderiv (t : Iio (0 : ℝ)) (p : RoundCylinder)
    (v : TangentSpace PC p) :
    mfderiv PC PC (roundTimeDilation t) p v = (v.1, Real.sqrt (-t : ℝ) * v.2) := by
  let ψ := realDilation (Real.sqrt (-t : ℝ)) (Real.sqrt_pos.mpr (neg_pos.mpr t.2))
  change mfderiv _ _ (Prod.map (id : RoundLink → RoundLink) ψ) p v = _
  rw [mfderiv_prodMap mdifferentiableAt_id (ψ.contMDiff.mdifferentiableAt (by simp))]
  change (mfderiv _ _ id p.1 v.1, mfderiv _ _ ψ p.2 v.2) = _
  rw [mfderiv_id]
  exact Prod.ext rfl (realDilation_mfderiv _ _ _ _)

/-- The tensor pullback implementing the cylinder's selfsimilarity. -/
theorem roundTimeDilation_pullback (t : Iio (0 : ℝ)) :
    Diffeomorph.pullbackMetric (cylinderSliceMetric t) (roundTimeDilation t) =
      scaleMetric (-t : ℝ) (neg_pos.mpr t.2) (cylinderSliceMetric τ₁) := by
  ext p v w
  rw [Diffeomorph.pullbackMetric_inner, scaleMetric_inner, cylinderSliceMetric_inner,
    cylinderSliceMetric_inner, roundTimeDilation_mfderiv, roundTimeDilation_mfderiv]
  let B := (roundMetric (E := Euc 4) (n := 3)).inner p.1 v.1 w.1
  change (-4 * (t : ℝ)) * B + (Real.sqrt (-t : ℝ) * v.2) * (Real.sqrt (-t : ℝ) * w.2) =
    (-t : ℝ) * ((-4 * -1) * B + v.2 * w.2)
  rw [show (Real.sqrt (-t : ℝ) * v.2) * (Real.sqrt (-t : ℝ) * w.2) =
      (Real.sqrt (-t : ℝ) * Real.sqrt (-t : ℝ)) * (v.2 * w.2) by ring,
    Real.mul_self_sqrt (neg_nonneg.mpr t.2.le)]
  ring

/-- The distance equality is for the canonical Riemannian length metric. -/
theorem roundTimeDilation_edist (t : Iio (0 : ℝ)) (x y : RoundCylinder) :
    cylinderSliceEDist t (roundTimeDilation t x) (roundTimeDilation t y) =
      ENNReal.ofReal (Real.sqrt (-t : ℝ)) * cylinderSliceEDist τ₁ x y := by
  rw [cylinderSliceEDist, ← Diffeomorph.pullbackMetric_edist (I := PC),
    roundTimeDilation_pullback, edistOf_scale]
  rfl

/-- The normalized three-sphere factor stays uniform, and axial dilation
carries a variance-two Gaussian to the Gaussian of variance `-2*t`. -/
theorem roundTimeDilation_map_measure (t : Iio (0 : ℝ)) :
    Measure.map (roundTimeDilation t) (cylinderConjugate (-1)) = cylinderConjugate t := by
  let μ := (((volume : Measure (Euc 4)).toSphere univ)⁻¹ • (volume : Measure (Euc 4)).toSphere)
  let a := Real.sqrt (-t : ℝ)
  change Measure.map (Prod.map (id : RoundLink → RoundLink) (a * ·))
    (μ.prod (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (-2 * -1)))) =
      μ.prod (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (-2 * (t : ℝ))))
  rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
  congr 2
  ext
  simp only [mul_neg, mul_one, neg_neg, Real.toNNReal_ofNat, NNReal.coe_mul, NNReal.coe_mk,
    NNReal.coe_ofNat, neg_mul, Real.coe_toNNReal', a, Real.sq_sqrt (neg_nonneg.mpr t.2.le)]
  rw [max_eq_left (by linarith [show (t : ℝ) < 0 from t.2])]
  ring

/-- The normalized distance observable is independent of time for a
measured round shrinking cylinder, using its distinguished probability
and intrinsic metric at each actual time. -/
theorem normalized_round_sliceDistanceProbe {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hQ : IsRoundShrinkingCylinder Q) (φ : ℝ →ᵇ ℝ) (c : ℝ → ℝ)
    (t : Iio (0 : ℝ)) (hc : c t = (Real.sqrt (-t : ℝ))⁻¹) :
    sliceDistanceProbe Q φ c t = sliceDistanceProbe Q φ (fun _ => 1) (-1) := by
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
  simp only [sliceDistanceProbe, dite_eq_left (h t.2), dite_eq_left (h τ₁.2)]
  rw [probe_eq_integral_of_marginal φ (c t) (Q.conjugate.probability u) (cylinderConjugate (-1))
      hf hmap,
    probe_eq_integral_of_marginal φ 1 (Q.conjugate.probability u₁) (cylinderConjugate (-1))
      (e τ₁).measurable (hm τ₁)]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change φ (c t * dist (f z.1) (f z.2)) = φ (1 * dist (e τ₁ z.1) (e τ₁ z.2))
  rw [hdist, hc]
  change φ (a⁻¹ * (a * _)) = _
  rw [inv_mul_cancel_left₀ ha.ne', one_mul]

/-- Continuous normalized length multiplier on a fixed negative slab,
extended to all time parameters by freezing it at the upper endpoint. -/
def roundSlabMultiplier (b u : ℝ) : ℝ := (Real.sqrt (-min u b))⁻¹

theorem continuous_roundSlabMultiplier {b : ℝ} (hb : b < 0) :
    Continuous (roundSlabMultiplier b) :=
  (Real.continuous_sqrt.comp (continuous_id.min continuous_const).neg).inv₀ fun u =>
    (Real.sqrt_pos.mpr (neg_pos.mpr ((min_le_right u b).trans_lt hb))).ne'

/-- In a measured shrinking round cylinder, the intrinsic integral on
each genuine negative time slab is its length times the time-one
observation. In particular the time integrability for weak tangent
transfer holds for this actual model. -/
theorem round_slabDistanceProbe {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hQ : IsRoundShrinkingCylinder Q) (φ : ℝ →ᵇ ℝ) {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    IntegrableOn (sliceDistanceProbe Q φ (roundSlabMultiplier b)) (Ioc a b) ∧
      (∫ u in Ioc a b, sliceDistanceProbe Q φ (roundSlabMultiplier b) u) =
      (b - a) * sliceDistanceProbe Q φ (fun _ => 1) (-1) := by
  have he : EqOn (sliceDistanceProbe Q φ (roundSlabMultiplier b))
      (fun _ => sliceDistanceProbe Q φ (fun _ => 1) (-1)) (Ioc a b) := fun u hu =>
    normalized_round_sliceDistanceProbe hQ φ _ ⟨u, hu.2.trans_lt hb⟩
      (by simp [roundSlabMultiplier, min_eq_left hu.2])
  constructor
  · exact (integrableOn_const measure_Ioc_lt_top.ne).congr_fun he.symm measurableSet_Ioc
  · rw [setIntegral_congr_fun measurableSet_Ioc he, setIntegral_const]
    simp [Real.volume_real_Ioc_of_le hab, smul_eq_mul]

end
end BryantBlueprint.SphericalEnd
