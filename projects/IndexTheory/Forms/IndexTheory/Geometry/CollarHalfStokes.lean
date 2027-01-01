import IndexTheory.Geometry.HalfCylinderTwoForms
import IndexTheory.Geometry.CollarNeckVolume
import IndexTheory.Geometry.CollarNeckPush
import IndexTheory.Hodge.CylindricalEndL2Index
import IndexTheory.Analysis.SmoothFormL2Pairing
import IndexTheory.Hodge.CylindricalEndPairing
import IndexTheory.Geometry.DiracPointwiseGreen

/-!
# Green's formula on a slab of the half cylinder

Stokes on `Y × (-R, 0]` and Green's formula for the signature operator and its square, with the
boundary term at `s = 0` written out, for forms vanishing at `s = -R`.
-/
noncomputable section
open Set Manifold DifferentialGeometry TopologicalSpace MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory

/-! ### Stokes on the half cylinder `Y × (-∞, 0]` (APS step A2.4, H4) -/

namespace Collar

section HalfStokes

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

/-- On a closed oriented Riemannian three-manifold, `∫_Y α = ⟨α, vol⟩_{L²}`. -/
theorem integralTopForm_eq_metricFormL2Inner_volume (α : DifferentialForm (𝓡 3) Y 3) :
    integralTopForm h oY α = metricFormL2Inner h α (metricVolumeForm h oY) := by
  unfold integralTopForm metricFormL2Inner
  congr 1
  funext y
  rw [eq_topFormDensity_smul h oY α y, metricExteriorInnerAt_smul_left, metricVolumeForm_apply,
    metricExteriorInnerAt_metricVolumeFormAt h oY (by norm_num), mul_one]

/-- **Time derivative of the integral of the slices** of a three-form on `Y × ℝ`:
`d/dr ∫_Y w|_r = ∫_Y (ι_{∂r} dw)|_r` (Cartan's formula and Stokes on the closed `Y`). -/
theorem hasDerivAt_integralTopForm_slice
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) (r : ℝ) :
    HasDerivAt (fun s => integralTopForm h oY (slice s w))
      (integralTopForm h oY (slice r (normal (DifferentialForm.exteriorDerivative w)))) r := by
  set ζ := normal (DifferentialForm.exteriorDerivative w) +
    DifferentialForm.exteriorDerivative (normal w) with hζ
  have hL2 : HasDerivAt (fun s => Analysis.smoothFormToAlternatingL2 h 3 (slice s w))
      (Analysis.smoothFormToAlternatingL2 h 3 (slice r ζ)) r := by
    refine Analysis.hasDerivAt_smoothFormToAlternatingL2_of_contMDiffOn h (fun s => slice s w)
      (fun s => slice s ζ) isOpen_univ (contMDiff_sliceFamily ζ).contMDiffOn
      (fun s _ y => ?_) (mem_univ r)
    have hd := hasDerivAt_slice (k := 2) w y s
    convert hd using 1
    rw [hζ, slice_add, slice_exteriorDerivative]
    rfl
  have hin := hL2.inner ℝ (hasDerivAt_const r (Analysis.smoothFormToAlternatingL2 h 3
    (metricVolumeForm h oY)))
  simp only [inner_zero_right, zero_add, Analysis.smoothFormToAlternatingL2_inner] at hin
  have hf : (fun s => integralTopForm h oY (slice s w)) =
      fun s => (1 / (Nat.factorial 3 : ℝ)) *
        ((Nat.factorial 3 : ℝ) * metricFormL2Inner h (slice s w) (metricVolumeForm h oY)) := by
    funext s
    rw [integralTopForm_eq_metricFormL2Inner_volume]
    field_simp
  rw [hf]
  refine (hin.const_mul _).congr_deriv ?_
  have hd0 : integralTopForm h oY (DifferentialForm.exteriorDerivative (slice r (normal w))) = 0 :=
    integralTopForm_d_eq_zero_of_isCompact (n := 2) h oY _
      (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))
  rw [hζ, slice_add, slice_exteriorDerivative, ← integralTopForm_eq_metricFormL2Inner_volume,
    integralTopForm_add_of_compactSpace, hd0, add_zero]
  field_simp

private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

omit [T2Space Y] [CompactSpace Y] in
private theorem hs_slice_eq_zero {k : ℕ} {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    {t : ℝ} (hw : ∀ y, w (y, t) = 0) : slice t w = 0 := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [slice_apply_apply, hw y]
  rfl

/-- **Stokes on a slab of the half cylinder.** If the three-form `w` vanishes on `Y × {-R}`, then
`∫_{Y × (-R, 0]} dw = ∫_Y w|_0` (product metric, time-first orientation). -/
theorem setIntegral_density_d_slab (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3)
    {R : ℝ} (hR : 0 < R) (hw : ∀ y, w (y, -R) = 0) :
    ∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0, topFormDensity (productMetric h)
        (timeFirstOrientation h oY) (DifferentialForm.exteriorDerivative w) p
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) =
      integralTopForm h oY (slice 0 w) := by
  set G : Y × ℝ → ℝ := fun p => topFormDensity (productMetric h) (timeFirstOrientation h oY)
    (DifferentialForm.exteriorDerivative w) p with hG
  have hGc : Continuous G := (topFormDensity _ _ _).contMDiff.continuous
  set χ : ℝ → ℝ := fun s => max 0 (min 1 (min (s + R + 1) (1 - s))) with hχ
  have hχc : Continuous χ := by
    simp only [hχ]
    fun_prop
  have hχ1 : ∀ s ∈ Ioc (-R) 0, χ s = 1 := fun s hs => by
    simp only [hχ]
    rw [min_eq_left (le_min (by linarith [hs.1]) (by linarith [hs.2])), max_eq_right zero_le_one]
  set G' : Y × ℝ → ℝ := fun p => χ p.2 * G p with hG'
  have hG'c : Continuous G' := (hχc.comp continuous_snd).mul hGc
  have hG'sup : HasCompactSupport G' := by
    refine HasCompactSupport.intro (isCompact_univ.prod (isCompact_Icc (a := -R - 1) (b := 1)))
      fun p hp => ?_
    have hs : p.2 < -R - 1 ∨ 1 < p.2 := by
      by_contra hc
      rw [not_or, not_lt, not_lt] at hc
      exact hp ⟨mem_univ _, hc.1, hc.2⟩
    have : χ p.2 = 0 := by
      simp only [hχ]
      refine max_eq_left ?_
      rcases hs with hs | hs
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
    simp only [hG', this, zero_mul]
  have hslab := setIntegral_product_slab h G' hG'c hG'sup (Ioc (-R) 0)
  have hmeas : MeasurableSet ((univ : Set Y) ×ˢ Ioc (-R) 0) := by
    have : (univ : Set Y) ×ˢ Ioc (-R) 0 = Prod.snd ⁻¹' Ioc (-R) 0 := by
      ext p
      simp
    rw [this]
    exact continuous_snd.measurable measurableSet_Ioc
  have hF' : Continuous fun r => integralTopForm h oY
      (slice r (normal (DifferentialForm.exteriorDerivative w))) :=
    continuous_iff_continuousAt.2 fun r =>
      (hasDerivAt_integralTopForm_slice h oY (normal (DifferentialForm.exteriorDerivative w))
        r).continuousAt
  have h0 : integralTopForm h oY (slice (-R) w) = 0 := by
    rw [hs_slice_eq_zero hw, show (0 : DifferentialForm (𝓡 3) Y 3) = (0 : ℝ) • 0 from
      (zero_smul ℝ _).symm, integralTopForm_smul, zero_mul]
  calc ∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0, G p
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h)
      = ∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0, G' p
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) :=
        setIntegral_congr_fun hmeas fun p hp => by
          simp only [hG', hχ1 p.2 hp.2, one_mul]
    _ = ∫ s in Ioc (-R) 0, ∫ y, G' (y, s) ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h :=
        hslab
    _ = ∫ s in Ioc (-R) 0, integralTopForm h oY
          (slice s (normal (DifferentialForm.exteriorDerivative w))) :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs => by
          simp only [hG', hχ1 s hs, one_mul, hG]
          unfold integralTopForm
          congr 1
          funext y
          exact topFormDensity_product h oY _ y s
    _ = integralTopForm h oY (slice 0 w) - integralTopForm h oY (slice (-R) w) := by
        rw [← intervalIntegral.integral_of_le (by linarith)]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ => hasDerivAt_integralTopForm_slice h oY w r) (hF'.intervalIntegrable _ _)
    _ = integralTopForm h oY (slice 0 w) := by rw [h0, sub_zero]

omit [T2Space Y] [CompactSpace Y] in
private theorem hs_wedge_left {k l : ℕ} {a : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    (b : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) l) {p : Y × ℝ} (ha : a p = 0) :
    DifferentialForm.wedge a b p = 0 := by
  have h0 := ContinuousAlternatingMap.smul_wedge (0 : ℝ) (a p) (b p) (ContinuousLinearMap.mul ℝ ℝ)
  rw [zero_smul, zero_smul] at h0
  change ContinuousAlternatingMap.wedgeProduct (a p) (b p) (ContinuousLinearMap.mul ℝ ℝ) = 0
  rw [ha]
  exact h0

omit [T2Space Y] [CompactSpace Y] in
private theorem hs_wedge_right {k l : ℕ} (a : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k)
    {b : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) l} {p : Y × ℝ} (hb : b p = 0) :
    DifferentialForm.wedge a b p = 0 := by
  have h0 := ContinuousAlternatingMap.wedge_smul (0 : ℝ) (a p) (b p) (ContinuousLinearMap.mul ℝ ℝ)
  rw [zero_smul, zero_smul] at h0
  change ContinuousAlternatingMap.wedgeProduct (a p) (b p) (ContinuousLinearMap.mul ℝ ℝ) = 0
  rw [hb]
  exact h0

omit [CompactSpace Y] in
/-- The boundary form `ω(α, β)` vanishes where the tuple `α` vanishes. -/
theorem diracBoundaryForm_apply_eq_zero_of_left
    (α β : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) {p : Y × ℝ}
    (hα : α.1 p = 0 ∧ α.2.1 p = 0 ∧ α.2.2.1 p = 0 ∧ α.2.2.2.1 p = 0 ∧ α.2.2.2.2 p = 0) :
    diracBoundaryForm (productMetric h) (timeFirstOrientation h oY) α β p = 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hα
  have z1 := metricHodgeStarOneForm_apply_eq_zero (productMetric h) (timeFirstOrientation h oY) h1
  have z2 := metricHodgeStarTwoForm_apply_eq_zero (productMetric h) (timeFirstOrientation h oY) h2
  have z3 := metricHodgeStarThreeForm_apply_eq_zero (productMetric h) (timeFirstOrientation h oY) h3
  have z4 := metricHodgeStarFourForm_apply_eq_zero (productMetric h) (timeFirstOrientation h oY) h4
  unfold diracBoundaryForm diracBoundaryHalf
  simp only [DifferentialForm.sub_apply, DifferentialForm.add_apply, hs_wedge_left _ h0,
    hs_wedge_left _ h1, hs_wedge_left _ h2, hs_wedge_right _ h3, hs_wedge_right _ z1,
    hs_wedge_right _ z2, hs_wedge_right _ z3, hs_wedge_left _ z4, add_zero, smul_zero]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
private theorem hs_meas_slab (R : ℝ) : MeasurableSet ((univ : Set Y) ×ˢ Ioc (-R) 0) := by
  have : (univ : Set Y) ×ˢ Ioc (-R) 0 = Prod.snd ⁻¹' Ioc (-R) 0 := by
    ext p
    simp
  rw [this]
  exact continuous_snd.measurable measurableSet_Ioc

/-- **Green's formula for `D` on a slab of the half cylinder.** If the tuple `α` vanishes on
`Y × {-R}`, then `∫_{Y × (-R, 0]} (⟪Dα, β⟫ - ⟪α, Dβ⟫) = ∫_Y ω(α, β)|_0`. -/
theorem setIntegral_dirac_green_slab
    (α β : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) {R : ℝ} (hR : 0 < R)
    (hα : ∀ y, α.1 (y, -R) = 0 ∧ α.2.1 (y, -R) = 0 ∧ α.2.2.1 (y, -R) = 0 ∧
      α.2.2.2.1 (y, -R) = 0 ∧ α.2.2.2.2 (y, -R) = 0) :
    ∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0,
        (tupleInnerAt (productMetric h) p
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac α) β -
        tupleInnerAt (productMetric h) p α
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac β))
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) =
      integralTopForm h oY
        (slice 0 (diracBoundaryForm (productMetric h) (timeFirstOrientation h oY) α β)) := by
  rw [← setIntegral_density_d_slab h oY _ hR
    (fun y => diracBoundaryForm_apply_eq_zero_of_left h oY α β (hα y))]
  exact setIntegral_congr_fun (hs_meas_slab R) fun p _ =>
    (density_d_diracBoundaryForm _ _ α β p).symm

/-- **Green's formula for `D²` on a slab.** If `α` and `Dα` vanish on `Y × {-R}`, then
`∫_{Y × (-R, 0]} (⟪D²α, β⟫ - ⟪α, D²β⟫) = ∫_Y (ω(Dα, β) + ω(α, Dβ))|_0`. -/
theorem setIntegral_dirac_sq_green_slab
    (α β : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) {R : ℝ} (hR : 0 < R)
    (hα : ∀ y, α.1 (y, -R) = 0 ∧ α.2.1 (y, -R) = 0 ∧ α.2.2.1 (y, -R) = 0 ∧
      α.2.2.2.1 (y, -R) = 0 ∧ α.2.2.2.2 (y, -R) = 0)
    (hDα : ∀ y,
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac α).1 (y, -R) = 0 ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac α).2.1 (y, -R) = 0 ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac α).2.2.1 (y, -R) = 0 ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac α).2.2.2.1 (y, -R) = 0 ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac α).2.2.2.2 (y, -R) = 0) :
    ∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0,
        (tupleInnerAt (productMetric h) p
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
            ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac α)) β -
        tupleInnerAt (productMetric h) p α
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
            ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac β)))
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) =
      integralTopForm h oY (slice 0
        (diracBoundaryForm (productMetric h) (timeFirstOrientation h oY)
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac α) β +
        diracBoundaryForm (productMetric h) (timeFirstOrientation h oY) α
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac β))) := by
  rw [← setIntegral_density_d_slab h oY _ hR fun y => by
    rw [DifferentialForm.add_apply, diracBoundaryForm_apply_eq_zero_of_left h oY _ _ (hDα y),
      diracBoundaryForm_apply_eq_zero_of_left h oY _ _ (hα y), add_zero]]
  refine setIntegral_congr_fun (hs_meas_slab R) fun p _ => ?_
  have hdadd : ∀ a b : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3,
      DifferentialForm.exteriorDerivative (a + b) =
        DifferentialForm.exteriorDerivative a + DifferentialForm.exteriorDerivative b :=
    fun a b => (DifferentialForm.exteriorDerivativeLinearMap
      (IM := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) 3).map_add a b
  rw [hdadd, topFormDensity_add, density_d_diracBoundaryForm, density_d_diracBoundaryForm]
  ring

end HalfStokes

end Collar

end IndexTheory
