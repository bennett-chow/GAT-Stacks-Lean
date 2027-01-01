import IndexTheory.Hodge.CylindricalEndExtended
import IndexTheory.Hodge.CylindricalEndPairing
import IndexTheory.Geometry.CollarProductStarOdd
import IndexTheory.Geometry.MetricFormPairing
import IndexTheory.Geometry.OddSignatureKernelBetti3
import IndexTheory.Geometry.OddSignatureOperatorSymmetry3
import IndexTheory.Integration.MetricVolumeForm
import IndexTheory.Integration.ProductVolume4
import IndexTheory.Tensor.TopFormOrientation
import IndexTheory.DeRham.DeRhamMultiplicative

/-!
# Upper bound for the limiting values, and T1 from the index formula for both orientations

Let `C` be a cylindrical end `Y × [0,∞) ⊂ U`.
* `CylindricalEnd.limit_orthogonal_zero`, `limit_orthogonal_two` (Stokes isotropy): for closed
  extended solutions `ψ, φ`, the `L²(Y)` pairing of the degree-0 limit of `ψ` with the degree-0 part
  of the `⋆`-limit of `φ` vanishes (and likewise in degree 2).
* `CylindricalEnd.finrank_range_limitValue_le`: if extended solutions are closed
  (`ExtendedSolutionsClosed`, a named analytic hypothesis), then `h_∞ ≤ h(B_ev)`.
* `CylindricalEnd.reverse`: the same end for the reversed orientations.
* `CylindricalEnd.apsIndexEnd_eq_sub`: on `int K`, `apsIndexEnd = boundarySignature − h_∞`, given
  Weyl's lemma only.
* `CylindricalEnd.boundarySig_eq_of_index`: if the APS index formula holds for both orientations
  (`apsIndexEnd = ±I − h(B_ev) ∓ η`), then `h_∞ = h(B_ev)` and `boundarySignature = I − η`. This
  replaces the named hypothesis `LimitingValuesTopology`.
-/

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

section CutoffLimit

/-- If `∫_0^∞ R_T'(u) S(u) du = 0` for every cut-off `R_T(u) = endRamp(u - T)` and `S(u) → L`,
then `L = 0` (`∫ R_T' = -1` and `R_T'` lives on `[T, T+1]`). -/
theorem eq_zero_of_cutoff_integrals {S : ℝ → ℝ} (hS : Continuous S) {L : ℝ}
    (hL : Filter.Tendsto S Filter.atTop (nhds L))
    (h0 : ∀ T : ℝ, 0 < T →
      ∫ u in Set.Ioi (0 : ℝ), _root_.deriv (fun t => endRamp (t - T)) u * S u = 0) :
    L = 0 := by
  obtain ⟨M, hM⟩ := exists_abs_deriv_endRamp_le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hR : ∀ T : ℝ, ContDiff ℝ ∞ (fun t : ℝ => endRamp (t - T)) := fun T =>
    contDiff_endRamp.comp (contDiff_id.sub contDiff_const)
  have hd : ∀ T t, _root_.deriv (fun t => endRamp (t - T)) t = _root_.deriv endRamp (t - T) :=
    fun T t => deriv_comp_sub_const _ _ _
  have hsupp : ∀ T t, t ∉ Set.Icc T (T + 1) → _root_.deriv (fun t => endRamp (t - T)) t = 0 := by
    intro T t ht
    rw [hd]
    rcases not_and_or.mp ht with h1 | h1
    · exact deriv_endRamp_of_neg (by linarith [not_le.mp h1])
    · exact deriv_endRamp_of_one_lt (by linarith [not_le.mp h1])
  have hcR : ∀ T : ℝ, Continuous fun u => _root_.deriv (fun t => endRamp (t - T)) u :=
    fun T => (hR T).continuous_deriv (by simp)
  have hintR : ∀ T : ℝ, MeasureTheory.IntegrableOn
      (fun u => _root_.deriv (fun t => endRamp (t - T)) u) (Set.Ioi (0 : ℝ)) := fun T =>
    ((hcR T).integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_Icc (a := T) (b := T + 1)) fun u hu => hsupp T u hu)).integrableOn
  have hint1 : ∀ T : ℝ, 0 < T → ∫ u in Set.Ioi (0 : ℝ), _root_.deriv (fun t => endRamp (t - T)) u
      = -1 := by
    intro T hT
    have hlim : Filter.Tendsto (fun t => endRamp (t - T)) Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (T + 1)] with t ht
      exact (endRamp_of_one_le (by linarith)).symm
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      ((hR T).continuous.continuousWithinAt)
      (fun x _ => ((hR T).differentiable (by simp)).differentiableAt.hasDerivAt) (hintR T) hlim,
      endRamp_of_nonpos (by linarith : (0 : ℝ) - T ≤ 0)]
    ring
  by_contra hne
  have hLpos : 0 < |L| := abs_pos.mpr hne
  set ε := |L| / (2 * (M + 1)) with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hL) ε hεpos
  set T : ℝ := max T₀ 1 with hTdef
  have hT : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  set F : ℝ → ℝ := fun u => _root_.deriv (fun t => endRamp (t - T)) u * (S u - L) with hF
  have hFsupp : ∀ u, u ∉ Set.Icc T (T + 1) → F u = 0 := fun u hu => by
    simp only [hF]
    rw [hsupp T u hu, zero_mul]
  have hintS : MeasureTheory.IntegrableOn F (Set.Ioi (0 : ℝ)) :=
    (((hcR T).mul (hS.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := T) (b := T + 1)) hFsupp)).integrableOn
  have hsplit : ∫ u in Set.Ioi (0 : ℝ), _root_.deriv (fun t => endRamp (t - T)) u * S u =
      (∫ u in Set.Ioi (0 : ℝ), F u) - L := by
    have e : (fun u => _root_.deriv (fun t => endRamp (t - T)) u * S u) =
        fun u => F u + L * _root_.deriv (fun t => endRamp (t - T)) u := by
      funext u
      simp only [hF]
      ring
    rw [e, MeasureTheory.integral_add hintS ((hintR T).const_mul L),
      MeasureTheory.integral_const_mul, hint1 T hT]
    ring
  have hIcc : (∫ u in Set.Ioi (0 : ℝ), F u) = ∫ u in Set.Icc T (T + 1), F u :=
    MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun u hu => lt_of_lt_of_le hT hu.1) (fun u hu => hFsupp u hu.2)
  have hbound : ‖∫ u in Set.Icc T (T + 1), F u‖ ≤ M * ε * MeasureTheory.volume.real (Set.Icc T (T + 1)) := by
    refine MeasureTheory.norm_setIntegral_le_of_norm_le_const (by simp) fun u hu => ?_
    simp only [hF]
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |_root_.deriv (fun t => endRamp (t - T)) u| ≤ M := by rw [hd]; exact hM _
    have h2 : |S u - L| ≤ ε := by
      have := hT₀ u (le_trans (le_max_left _ _) hu.1)
      rw [Real.dist_eq] at this
      exact this.le
    exact mul_le_mul h1 h2 (abs_nonneg _) hM0
  have hvol : MeasureTheory.volume.real (Set.Icc T (T + 1)) = 1 := by
    rw [MeasureTheory.measureReal_def, Real.volume_Icc, show T + 1 - T = 1 by ring,
      ENNReal.toReal_ofReal zero_le_one]
  rw [hvol, mul_one, Real.norm_eq_abs] at hbound
  have h0T := h0 T hT
  rw [hsplit, hIcc] at h0T
  have hIL : (∫ u in Set.Icc T (T + 1), F u) = L := by linarith
  rw [hIL] at hbound
  have hMε : M * ε ≤ |L| / 2 := by
    rw [hε]
    have : M * (|L| / (2 * (M + 1))) = |L| / 2 * (M / (M + 1)) := by field_simp
    rw [this]
    have hfrac : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith [abs_nonneg L]
  linarith

end CutoffLimit

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

section YPairings

open Collar

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

/-- `∫_Y f ∧ β = ⟨f, ⋆β⟩` for a function `f` and a three-form `β`. -/
theorem integralTopForm_wedge_zero_three (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (f : DifferentialForm (𝓡 3) Y 0)
    (β : DifferentialForm (𝓡 3) Y 3) :
    integralTopForm h oY (DifferentialForm.wedge (k := 0) (l := 3) f β) =
      metricFormL2Inner h f (metricHodgeStar3Three h oY β) := by
  let : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    Module.nontrivial_of_finrank_pos (by rw [oY.dimension_eq]; norm_num)
  conv_lhs => rw [← metricHodgeStar3Zero_three h oY β]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun x => topFormDensity_eq_of_eq_smul h oY _ x _
    (wedge_metricHodgeStar3Zero_apply h oY f (metricHodgeStar3Three h oY β) x)

/-- `∫_Y β ∧ w = ⟨⋆β, w⟩` for a one-form `β` and a two-form `w`. -/
theorem integralTopForm_wedge_one_two (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (β : DifferentialForm (𝓡 3) Y 1)
    (w : DifferentialForm (𝓡 3) Y 2) :
    integralTopForm h oY (DifferentialForm.wedge (k := 1) (l := 2) β w) =
      metricFormL2Inner h (metricHodgeStar3One h oY β) w := by
  let : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    Module.nontrivial_of_finrank_pos (by rw [oY.dimension_eq]; norm_num)
  have e1 : integralTopForm h oY (DifferentialForm.wedge (k := 1) (l := 2) β w) =
      metricFormL2Inner h β (metricHodgeStar3Two h oY w) := by
    conv_lhs => rw [← metricHodgeStar3One_two h oY w]
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun x => topFormDensity_eq_of_eq_smul h oY _ x _
      (wedge_metricHodgeStar3One_apply h oY β (metricHodgeStar3Two h oY w) x)
  rw [e1, ← metricFormL2Inner_metricHodgeStar3One h oY β (metricHodgeStar3Two h oY w),
    metricHodgeStar3One_two]

/-- The integral of a top form is the integral of its star. -/
theorem integralTopForm_eq_integral_star (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (σ : DifferentialForm (𝓡 3) Y 3) :
    integralTopForm h oY σ =
      ∫ y, metricHodgeStar3Three h oY σ y ![] ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h := by
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun y => topFormDensity_eq_of_eq_smul h oY _ y _ ?_
  conv_lhs => rw [← metricHodgeStar3Zero_three h oY σ]
  ext v
  rw [metricHodgeStar3Zero_apply_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    mul_comm]

/-- **The slice integrals of a three-form on `Y × ℝ` depend continuously on the slice.** -/
theorem continuous_integralTopForm_slice (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) :
    Continuous fun u => integralTopForm h oY (slice u w) := by
  set ν := normal (metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h oY) w)
    with hν
  have e : (fun u => integralTopForm h oY (slice u w)) = fun u =>
      -∫ y, DifferentialForm.toFunction ν (y, u) ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h := by
    funext u
    rw [integralTopForm_eq_integral_star, ← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hs := slice_normal_hodgeStarThreeForm_product h oY w u
    rw [← hν] at hs
    have hs' : metricHodgeStar3Three h oY (slice u w) = -slice u ν := by rw [hs, neg_neg]
    show metricHodgeStar3Three h oY (slice u w) y ![] = -DifferentialForm.toFunction ν (y, u)
    rw [hs', DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      slice_apply_empty]
    have : ν ((y, u) : Y × ℝ) ![] = DifferentialForm.toFunction ν (y, u) :=
      congrArg (ν ((y, u) : Y × ℝ)).toFun (funext fun i => Fin.elim0 i)
    rw [this]
    ring
  rw [e]
  have : MeasureTheory.IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts h
  have hc : Continuous (Function.uncurry fun (u : ℝ) (y : Y) => DifferentialForm.toFunction ν (y, u)) :=
    (DifferentialForm.contMDiff_toFunction ν).continuous.comp (continuous_snd.prodMk continuous_fst)
  have := continuous_parametric_integral_of_continuous
    (μ := riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) hc (isCompact_univ (X := Y))
  simp only [MeasureTheory.Measure.restrict_univ] at this
  exact this.neg

end YPairings

section Isotropy

open Collar SpectralEta

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

namespace CylindricalEnd

/-- **Stokes on the end**: for a closed three-form `τ` on `U`, `∫_0^∞ R_T'(u) ∫_Y τ|_u du = 0`. -/
theorem integral_cutoff_slice_closed (C : CylindricalEnd U Y g o h oY)
    (τ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3)
    (hτ : DifferentialForm.exteriorDerivative τ = 0) {T : ℝ} (hT : 0 < T) :
    ∫ u in Set.Ioi (0 : ℝ), _root_.deriv (fun t => endRamp (t - T)) u *
      integralTopForm h oY (slice u (DifferentialForm.pullback C.toFun C.contMDiff τ)) = 0 := by
  have hz : ∀ x, topFormDensity g o (DifferentialForm.exteriorDerivative τ) x = 0 := by
    intro x
    rw [hτ]
    exact topFormDensity_eq_of_eq_smul g o _ x 0 (by rw [zero_smul]; rfl)
  have hI := C.integral_endCutoff_mul τ hT ((MeasureTheory.integrable_zero _ _ _).congr
    (Filter.Eventually.of_forall fun x => (hz x).symm))
  simp only [hz, mul_zero, MeasureTheory.integral_zero] at hI
  linarith

omit [T2Space U] [SigmaCompactSpace U] in
private theorem iso_norm_le (x k : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) :
    ‖Analysis.smoothFormToAlternatingL2 h 0 x.1 - Analysis.smoothFormToAlternatingL2 h 0 k.1‖ ≤
        ‖evenFormToL2 h x - evenFormToL2 h k‖ ∧
      ‖Analysis.smoothFormToAlternatingL2 h 2 x.2 - Analysis.smoothFormToAlternatingL2 h 2 k.2‖ ≤
        2 * ‖evenFormToL2 h x - evenFormToL2 h k‖ := by
  have e : ‖evenFormToL2 h x - evenFormToL2 h k‖ ^ 2 =
      metricFormL2Inner h (x - k).1 (x - k).1 + metricFormL2Inner h (x - k).2 (x - k).2 := by
    rw [← map_sub, ← real_inner_self_eq_norm_sq, inner_evenFormToL2]
  have h0 : ‖Analysis.smoothFormToAlternatingL2 h 0 x.1 - Analysis.smoothFormToAlternatingL2 h 0 k.1‖ ^ 2
      = metricFormL2Inner h (x - k).1 (x - k).1 := by
    rw [← map_sub, ← real_inner_self_eq_norm_sq, Analysis.smoothFormToAlternatingL2_inner]
    simp
  have h2 : ‖Analysis.smoothFormToAlternatingL2 h 2 x.2 - Analysis.smoothFormToAlternatingL2 h 2 k.2‖ ^ 2
      = 2 * metricFormL2Inner h (x - k).2 (x - k).2 := by
    rw [← map_sub, ← real_inner_self_eq_norm_sq, Analysis.smoothFormToAlternatingL2_inner]
    simp [Nat.factorial]
  have na := norm_nonneg (Analysis.smoothFormToAlternatingL2 h 0 x.1 -
    Analysis.smoothFormToAlternatingL2 h 0 k.1)
  have nc := norm_nonneg (Analysis.smoothFormToAlternatingL2 h 2 x.2 -
    Analysis.smoothFormToAlternatingL2 h 2 k.2)
  have nb := norm_nonneg (evenFormToL2 h x - evenFormToL2 h k)
  generalize ‖Analysis.smoothFormToAlternatingL2 h 0 x.1 - Analysis.smoothFormToAlternatingL2 h 0 k.1‖
    = a at h0 na ⊢
  generalize ‖Analysis.smoothFormToAlternatingL2 h 2 x.2 - Analysis.smoothFormToAlternatingL2 h 2 k.2‖
    = c at h2 nc ⊢
  generalize ‖evenFormToL2 h x - evenFormToL2 h k‖ = b at e nb ⊢
  generalize metricFormL2Inner h (x - k).1 (x - k).1 = p at h0 e
  generalize metricFormL2Inner h (x - k).2 (x - k).2 = q at h2 e
  constructor
  · exact (pow_le_pow_iff_left₀ na nb two_ne_zero).mp (by nlinarith)
  · exact (pow_le_pow_iff_left₀ nc (by positivity) two_ne_zero).mp (by nlinarith)

omit [T2Space U] [SigmaCompactSpace U] in
/-- The `L²` slices of an extended solution converge (even part, degrees `0` and `2`). -/
theorem tendsto_slice_even (C : CylindricalEnd U Y g o h oY) (ψ : C.extKernelMinus)
    {k : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2}
    (hk : evenFormToL2 h k = (C.limitValue ψ).1) :
    Filter.Tendsto (fun u => Analysis.smoothFormToAlternatingL2 h 0 (C.evenSlices ψ.1 (u + 1)).1)
        Filter.atTop (nhds (Analysis.smoothFormToAlternatingL2 h 0 k.1)) ∧
      Filter.Tendsto (fun u => Analysis.smoothFormToAlternatingL2 h 2 (C.evenSlices ψ.1 (u + 1)).2)
        Filter.atTop (nhds (Analysis.smoothFormToAlternatingL2 h 2 k.2)) := by
  have ht := (C.tendsto_limitValue ψ).1
  rw [← hk] at ht
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp ht
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun u => (iso_norm_le _ k).1) hn), tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun u => (iso_norm_le _ k).2) ?_)⟩
  simpa using hn.const_mul 2

omit [T2Space U] [SigmaCompactSpace U] in
/-- Same for the odd part. -/
theorem tendsto_slice_odd (C : CylindricalEnd U Y g o h oY) (ψ : C.extKernelMinus)
    {k : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2}
    (hk : evenFormToL2 h k = (C.limitValue ψ).2) :
    Filter.Tendsto (fun u => Analysis.smoothFormToAlternatingL2 h 0 (C.oddSlices ψ.1 (u + 1)).1)
        Filter.atTop (nhds (Analysis.smoothFormToAlternatingL2 h 0 k.1)) ∧
      Filter.Tendsto (fun u => Analysis.smoothFormToAlternatingL2 h 2 (C.oddSlices ψ.1 (u + 1)).2)
        Filter.atTop (nhds (Analysis.smoothFormToAlternatingL2 h 2 k.2)) := by
  have ht := (C.tendsto_limitValue ψ).2
  rw [← hk] at ht
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp ht
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun u => (iso_norm_le _ k).1) hn), tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun u => (iso_norm_le _ k).2) ?_)⟩
  simpa using hn.const_mul 2

private theorem iso_shift {S : ℝ → ℝ} {L : ℝ}
    (hS : Filter.Tendsto (fun u => S (u + 1)) Filter.atTop (nhds L)) :
    Filter.Tendsto S Filter.atTop (nhds L) := by
  have := hS.comp (Filter.tendsto_atTop_add_const_right _ (-1) Filter.tendsto_id)
  refine this.congr fun u => ?_
  simp

omit [T2Space U] [SigmaCompactSpace U] in
/-- The slice integral of `ψ₀ ∧ φ₃` in terms of the even and odd slices. -/
theorem sliceIntegral_zero_three (C : CylindricalEnd U Y g o h oY)
    (ψ φ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4) (u : ℝ) :
    integralTopForm h oY (slice u (DifferentialForm.pullback C.toFun C.contMDiff
        (DifferentialForm.wedge (k := 0) (l := 3) ψ.1 φ.2.2.2.1))) =
      -inner ℝ (Analysis.smoothFormToAlternatingL2 h 0 (C.evenSlices ψ u).1)
        (Analysis.smoothFormToAlternatingL2 h 0 (C.oddSlices φ u).1) := by
  rw [DifferentialForm.pullback_wedge, slice_wedge, integralTopForm_wedge_zero_three,
    Analysis.smoothFormToAlternatingL2_inner]
  unfold evenSlices oddSlices
  rw [evenOddStar_symm_apply, map_neg]
  have e : ∀ (a b : DifferentialForm (𝓡 3) Y 0), metricFormL2Inner h a (-b) =
      -metricFormL2Inner h a b := fun a b => by
    rw [show -b = (-1 : ℝ) • b from (neg_one_smul ℝ b).symm, metricFormL2Inner_smul_right]
    ring
  rw [e]
  simp

omit [T2Space U] [SigmaCompactSpace U] in
/-- The slice integral of `φ₁ ∧ ψ₂` in terms of the even and odd slices. -/
theorem sliceIntegral_one_two (C : CylindricalEnd U Y g o h oY)
    (ψ φ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4) (u : ℝ) :
    integralTopForm h oY (slice u (DifferentialForm.pullback C.toFun C.contMDiff
        (DifferentialForm.wedge (k := 1) (l := 2) φ.2.1 ψ.2.2.1))) =
      (1 / 2 : ℝ) * inner ℝ (Analysis.smoothFormToAlternatingL2 h 2 (C.oddSlices φ u).2)
        (Analysis.smoothFormToAlternatingL2 h 2 (C.evenSlices ψ u).2) := by
  rw [DifferentialForm.pullback_wedge, slice_wedge, integralTopForm_wedge_one_two,
    Analysis.smoothFormToAlternatingL2_inner]
  unfold evenSlices oddSlices
  rw [evenOddStar_symm_apply]
  simp [Nat.factorial]

/-- **Isotropy of limiting values (degrees 0 and 3).** If `ψ₀` and `φ₃` are closed, the degree-0
parts of the even limit of `ψ` and of the odd limit of `φ` are `L²`-orthogonal. -/
theorem limit_orthogonal_zero (C : CylindricalEnd U Y g o h oY) (ψ φ : C.extKernelMinus)
    (hψ : DifferentialForm.exteriorDerivative ψ.1.1 = 0)
    (hφ : DifferentialForm.exteriorDerivative φ.1.2.2.2.1 = 0)
    {k k' : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2}
    (hk : evenFormToL2 h k = (C.limitValue ψ).1) (hk' : evenFormToL2 h k' = (C.limitValue φ).2) :
    metricFormL2Inner h k.1 k'.1 = 0 := by
  have hdτ := DeRham.exteriorDerivative_wedge_eq_zero hψ hφ
  have hlim := (Filter.Tendsto.inner (𝕜 := ℝ) (C.tendsto_slice_even ψ hk).1
    (C.tendsto_slice_odd φ hk').1).neg
  have e : (fun u => -inner ℝ (Analysis.smoothFormToAlternatingL2 h 0 (C.evenSlices ψ.1 (u + 1)).1)
      (Analysis.smoothFormToAlternatingL2 h 0 (C.oddSlices φ.1 (u + 1)).1)) =
      fun u => integralTopForm h oY (slice (u + 1) (DifferentialForm.pullback C.toFun C.contMDiff
        (DifferentialForm.wedge (k := 0) (l := 3) ψ.1.1 φ.1.2.2.2.1))) :=
    funext fun u => (C.sliceIntegral_zero_three ψ.1 φ.1 (u + 1)).symm
  rw [e] at hlim
  have h0 := eq_zero_of_cutoff_integrals (continuous_integralTopForm_slice h oY _)
    (iso_shift hlim) (fun T hT => C.integral_cutoff_slice_closed _ hdτ hT)
  rw [Analysis.smoothFormToAlternatingL2_inner] at h0
  simpa using h0

/-- **Isotropy of limiting values (degrees 1 and 2).** If `φ₁` and `ψ₂` are closed, the degree-2
parts of the even limit of `ψ` and of the odd limit of `φ` are `L²`-orthogonal. -/
theorem limit_orthogonal_two (C : CylindricalEnd U Y g o h oY) (ψ φ : C.extKernelMinus)
    (hψ : DifferentialForm.exteriorDerivative ψ.1.2.2.1 = 0)
    (hφ : DifferentialForm.exteriorDerivative φ.1.2.1 = 0)
    {k k' : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2}
    (hk : evenFormToL2 h k = (C.limitValue ψ).1) (hk' : evenFormToL2 h k' = (C.limitValue φ).2) :
    metricFormL2Inner h k'.2 k.2 = 0 := by
  have hdτ := DeRham.exteriorDerivative_wedge_eq_zero hφ hψ
  have hlim := ((C.tendsto_slice_odd φ hk').2.inner (C.tendsto_slice_even ψ hk).2).const_mul
    (1 / 2 : ℝ)
  have e : (fun u => (1 / 2 : ℝ) * inner ℝ
      (Analysis.smoothFormToAlternatingL2 h 2 (C.oddSlices φ.1 (u + 1)).2)
      (Analysis.smoothFormToAlternatingL2 h 2 (C.evenSlices ψ.1 (u + 1)).2)) =
      fun u => integralTopForm h oY (slice (u + 1) (DifferentialForm.pullback C.toFun C.contMDiff
        (DifferentialForm.wedge (k := 1) (l := 2) φ.1.2.1 ψ.1.2.2.1))) :=
    funext fun u => (C.sliceIntegral_one_two ψ.1 φ.1 (u + 1)).symm
  rw [e] at hlim
  have h0 := eq_zero_of_cutoff_integrals (continuous_integralTopForm_slice h oY _)
    (iso_shift hlim) (fun T hT => C.integral_cutoff_slice_closed _ hdτ hT)
  rw [Analysis.smoothFormToAlternatingL2_inner] at h0
  simp [Nat.factorial] at h0
  exact h0

end CylindricalEnd

end Isotropy

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

section PairingDim

variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

/-- Two subspaces of a finite-dimensional `Z`, orthogonal for a form that is definite on `Z`, have
total dimension at most `dim Z`. -/
theorem finrank_add_le_of_pairing (β : A → A → ℝ) (P Q Z : Submodule ℝ A) [FiniteDimensional ℝ Z]
    (hP : P ≤ Z) (hQ : Q ≤ Z) (horth : ∀ x ∈ P, ∀ y ∈ Q, β x y = 0)
    (hdef : ∀ x ∈ Z, β x x = 0 → x = 0) :
    Module.finrank ℝ P + Module.finrank ℝ Q ≤ Module.finrank ℝ Z := by
  have : FiniteDimensional ℝ P := Submodule.finiteDimensional_of_le hP
  have : FiniteDimensional ℝ Q := Submodule.finiteDimensional_of_le hQ
  have hinf : P ⊓ Q = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact hdef x (hP hx.1) (horth x hx.1 x hx.2)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [hinf, finrank_bot, add_zero] at hsum
  rw [← hsum]
  exact Submodule.finrank_mono (sup_le hP hQ)

/-- **Isotropic limiting data.** Let `V ⊆ (A × B) × (A × B)` be finite-dimensional with components in
`Z₀`, `Z₂`, and the first and second halves orthogonal componentwise for forms definite on `Z₀`,
`Z₂`. Then `dim V ≤ dim Z₀ + dim Z₂`. -/
theorem finrank_le_of_isotropic (V : Submodule ℝ ((A × B) × (A × B))) [FiniteDimensional ℝ V]
    (Z₀ : Submodule ℝ A) (Z₂ : Submodule ℝ B) [FiniteDimensional ℝ Z₀] [FiniteDimensional ℝ Z₂]
    (β₀ : A → A → ℝ) (β₂ : B → B → ℝ)
    (hV : ∀ v ∈ V, v.1.1 ∈ Z₀ ∧ v.1.2 ∈ Z₂ ∧ v.2.1 ∈ Z₀ ∧ v.2.2 ∈ Z₂)
    (ho₀ : ∀ v ∈ V, ∀ w ∈ V, β₀ v.1.1 w.2.1 = 0) (ho₂ : ∀ v ∈ V, ∀ w ∈ V, β₂ v.1.2 w.2.2 = 0)
    (hd₀ : ∀ x ∈ Z₀, β₀ x x = 0 → x = 0) (hd₂ : ∀ x ∈ Z₂, β₂ x x = 0 → x = 0) :
    Module.finrank ℝ V ≤ Module.finrank ℝ Z₀ + Module.finrank ℝ Z₂ := by
  let P0 := V.map ((LinearMap.fst ℝ A B).comp (LinearMap.fst ℝ _ _))
  let P2 := V.map ((LinearMap.snd ℝ A B).comp (LinearMap.fst ℝ _ _))
  let Q0 := V.map ((LinearMap.fst ℝ A B).comp (LinearMap.snd ℝ _ _))
  let Q2 := V.map ((LinearMap.snd ℝ A B).comp (LinearMap.snd ℝ _ _))
  have h1 : Module.finrank ℝ V ≤ Module.finrank ℝ P0 + Module.finrank ℝ P2 +
      Module.finrank ℝ Q0 + Module.finrank ℝ Q2 := by
    let f1 : V →ₗ[ℝ] P0 := (((LinearMap.fst ℝ A B).comp (LinearMap.fst ℝ _ _)).comp
      V.subtype).codRestrict P0 (fun v => Submodule.mem_map_of_mem v.2)
    let f2 : V →ₗ[ℝ] P2 := (((LinearMap.snd ℝ A B).comp (LinearMap.fst ℝ _ _)).comp
      V.subtype).codRestrict P2 (fun v => Submodule.mem_map_of_mem v.2)
    let f3 : V →ₗ[ℝ] Q0 := (((LinearMap.fst ℝ A B).comp (LinearMap.snd ℝ _ _)).comp
      V.subtype).codRestrict Q0 (fun v => Submodule.mem_map_of_mem v.2)
    let f4 : V →ₗ[ℝ] Q2 := (((LinearMap.snd ℝ A B).comp (LinearMap.snd ℝ _ _)).comp
      V.subtype).codRestrict Q2 (fun v => Submodule.mem_map_of_mem v.2)
    have hinj : Function.Injective (f1.prod (f2.prod (f3.prod f4))) := by
      intro v w hvw
      have e1 := congrArg (fun z => ((z.1 : P0) : A)) hvw
      have e2 := congrArg (fun z => ((z.2.1 : P2) : B)) hvw
      have e3 := congrArg (fun z => ((z.2.2.1 : Q0) : A)) hvw
      have e4 := congrArg (fun z => ((z.2.2.2 : Q2) : B)) hvw
      exact Subtype.ext (Prod.ext (Prod.ext e1 e2) (Prod.ext e3 e4))
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_prod] at this
    omega
  have hP0 : P0 ≤ Z₀ := by rintro _ ⟨v, hv, rfl⟩; exact (hV v hv).1
  have hP2 : P2 ≤ Z₂ := by rintro _ ⟨v, hv, rfl⟩; exact (hV v hv).2.1
  have hQ0 : Q0 ≤ Z₀ := by rintro _ ⟨v, hv, rfl⟩; exact (hV v hv).2.2.1
  have hQ2 : Q2 ≤ Z₂ := by rintro _ ⟨v, hv, rfl⟩; exact (hV v hv).2.2.2
  have o0 := finrank_add_le_of_pairing β₀ P0 Q0 Z₀ hP0 hQ0
    (by rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩; exact ho₀ v hv w hw) hd₀
  have o2 := finrank_add_le_of_pairing β₂ P2 Q2 Z₂ hP2 hQ2
    (by rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩; exact ho₂ v hv w hw) hd₂
  omega

/-- `dim (p × q) = dim p + dim q` for a product of submodules. -/
theorem finrank_submodule_prod (p : Submodule ℝ A) (q : Submodule ℝ B) [FiniteDimensional ℝ p]
    [FiniteDimensional ℝ q] :
    Module.finrank ℝ (p.prod q) = Module.finrank ℝ p + Module.finrank ℝ q := by
  let e : p.prod q ≃ₗ[ℝ] p × q :=
    { toFun := fun u => (⟨u.1.1, (Submodule.mem_prod.mp u.2).1⟩, ⟨u.1.2, (Submodule.mem_prod.mp u.2).2⟩)
      invFun := fun v => ⟨(v.1, v.2), Submodule.mem_prod.mpr ⟨v.1.2, v.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

end PairingDim

section LimitDim

open Collar SpectralEta

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

omit [CompactSpace Y] in
/-- The `L²` pairing of smooth forms on `Y` is definite. -/
theorem metricFormL2Inner_self_eq_zero_iff {k : ℕ} (x : DifferentialForm (𝓡 3) Y k)
    [CompactSpace Y] (hx : metricFormL2Inner h x x = 0) : x = 0 := by
  have e := Analysis.smoothFormToAlternatingL2_inner h x x
  rw [hx, mul_zero] at e
  exact Analysis.smoothFormToAlternatingL2_injective h k ((inner_self_eq_zero.mp e).trans
    (map_zero _).symm)

omit [CompactSpace Y] in
/-- `dim ker B = dim ker Δ₀ + dim ker Δ₂` (both finite). -/
theorem finrank_kerB_eq [CompactSpace Y] :
    FiniteDimensional ℝ (LinearMap.ker (metricHodgeLaplacian3Zero h oY)) ∧
      FiniteDimensional ℝ (LinearMap.ker (metricHodgeLaplacian3Two h oY)) ∧
      Module.finrank ℝ (LinearMap.ker (evenSignatureOperator3 h oY)) =
        Module.finrank ℝ (LinearMap.ker (metricHodgeLaplacian3Zero h oY)) +
          Module.finrank ℝ (LinearMap.ker (metricHodgeLaplacian3Two h oY)) := by
  have hfd := (kernelDimEven_eq_finrank h oY).1
  have hW := ker_evenSignatureOperator3 h oY
  have hK0 : FiniteDimensional ℝ (LinearMap.ker (metricHodgeLaplacian3Zero h oY)) := by
    let f : LinearMap.ker (metricHodgeLaplacian3Zero h oY) →ₗ[ℝ]
        LinearMap.ker (evenSignatureOperator3 h oY) :=
      { toFun := fun x => ⟨(x.1, 0), by rw [hW]; exact Submodule.mem_prod.mpr ⟨x.2, zero_mem _⟩⟩
        map_add' := fun x y => Subtype.ext (Prod.ext rfl (add_zero 0).symm)
        map_smul' := fun c x => Subtype.ext (Prod.ext rfl (smul_zero c).symm) }
    exact FiniteDimensional.of_injective f fun x y hxy =>
      Subtype.ext (congrArg (fun z => (z.1 : DifferentialForm (𝓡 3) Y 0 ×
        DifferentialForm (𝓡 3) Y 2).1) hxy)
  have hK2 : FiniteDimensional ℝ (LinearMap.ker (metricHodgeLaplacian3Two h oY)) := by
    let f : LinearMap.ker (metricHodgeLaplacian3Two h oY) →ₗ[ℝ]
        LinearMap.ker (evenSignatureOperator3 h oY) :=
      { toFun := fun x => ⟨(0, x.1), by rw [hW]; exact Submodule.mem_prod.mpr ⟨zero_mem _, x.2⟩⟩
        map_add' := fun x y => Subtype.ext (Prod.ext (add_zero 0).symm rfl)
        map_smul' := fun c x => Subtype.ext (Prod.ext (smul_zero c).symm rfl) }
    exact FiniteDimensional.of_injective f fun x y hxy =>
      Subtype.ext (congrArg (fun z => (z.1 : DifferentialForm (𝓡 3) Y 0 ×
        DifferentialForm (𝓡 3) Y 2).2) hxy)
  refine ⟨hK0, hK2, ?_⟩
  rw [← finrank_submodule_prod]
  exact (LinearEquiv.ofEq _ _ hW).finrank_eq

namespace CylindricalEnd

/-- **Named hypothesis (closedness of extended solutions)**: the components of every extended `L²`
solution of `D⁻` are closed (APS I: extended `L²` solutions of the signature operator are harmonic
forms). -/
def ExtendedSolutionsClosed (C : CylindricalEnd U Y g o h oY) : Prop :=
  ∀ ψ ∈ C.extKernelMinus, DifferentialForm.exteriorDerivative ψ.1 = 0 ∧
    DifferentialForm.exteriorDerivative ψ.2.1 = 0 ∧ DifferentialForm.exteriorDerivative ψ.2.2.1 = 0 ∧
      DifferentialForm.exteriorDerivative ψ.2.2.2.1 = 0

/-- The limiting data as smooth forms: pairs `(k, k')` with `E k, E k'` a limiting value. -/
def limitData (C : CylindricalEnd U Y g o h oY) :
    Submodule ℝ ((DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) ×
      (DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2)) :=
  (LinearMap.range C.limitValue).comap ((evenFormToL2 h).prodMap (evenFormToL2 h))

omit [T2Space U] [SigmaCompactSpace U] in
theorem limitData_mem_ker (C : CylindricalEnd U Y g o h oY) {v} (hv : v ∈ C.limitData) :
    v.1 ∈ LinearMap.ker (evenSignatureOperator3 h oY) ∧
      v.2 ∈ LinearMap.ker (evenSignatureOperator3 h oY) := by
  obtain ⟨ψ, hψ⟩ := hv
  have hE := evenFormToL2_injective h
  obtain ⟨k, hk, ek⟩ := exists_mem_ker_zeroModeProjection h oY (evenFormToL2 h (C.evenSlices ψ.1 1))
  obtain ⟨k', hk', ek'⟩ := exists_mem_ker_zeroModeProjection h oY
    (evenFormToL2 h (C.oddSlices ψ.1 1))
  have h1 : evenFormToL2 h v.1 = evenFormToL2 h k := (congrArg Prod.fst hψ).symm.trans ek.symm
  have h2 : evenFormToL2 h v.2 = evenFormToL2 h k' := (congrArg Prod.snd hψ).symm.trans ek'.symm
  rw [hE h1, hE h2]
  exact ⟨hk, hk'⟩

omit [T2Space U] [SigmaCompactSpace U] in
theorem exists_of_mem_limitData (C : CylindricalEnd U Y g o h oY) {v} (hv : v ∈ C.limitData) :
    ∃ ψ : C.extKernelMinus, evenFormToL2 h v.1 = (C.limitValue ψ).1 ∧
      evenFormToL2 h v.2 = (C.limitValue ψ).2 := by
  obtain ⟨ψ, hψ⟩ := hv
  exact ⟨ψ, (congrArg Prod.fst hψ).symm, (congrArg Prod.snd hψ).symm⟩

omit [T2Space U] [SigmaCompactSpace U] in
theorem finrank_limitData (C : CylindricalEnd U Y g o h oY) :
    FiniteDimensional ℝ C.limitData ∧
      Module.finrank ℝ C.limitData = Module.finrank ℝ (LinearMap.range C.limitValue) := by
  have := C.finDim_range_limitValue
  have hE := evenFormToL2_injective h
  have hΦ : Function.Injective ((evenFormToL2 h).prodMap (evenFormToL2 h)) := fun a b hab =>
    Prod.ext (hE (congrArg Prod.fst hab)) (hE (congrArg Prod.snd hab))
  have hmap : C.limitData.map ((evenFormToL2 h).prodMap (evenFormToL2 h)) =
      LinearMap.range C.limitValue := by
    refine Submodule.map_comap_eq_of_le (le_trans C.range_limitValue_le ?_)
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact ⟨((a : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2),
      (b : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2)), rfl⟩
  have eV := Submodule.equivMapOfInjective _ hΦ C.limitData
  rw [hmap] at eV
  exact ⟨LinearEquiv.finiteDimensional eV.symm, eV.finrank_eq⟩

/-- **The upper bound `h_∞ ≤ h(B_ev)`.** If the components of extended solutions are closed, the
limiting values span at most `kernelDimEven` dimensions (Stokes isotropy
`limit_orthogonal_zero`/`_two` + definiteness of the `L²` pairing of harmonic forms of `Y`). -/
theorem finrank_range_limitValue_le (C : CylindricalEnd U Y g o h oY)
    (hcl : C.ExtendedSolutionsClosed) :
    Module.finrank ℝ (LinearMap.range C.limitValue) ≤ kernelDimEven h oY := by
  obtain ⟨hfdV, hV⟩ := C.finrank_limitData
  have hK := finrank_kerB_eq (h := h) (oY := oY)
  have := hK.1
  have := hK.2.1
  have hk2 : kernelDimEven h oY = Module.finrank ℝ (LinearMap.ker (evenSignatureOperator3 h oY)) :=
    (kernelDimEven_eq_finrank h oY).2
  refine le_of_eq_of_le hV.symm (le_trans ?_ (le_of_eq (hK.2.2.symm.trans hk2.symm)))
  have hW := ker_evenSignatureOperator3 h oY
  refine finrank_le_of_isotropic C.limitData (LinearMap.ker (metricHodgeLaplacian3Zero h oY))
    (LinearMap.ker (metricHodgeLaplacian3Two h oY)) (metricFormL2Inner h)
    (fun x y => metricFormL2Inner h y x)
    ?_ ?_ ?_ (fun x _ hx => metricFormL2Inner_self_eq_zero_iff x hx)
    (fun x _ hx => metricFormL2Inner_self_eq_zero_iff x hx)
  · intro v hv
    obtain ⟨h1, h2⟩ := C.limitData_mem_ker hv
    rw [hW] at h1 h2
    exact ⟨(Submodule.mem_prod.mp h1).1, (Submodule.mem_prod.mp h1).2,
      (Submodule.mem_prod.mp h2).1, (Submodule.mem_prod.mp h2).2⟩
  · intro v hv w hw
    obtain ⟨ψ, hψ1, -⟩ := C.exists_of_mem_limitData hv
    obtain ⟨φ, -, hφ2⟩ := C.exists_of_mem_limitData hw
    exact C.limit_orthogonal_zero ψ φ (hcl ψ.1 ψ.2).1 (hcl φ.1 φ.2).2.2.2 hψ1 hφ2
  · intro v hv w hw
    obtain ⟨ψ, hψ1, -⟩ := C.exists_of_mem_limitData hv
    obtain ⟨φ, -, hφ2⟩ := C.exists_of_mem_limitData hw
    exact C.limit_orthogonal_two ψ φ (hcl ψ.1 ψ.2).2.2.1 (hcl φ.1 φ.2).2.1 hψ1 hφ2

end CylindricalEnd

end LimitDim

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

section Reversal

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- **The time-first orientation of the reversed cross-section is the reversed one.** -/
theorem timeFirstOrientation_opposite_orientation (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (p : Y × ℝ) :
    (timeFirstOrientation h oY.opposite).orientation p =
      -(timeFirstOrientation h oY).orientation p := by
  unfold timeFirstOrientation
  rw [DifferentialForm.orientation_orientation, DifferentialForm.orientation_orientation,
    neg_rayOfNeZero, ray_eq_iff]
  have e : (timeFirstForm (metricVolumeForm h oY.opposite) p) =
      -(timeFirstForm (metricVolumeForm h oY) p) := by
    ext v
    rw [ContinuousAlternatingMap.neg_apply, timeFirstForm_apply, timeFirstForm_apply]
    simp only [metricVolumeForm_apply, metricVolumeFormAt_opposite,
      ContinuousAlternatingMap.neg_apply]
    ring
  have e' : (timeFirstForm (metricVolumeForm h oY.opposite) p).toAlternatingMap =
      -(timeFirstForm (metricVolumeForm h oY) p).toAlternatingMap := by
    rw [e]
    rfl
  rw [e']
  exact SameRay.rfl

variable [T2Space Y] [CompactSpace Y]

/-- `h(B_ev)` does not depend on the orientation. -/
theorem kernelDimEven_opposite (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) :
    kernelDimEven h oY.opposite = kernelDimEven h oY := by
  rw [(kernelDimEven_eq_finrank h oY.opposite).2, (kernelDimEven_eq_finrank h oY).2,
    evenSignatureOperator3_opposite, LinearMap.ker_neg]

end Reversal

section ReversedEnd

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

/-- **The cylindrical end for the reversed orientations** (`o'` = `-o` pointwise, `oY.opposite`). -/
def CylindricalEnd.reverse (C : CylindricalEnd U Y g o h oY)
    (o' : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4)
    (ho' : ∀ x, o'.orientation x = -o.orientation x) :
    CylindricalEnd U Y g o' h oY.opposite where
  toFun := C.toFun
  contMDiff := C.contMDiff
  isOpenEmbedding := C.isOpenEmbedding
  deriv := C.deriv
  deriv_apply := C.deriv_apply
  isometry := C.isometry
  orientation p hp := by
    rw [timeFirstOrientation_opposite_orientation, Orientation.map_neg, C.orientation p hp, ho']
  isCompact_compl := C.isCompact_compl
  isClosed_image_Ici := C.isClosed_image_Ici

end ReversedEnd

section IndexSplit

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

/-- `apsIndexEnd = dim ker_{L²} D⁺ − dim ker_{L²} D⁻ − h_∞`. -/
theorem CylindricalEnd.apsIndexEnd_eq_kernels (C : CylindricalEnd U Y g o h oY)
    [FiniteDimensional ℝ (l2DiracKernelMinus g o)] :
    C.apsIndexEnd = ((Module.finrank ℝ (l2DiracKernelPlus g o) : ℤ) -
      Module.finrank ℝ (l2DiracKernelMinus g o)) -
        Module.finrank ℝ (LinearMap.range C.limitValue) := by
  obtain ⟨-, hdim⟩ := C.finrank_extKernelMinus
  unfold CylindricalEnd.apsIndexEnd
  rw [hdim]
  push_cast
  ring

end IndexSplit

section T1Final

open DeRham IndexTheory.Topology

attribute [local instance] interiorOpensChartedSpace DeRham.interiorOpens_isManifoldSig
  DeRham.interiorOpens_sigmaCompactSig

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
  [IsManifold (𝓡∂ 4) ∞ K] [T2Space K] [CompactSpace K]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K))}
  {o : ManifoldOrientation (𝓡∂ 4) K 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

/-- On `int K`, `ker_{L²} D⁻` is finite-dimensional. -/
theorem CylindricalEnd.finiteDim_l2DiracKernelMinus
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY) :
    FiniteDimensional ℝ (l2DiracKernelMinus g (interiorOrientation o)) := by
  have := finiteDimensional_l2ClosedFunctions o g
  have := C.finiteDim_l2HarmonicOneForms
  have := C.finiteDimensional_l2Harmonic
  exact LinearEquiv.finiteDimensional C.l2DiracKernelMinusEquiv.symm

/-- **T1 without hypotheses on the limiting values**: `apsIndexEnd = boundarySignature − h_∞`. -/
theorem CylindricalEnd.apsIndexEnd_eq_sub
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY)
    (hreg : WeakHarmonicTwoFormsSmooth g (interiorOrientation o)) :
    C.apsIndexEnd = boundarySignature o - Module.finrank ℝ (LinearMap.range C.limitValue) := by
  have := C.finiteDim_l2DiracKernelMinus
  have e := C.apsIndexEnd_eq_kernels
  have s := C.boundarySig_eq_l2Index hreg
  omega

/-- **T1 + the APS index formula for both orientations ⇒ the APS signature theorem.** Let `C` be
a cylindrical end on `int K` and `C'` its reversal. Assume Weyl's lemma (both orientations),
closedness of extended solutions (both orientations), and the APS index formula
`apsIndexEnd = I − h(B_ev) − η` for `o` and `apsIndexEnd = −I − h(B_ev) + η` for `−o`. Then the
limiting values have dimension exactly `h(B_ev)` and `boundarySignature o = I − η`. -/
theorem CylindricalEnd.boundarySig_eq_of_index
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY)
    (hreg : WeakHarmonicTwoFormsSmooth g (interiorOrientation o))
    (hreg' : WeakHarmonicTwoFormsSmooth g (interiorOrientation o.opposite))
    (hcl : C.ExtendedSolutionsClosed)
    (hcl' : (C.reverse (interiorOrientation o.opposite)
      (fun _ => rfl)).ExtendedSolutionsClosed)
    (I η : ℝ) (hA : (C.apsIndexEnd : ℝ) = I - kernelDimEven h oY - η)
    (hA' : ((C.reverse (interiorOrientation o.opposite)
      (fun _ => rfl)).apsIndexEnd : ℝ) =
        -I - kernelDimEven h oY + η) :
    (boundarySignature o : ℝ) = I - η ∧
      Module.finrank ℝ (LinearMap.range C.limitValue) = kernelDimEven h oY := by
  have e1 := C.apsIndexEnd_eq_sub hreg
  have e2 := (C.reverse (interiorOrientation o.opposite) (fun _ => rfl)).apsIndexEnd_eq_sub hreg'
  have hs := boundarySignature_opposite o
  have b1 := C.finrank_range_limitValue_le hcl
  have b2 := (C.reverse (interiorOrientation o.opposite) (fun _ => rfl)).finrank_range_limitValue_le
    hcl'
  have hk := kernelDimEven_opposite h oY
  have hsum : (C.apsIndexEnd : ℝ) + ((C.reverse (interiorOrientation o.opposite)
      (fun _ => rfl)).apsIndexEnd : ℝ) = -2 * (kernelDimEven h oY : ℝ) := by
    linarith
  have hsumZ : C.apsIndexEnd + (C.reverse (interiorOrientation o.opposite)
      (fun _ => rfl)).apsIndexEnd = -2 * (kernelDimEven h oY : ℤ) := by
    exact_mod_cast hsum
  have heq : Module.finrank ℝ (LinearMap.range C.limitValue) = kernelDimEven h oY := by
    omega
  have hZ : boundarySignature o = C.apsIndexEnd + kernelDimEven h oY := by
    omega
  have hR : (boundarySignature o : ℝ) = C.apsIndexEnd + kernelDimEven h oY := by
    exact_mod_cast hZ
  exact ⟨by linarith, heq⟩

end T1Final

end IndexTheory

end
