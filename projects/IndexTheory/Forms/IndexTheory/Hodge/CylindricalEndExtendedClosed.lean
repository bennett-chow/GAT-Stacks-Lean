import IndexTheory.Hodge.CylindricalEndExtended

/-!
# Extended `L²` solutions of the signature operator are closed (Gaffney with bounded strips)

Let `C` be a cylindrical end `Y × [0,∞) ⊂ U`, `ψ_T` the cut-offs (`endCutoff`), and
`S_T = e(Y × [T, T+1])` the strips.
* `cutoff_sq_d_zero_le_eps`, `cutoff_sq_d_one_le_eps`: for any smooth `f`
  (or one-form `φ`) with `δ df = 0`, `∫ ψ_T² |df|² ≤ (M²/ε) ∫_{S_T} |f|² + ε ∫_{S_T} ψ_T² |df|²`
  (no integrability hypothesis).
* `eq_zero_of_cutoff_bound_bdd`: if the strip integrals of `Q` are bounded, this estimate forces
  `P = 0` (the cut-off integrals increase and are bounded, so their increments over the strips
  tend to `0`).
* `d_eq_zero_of_bdd_zero`, `d_eq_zero_of_bdd_one`, `d_eq_zero_of_dirac_bdd`:
  bounded-strip versions of Gaffney's lemma and of the closedness half of `dirac_eq_zero_iff`.
* `lintegral_strip_totalNormSq`: the strip integral of `Σ|ψ_k|²` is `∫_T^{T+1} 2 E(u) du`
  (`ψ ∈ Ω⁻`); `exists_strip_bound`: it is bounded for `ψ ∈ ext⁻`.
* `CylindricalEnd.d_eq_zero_of_mem_ext`: every component of an extended solution `ψ ∈ ext⁻` is
  closed (this is `CylindricalEnd.ExtendedSolutionsClosed`).
-/

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

section BoundedGaffney

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

local notation "Ω" k => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k
local notation "μU" => riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g

namespace CylindricalEnd

/-- `ψ_T² P` is integrable for continuous `P` (compact support). -/
theorem integrable_cutoff_sq_mul (C : CylindricalEnd U Y g o h oY) (T : ℝ) {P : U → ℝ}
    (hPc : Continuous P) : Integrable (fun x => C.endCutoff T x ^ 2 * P x) μU := by
  obtain ⟨hFval, -, hFc⟩ := C.cutoffSq_facts T
  have : IsFiniteMeasureOnCompacts μU := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  refine (((C.contMDiff_endCutoff T).continuous.pow 2).mul hPc).integrable_of_hasCompactSupport ?_
  refine hFc.of_isClosed_subset isClosed_closure (closure_mono fun y hy h0 => hy ?_)
  show C.endCutoff T y ^ 2 * _ = 0
  rw [← hFval y, h0]
  simp

/-- **The cut-off estimate for functions, without integrability.** If `δ df = 0`, then for every
`ε > 0`, `∫ ψ_T² |df|² ≤ (M²/ε) ∫_{strip} |f|² + ε ∫_{strip} ψ_T² |df|²`. -/
theorem cutoff_sq_d_zero_le_eps (C : CylindricalEnd U Y g o h oY) {T : ℝ} (hT : 0 < T)
    {M : ℝ} (hM : ∀ s, |_root_.deriv endRamp s| ≤ M) {f : Ω 0}
    (hδ : metricCodifferentialOneForm g o (DifferentialForm.exteriorDerivative f) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x, C.endCutoff T x ^ 2 * metricExteriorInnerAt g x
        (DifferentialForm.exteriorDerivative f x) (DifferentialForm.exteriorDerivative f x) ∂μU ≤
      M ^ 2 / ε * (∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
        metricExteriorInnerAt g x (f x) (f x) ∂μU) +
      ε * ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
        C.endCutoff T x ^ 2 * metricExteriorInnerAt g x
          (DifferentialForm.exteriorDerivative f x) (DifferentialForm.exteriorDerivative f x) ∂μU := by
  obtain ⟨hFval, hdF, hFc⟩ := C.cutoffSq_facts T
  set Fz := DifferentialForm.ofFunction (C.endCutoff T) (C.contMDiff_endCutoff T) with hFzdef
  set F := DifferentialForm.wedge (k := 0) (l := 0) Fz Fz with hFdef
  set ψ := DifferentialForm.exteriorDerivative f with hψdef
  set dz := DifferentialForm.exteriorDerivative Fz with hdzdef
  set S := C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)) with hSdef
  have : IsFiniteMeasureOnCompacts μU := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hSc : IsCompact S := (isCompact_univ.prod isCompact_Icc).image C.contMDiff.continuous
  have hdz0 : ∀ x, x ∉ S → dz x = 0 := fun x hx => C.d_endCutoff_eq_zero T hx
  have hdzle := fun x => C.norm_d_endCutoff_le hT hM x
  set α := DifferentialForm.wedge (k := 0) (l := 0) F f with hαdef
  have hαc : IsCompact (closure {x | α x ≠ 0}) :=
    hFc.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 =>
      hx (wedge_apply_eq_zero_of_left F f h0))
  have hdα : DifferentialForm.exteriorDerivative α =
      DifferentialForm.wedge (k := 1) (l := 0) (DifferentialForm.exteriorDerivative F) f +
        DifferentialForm.wedge (k := 0) (l := 1) F ψ :=
    exteriorDerivative_wedge_zero_zero F f
  have hdαc : IsCompact (closure {x | DifferentialForm.exteriorDerivative α x ≠ 0}) := by
    refine (hSc.union hFc).of_isClosed_subset isClosed_closure (closure_minimal ?_
      (hSc.isClosed.union isClosed_closure))
    intro x hx
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    apply hx
    have hF0 : F x = 0 := by
      by_contra h1
      exact hn.2 (subset_closure h1)
    have e1 : DifferentialForm.wedge (k := 1) (l := 0) (DifferentialForm.exteriorDerivative F) f x
        = 0 := by
      rw [wedge_one_zero_form_apply, hdF, hdz0 x hn.1, smul_zero, smul_zero]
    have e2 := wedge_apply_eq_zero_of_left F ψ hF0
    rw [hdα, DifferentialForm.add_apply, e1]
    exact (zero_add _).trans e2
  have hG := metricFormL2Inner_d_zero_of_isCompact g o hαc hdαc ψ
  rw [hδ, metricFormL2Inner_zero_right] at hG
  have hpt : ∀ x, C.endCutoff T x ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x) =
      metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (ψ x) -
        metricExteriorInnerAt g x
          (DifferentialForm.wedge (k := 1) (l := 0) (DifferentialForm.exteriorDerivative F) f x)
          (ψ x) := by
    intro x
    rw [hdα, DifferentialForm.add_apply, metricExteriorInnerAt_add_left,
      wedge_zero_one_form_apply, metricExteriorInnerAt_smul_left, hFval]
    ring
  have hcont : ∀ (a b : Ω 1), Continuous fun x => metricExteriorInnerAt g x (a x) (b x) :=
    fun a b => (contMDiff_metricExteriorInnerAt g a b).continuous
  have hint1 : Integrable (fun x => metricExteriorInnerAt g x
      (DifferentialForm.exteriorDerivative α x) (ψ x)) μU := by
    refine (hcont _ _).integrable_of_hasCompactSupport ?_
    refine hdαc.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx ?_)
    show metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (ψ x) = 0
    rw [h0, metricExteriorInnerAt_zero_left]
  have hβ0 : ∀ x, x ∉ S →
      DifferentialForm.wedge (k := 1) (l := 0) (DifferentialForm.exteriorDerivative F) f x = 0 := by
    intro x hx
    rw [wedge_one_zero_form_apply, hdF, hdz0 x hx, smul_zero, smul_zero]
  have hint2 : Integrable (fun x => metricExteriorInnerAt g x
      (DifferentialForm.wedge (k := 1) (l := 0) (DifferentialForm.exteriorDerivative F) f x)
      (ψ x)) μU := by
    refine (hcont _ _).integrable_of_hasCompactSupport ?_
    refine hSc.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx => ?_)
      hSc.isClosed)
    by_contra hn
    apply hx
    show metricExteriorInnerAt g x _ (ψ x) = 0
    rw [hβ0 x hn, metricExteriorInnerAt_zero_left]
  have hI : ∫ x, C.endCutoff T x ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x) ∂μU =
      -∫ x, metricExteriorInnerAt g x
        (DifferentialForm.wedge (k := 1) (l := 0) (DifferentialForm.exteriorDerivative F) f x)
        (ψ x) ∂μU := by
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_sub hint1 hint2]
    have h0 : ∫ x, metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (ψ x) ∂μU
        = 0 := hG
    rw [h0, zero_sub]
  have hbd : ∀ x, -metricExteriorInnerAt g x
      (DifferentialForm.wedge (k := 1) (l := 0) (DifferentialForm.exteriorDerivative F) f x)
      (ψ x) ≤ M ^ 2 / ε * S.indicator (fun y => metricExteriorInnerAt g y (f y) (f y)) x +
        ε * S.indicator (fun y => C.endCutoff T y ^ 2 *
          metricExteriorInnerAt g y (ψ y) (ψ y)) x := by
    intro x
    have hP := metricExteriorInnerAt_self_nonneg g x (ψ x)
    have hf2 : metricExteriorInnerAt g x (f x) (f x) = f x ![] ^ 2 := by
      rw [metricExteriorInnerAt_zeroForm g o (by norm_num) x, sq]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS, hf2, wedge_one_zero_form_apply, hdF,
        smul_smul, metricExteriorInnerAt_smul_left]
      set a := metricExteriorInnerAt g x (dz x) (ψ x)
      have ha : a ^ 2 ≤ M ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x) := by
        refine (metricExteriorInnerAt_sq_le g x (dz x) (ψ x)).trans ?_
        exact mul_le_mul_of_nonneg_right (hdzle x) hP
      set u := ε * (C.endCutoff T x ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x))
      set v := M ^ 2 / ε * f x ![] ^ 2
      have hu : 0 ≤ u := mul_nonneg hε.le (mul_nonneg (sq_nonneg _) hP)
      have hv : 0 ≤ v := mul_nonneg (div_nonneg (sq_nonneg M) hε.le) (sq_nonneg _)
      have hsq : (f x ![] * (2 * C.endCutoff T x) * a) ^ 2 ≤ (v + u) ^ 2 := by
        have h1 : (f x ![] * (2 * C.endCutoff T x) * a) ^ 2 ≤
            4 * (f x ![] ^ 2 * C.endCutoff T x ^ 2) *
              (M ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x)) := by
          have h2 : (f x ![] * (2 * C.endCutoff T x) * a) ^ 2 =
              4 * (f x ![] ^ 2 * C.endCutoff T x ^ 2) * a ^ 2 := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_left ha (by positivity)
        refine h1.trans ?_
        have h3 : 4 * (f x ![] ^ 2 * C.endCutoff T x ^ 2) *
            (M ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x)) = 4 * v * u := by
          have hεne := hε.ne'
          simp only [u, v]
          field_simp
        rw [h3]
        nlinarith [sq_nonneg (u - v)]
      have := abs_le_of_sq_le_sq hsq (add_nonneg hv hu)
      exact (neg_le_abs _).trans this
    · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxS, hβ0 x hxS,
        metricExteriorInnerAt_zero_left, neg_zero, mul_zero, mul_zero, add_zero]
  have hint3 : Integrable (S.indicator fun y => metricExteriorInnerAt g y (f y) (f y)) μU :=
    ((contMDiff_metricExteriorInnerAt g f f).continuous.continuousOn.integrableOn_compact hSc).integrable_indicator
      hSc.isClosed.measurableSet
  have hint4 : Integrable (S.indicator fun y => C.endCutoff T y ^ 2 *
      metricExteriorInnerAt g y (ψ y) (ψ y)) μU :=
    ((((C.contMDiff_endCutoff T).continuous.pow 2).mul (hcont ψ ψ)).continuousOn.integrableOn_compact
      hSc).integrable_indicator hSc.isClosed.measurableSet
  have hmono := MeasureTheory.integral_mono hint2.neg ((hint3.const_mul (M ^ 2 / ε)).add
    (hint4.const_mul ε)) hbd
  simp only [Pi.neg_apply, Pi.add_apply] at hmono
  rw [integral_neg, ← hI, integral_add (hint3.const_mul (M ^ 2 / ε)) (hint4.const_mul ε),
    integral_const_mul, integral_const_mul, integral_indicator hSc.isClosed.measurableSet,
    integral_indicator hSc.isClosed.measurableSet] at hmono
  exact hmono

/-- **The cut-off estimate for one-forms, without integrability.** If `δ dφ = 0`, then for every
`ε > 0`, `∫ ψ_T² |dφ|² ≤ (M²/ε) ∫_{strip} |φ|² + ε ∫_{strip} ψ_T² |dφ|²`. -/
theorem cutoff_sq_d_one_le_eps (C : CylindricalEnd U Y g o h oY) {T : ℝ} (hT : 0 < T)
    {M : ℝ} (hM : ∀ s, |_root_.deriv endRamp s| ≤ M) {φ : Ω 1}
    (hδ : metricCodifferentialTwoForm g o (DifferentialForm.exteriorDerivative φ) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x, C.endCutoff T x ^ 2 * metricExteriorInnerAt g x
        (DifferentialForm.exteriorDerivative φ x) (DifferentialForm.exteriorDerivative φ x) ∂μU ≤
      M ^ 2 / ε * (∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
        metricExteriorInnerAt g x (φ x) (φ x) ∂μU) +
      ε * ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
        C.endCutoff T x ^ 2 * metricExteriorInnerAt g x
          (DifferentialForm.exteriorDerivative φ x) (DifferentialForm.exteriorDerivative φ x) ∂μU := by
  obtain ⟨hFval, hdF, hFc⟩ := C.cutoffSq_facts T
  set Fz := DifferentialForm.ofFunction (C.endCutoff T) (C.contMDiff_endCutoff T) with hFzdef
  set F := DifferentialForm.wedge (k := 0) (l := 0) Fz Fz with hFdef
  set ψ := DifferentialForm.exteriorDerivative φ with hψdef
  set dz := DifferentialForm.exteriorDerivative Fz with hdzdef
  set S := C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)) with hSdef
  have : IsFiniteMeasureOnCompacts μU := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hSc : IsCompact S := (isCompact_univ.prod isCompact_Icc).image C.contMDiff.continuous
  have hdz0 : ∀ x, x ∉ S → dz x = 0 := fun x hx => C.d_endCutoff_eq_zero T hx
  have hdzle := fun x => C.norm_d_endCutoff_le hT hM x
  have hdFφ : ∀ x, DifferentialForm.wedge (k := 1) (l := 1)
      (DifferentialForm.exteriorDerivative F) φ x =
      (2 * C.endCutoff T x) • DifferentialForm.wedge (k := 1) (l := 1) dz φ x := by
    intro x
    change ContinuousAlternatingMap.wedgeProduct (DifferentialForm.exteriorDerivative F x) (φ x)
      (ContinuousLinearMap.mul ℝ ℝ) = (2 * C.endCutoff T x) •
      ContinuousAlternatingMap.wedgeProduct (dz x) (φ x) (ContinuousLinearMap.mul ℝ ℝ)
    rw [hdF]
    exact ContinuousAlternatingMap.smul_wedge _ _ _ _
  set α := DifferentialForm.wedge (k := 0) (l := 1) F φ with hαdef
  have hαc : IsCompact (closure {x | α x ≠ 0}) :=
    hFc.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 =>
      hx (wedge_apply_eq_zero_of_left F φ h0))
  have hdα : DifferentialForm.exteriorDerivative α =
      DifferentialForm.wedge (k := 1) (l := 1) (DifferentialForm.exteriorDerivative F) φ +
        DifferentialForm.wedge (k := 0) (l := 2) F ψ :=
    exteriorDerivative_wedge_zero_one F φ
  have hβ0 : ∀ x, x ∉ S → DifferentialForm.wedge (k := 1) (l := 1)
      (DifferentialForm.exteriorDerivative F) φ x = 0 := by
    intro x hx
    rw [hdFφ, wedge_apply_eq_zero_of_left dz φ (hdz0 x hx), smul_zero]
  have hdαc : IsCompact (closure {x | DifferentialForm.exteriorDerivative α x ≠ 0}) := by
    refine (hSc.union hFc).of_isClosed_subset isClosed_closure (closure_minimal ?_
      (hSc.isClosed.union isClosed_closure))
    intro x hx
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    apply hx
    have hF0 : F x = 0 := by
      by_contra h1
      exact hn.2 (subset_closure h1)
    have e2 := wedge_apply_eq_zero_of_left F ψ hF0
    rw [hdα, DifferentialForm.add_apply, hβ0 x hn.1]
    exact (zero_add _).trans e2
  have hG := metricFormL2Inner_d_one_of_isCompact g o hαc hdαc ψ
  rw [hδ, metricFormL2Inner_zero_right] at hG
  have hpt : ∀ x, C.endCutoff T x ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x) =
      metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (ψ x) -
        metricExteriorInnerAt g x (DifferentialForm.wedge (k := 1) (l := 1)
          (DifferentialForm.exteriorDerivative F) φ x) (ψ x) := by
    intro x
    rw [hdα, DifferentialForm.add_apply, metricExteriorInnerAt_add_left,
      wedge_zero_two_form_apply, metricExteriorInnerAt_smul_left, hFval]
    ring
  have hcont : ∀ (a b : Ω 2), Continuous fun x => metricExteriorInnerAt g x (a x) (b x) :=
    fun a b => (contMDiff_metricExteriorInnerAt g a b).continuous
  have hint1 : Integrable (fun x => metricExteriorInnerAt g x
      (DifferentialForm.exteriorDerivative α x) (ψ x)) μU := by
    refine (hcont _ _).integrable_of_hasCompactSupport ?_
    refine hdαc.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx ?_)
    show metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (ψ x) = 0
    rw [h0, metricExteriorInnerAt_zero_left]
  have hint2 : Integrable (fun x => metricExteriorInnerAt g x (DifferentialForm.wedge (k := 1)
      (l := 1) (DifferentialForm.exteriorDerivative F) φ x) (ψ x)) μU := by
    refine (hcont _ _).integrable_of_hasCompactSupport ?_
    refine hSc.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx => ?_)
      hSc.isClosed)
    by_contra hn
    apply hx
    show metricExteriorInnerAt g x _ (ψ x) = 0
    rw [hβ0 x hn, metricExteriorInnerAt_zero_left]
  have hI : ∫ x, C.endCutoff T x ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x) ∂μU =
      -∫ x, metricExteriorInnerAt g x (DifferentialForm.wedge (k := 1) (l := 1)
        (DifferentialForm.exteriorDerivative F) φ x) (ψ x) ∂μU := by
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_sub hint1 hint2]
    have h0 : ∫ x, metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (ψ x) ∂μU
        = 0 := hG
    rw [h0, zero_sub]
  have hbd : ∀ x, -metricExteriorInnerAt g x (DifferentialForm.wedge (k := 1) (l := 1)
      (DifferentialForm.exteriorDerivative F) φ x) (ψ x) ≤
      M ^ 2 / ε * S.indicator (fun y => metricExteriorInnerAt g y (φ y) (φ y)) x +
        ε * S.indicator (fun y => C.endCutoff T y ^ 2 *
          metricExteriorInnerAt g y (ψ y) (ψ y)) x := by
    intro x
    have hP := metricExteriorInnerAt_self_nonneg g x (ψ x)
    have hQ := metricExteriorInnerAt_self_nonneg g x (φ x)
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS, hdFφ,
        metricExteriorInnerAt_smul_left]
      set W := DifferentialForm.wedge (k := 1) (l := 1) dz φ x
      set a := metricExteriorInnerAt g x W (ψ x)
      have hW : metricExteriorInnerAt g x W W ≤ M ^ 2 * metricExteriorInnerAt g x (φ x) (φ x) := by
        refine (metricExteriorInnerAt_wedge_one_one_le g o x (dz x) (φ x)).trans ?_
        exact mul_le_mul_of_nonneg_right (hdzle x) hQ
      have ha : a ^ 2 ≤ M ^ 2 * metricExteriorInnerAt g x (φ x) (φ x) *
          metricExteriorInnerAt g x (ψ x) (ψ x) := by
        refine (metricExteriorInnerAt_sq_le g x W (ψ x)).trans ?_
        exact mul_le_mul_of_nonneg_right hW hP
      set u := ε * (C.endCutoff T x ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x))
      set v := M ^ 2 / ε * metricExteriorInnerAt g x (φ x) (φ x)
      have hu : 0 ≤ u := mul_nonneg hε.le (mul_nonneg (sq_nonneg _) hP)
      have hv : 0 ≤ v := mul_nonneg (div_nonneg (sq_nonneg M) hε.le) hQ
      have hsq : ((2 * C.endCutoff T x) * a) ^ 2 ≤ (v + u) ^ 2 := by
        have h1 : ((2 * C.endCutoff T x) * a) ^ 2 ≤
            4 * C.endCutoff T x ^ 2 * (M ^ 2 * metricExteriorInnerAt g x (φ x) (φ x) *
              metricExteriorInnerAt g x (ψ x) (ψ x)) := by
          have h2 : ((2 * C.endCutoff T x) * a) ^ 2 = 4 * C.endCutoff T x ^ 2 * a ^ 2 := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_left ha (by positivity)
        refine h1.trans ?_
        have h3 : 4 * C.endCutoff T x ^ 2 * (M ^ 2 * metricExteriorInnerAt g x (φ x) (φ x) *
            metricExteriorInnerAt g x (ψ x) (ψ x)) = 4 * v * u := by
          have hεne := hε.ne'
          simp only [u, v]
          field_simp
        rw [h3]
        nlinarith [sq_nonneg (u - v)]
      have := abs_le_of_sq_le_sq hsq (add_nonneg hv hu)
      exact (neg_le_abs _).trans this
    · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxS, hβ0 x hxS,
        metricExteriorInnerAt_zero_left, neg_zero, mul_zero, mul_zero, add_zero]
  have hint3 : Integrable (S.indicator fun y => metricExteriorInnerAt g y (φ y) (φ y)) μU :=
    ((contMDiff_metricExteriorInnerAt g φ φ).continuous.continuousOn.integrableOn_compact hSc).integrable_indicator
      hSc.isClosed.measurableSet
  have hint4 : Integrable (S.indicator fun y => C.endCutoff T y ^ 2 *
      metricExteriorInnerAt g y (ψ y) (ψ y)) μU :=
    ((((C.contMDiff_endCutoff T).continuous.pow 2).mul (hcont ψ ψ)).continuousOn.integrableOn_compact
      hSc).integrable_indicator hSc.isClosed.measurableSet
  have hmono := MeasureTheory.integral_mono hint2.neg ((hint3.const_mul (M ^ 2 / ε)).add
    (hint4.const_mul ε)) hbd
  simp only [Pi.neg_apply, Pi.add_apply] at hmono
  rw [integral_neg, ← hI, integral_add (hint3.const_mul (M ^ 2 / ε)) (hint4.const_mul ε),
    integral_const_mul, integral_const_mul, integral_indicator hSc.isClosed.measurableSet,
    integral_indicator hSc.isClosed.measurableSet] at hmono
  exact hmono

/-- The cut-off integrals `A(T) = ∫ ψ_T² P` increase with `T`. -/
theorem monotone_integral_cutoff_sq (C : CylindricalEnd U Y g o h oY) {P : U → ℝ}
    (hPc : Continuous P) (hP0 : ∀ x, 0 ≤ P x) :
    Monotone fun T => ∫ x, C.endCutoff T x ^ 2 * P x ∂μU := by
  intro T T' hTT
  refine MeasureTheory.integral_mono (C.integrable_cutoff_sq_mul T hPc)
    (C.integrable_cutoff_sq_mul T' hPc) fun y => ?_
  have ha := C.endCutoff_mem_Icc T y
  have hb := C.endCutoff_mono hTT y
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.1 hb 2) (hP0 y)

/-- The strip integral of `P` is at most `A(T+1) − A(T−1)`. -/
theorem integral_strip_le_sub (C : CylindricalEnd U Y g o h oY) {P : U → ℝ}
    (hPc : Continuous P) (hP0 : ∀ x, 0 ≤ P x) (T : ℝ) :
    ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)), P x ∂μU ≤
      (∫ x, C.endCutoff (T + 1) x ^ 2 * P x ∂μU) - ∫ x, C.endCutoff (T + -1) x ^ 2 * P x ∂μU := by
  have : IsFiniteMeasureOnCompacts μU := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hSc : IsCompact (C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1))) :=
    (isCompact_univ.prod isCompact_Icc).image C.contMDiff.continuous
  rw [← integral_indicator hSc.isClosed.measurableSet, ← integral_sub
    (C.integrable_cutoff_sq_mul _ hPc) (C.integrable_cutoff_sq_mul _ hPc)]
  refine MeasureTheory.integral_mono ((hPc.continuousOn.integrableOn_compact hSc).integrable_indicator
    hSc.isClosed.measurableSet) ((C.integrable_cutoff_sq_mul _ hPc).sub
      (C.integrable_cutoff_sq_mul _ hPc)) fun x => ?_
  by_cases hx : x ∈ C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1))
  · rw [Set.indicator_of_mem hx]
    obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
    have h1 : C.endCutoff (T + 1) (C.toFun p) = 1 := by
      rw [C.endCutoff_comp]
      exact endRamp_of_nonpos (by linarith [hp.2])
    have h2 : C.endCutoff (T + -1) (C.toFun p) = 0 := C.endCutoff_eq_zero _ (by linarith [hp.1])
    show P (C.toFun p) ≤ C.endCutoff (T + 1) (C.toFun p) ^ 2 * P (C.toFun p) -
      C.endCutoff (T + -1) (C.toFun p) ^ 2 * P (C.toFun p)
    rw [h1, h2]
    simp
  · rw [Set.indicator_of_notMem hx]
    show (0 : ℝ) ≤ C.endCutoff (T + 1) x ^ 2 * P x - C.endCutoff (T + -1) x ^ 2 * P x
    have ha := C.endCutoff_mem_Icc (T + -1) x
    have hb := C.endCutoff_mono (show T + -1 ≤ T + 1 by linarith) x
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.1 hb 2) (hP0 x))

/-- **From the bounded cut-off estimate to vanishing.** Let `P, Q ≥ 0` be continuous, with the
strip integrals of `Q` bounded, and `∫ ψ_T² P ≤ (M²/ε) ∫_{strip} Q + ε ∫_{strip} ψ_T² P` for all
`T, ε > 0`. Then `P = 0`. -/
theorem eq_zero_of_cutoff_bound_bdd (C : CylindricalEnd U Y g o h oY) {P Q : U → ℝ}
    (hPc : Continuous P) (hP0 : ∀ x, 0 ≤ P x) (M B : ℝ)
    (hQB : ∀ T : ℝ, 1 ≤ T →
      ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)), Q x ∂μU ≤ B)
    (hbd : ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∫ x, C.endCutoff T x ^ 2 * P x ∂μU ≤
      M ^ 2 / ε * (∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)), Q x ∂μU) +
        ε * ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
          C.endCutoff T x ^ 2 * P x ∂μU)
    (x : U) : P x = 0 := by
  have : IsFiniteMeasureOnCompacts μU := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  set A : ℝ → ℝ := fun T => ∫ x, C.endCutoff T x ^ 2 * P x ∂μU with hAdef
  have hAm : Monotone A := C.monotone_integral_cutoff_sq hPc hP0
  have hSc : ∀ T : ℝ, IsCompact (C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1))) :=
    fun T => (isCompact_univ.prod isCompact_Icc).image C.contMDiff.continuous
  have hSA : ∀ T : ℝ, ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
      C.endCutoff T x ^ 2 * P x ∂μU ≤ A T := fun T =>
    MeasureTheory.setIntegral_le_integral (C.integrable_cutoff_sq_mul T hPc)
      (Filter.Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (hP0 y))
  have hSP : ∀ T : ℝ, ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
      C.endCutoff T x ^ 2 * P x ∂μU ≤
        ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)), P x ∂μU := fun T =>
    MeasureTheory.setIntegral_mono_on
      ((((C.contMDiff_endCutoff T).continuous.pow 2).mul hPc).continuousOn.integrableOn_compact (hSc T))
      (hPc.continuousOn.integrableOn_compact (hSc T)) (hSc T).isClosed.measurableSet fun y _ => by
        have ha := C.endCutoff_mem_Icc T y
        have h1 : C.endCutoff T y ^ 2 ≤ 1 := pow_le_one₀ ha.1 ha.2
        nlinarith [hP0 y]
  have hAB : ∀ T : ℝ, 1 ≤ T → A T ≤ 4 * M ^ 2 * B := by
    intro T hT
    have h1 := hbd T (by linarith) (1 / 2) (by norm_num)
    have h2 := hSA T
    have h3 := mul_le_mul_of_nonneg_left (hQB T hT) (sq_nonneg M)
    have e : M ^ 2 / (1 / 2) = 2 * M ^ 2 := by ring
    rw [e] at h1
    show A T ≤ 4 * M ^ 2 * B
    nlinarith
  have hAbdd : ∀ T : ℝ, A T ≤ 4 * M ^ 2 * B := fun T =>
    (hAm (le_max_left T 1)).trans (hAB _ (le_max_right T 1))
  have hlim : Filter.Tendsto A Filter.atTop (nhds (⨆ T, A T)) :=
    tendsto_atTop_ciSup hAm ⟨4 * M ^ 2 * B, by rintro _ ⟨T, rfl⟩; exact hAbdd T⟩
  have hdiff : Filter.Tendsto (fun T => A (T + 1) - A (T + -1)) Filter.atTop (nhds 0) := by
    have h1 := hlim.comp (Filter.tendsto_atTop_add_const_right Filter.atTop 1 Filter.tendsto_id)
    have h2 := hlim.comp (Filter.tendsto_atTop_add_const_right Filter.atTop (-1)
      Filter.tendsto_id)
    have := h1.sub h2
    rw [sub_self] at this
    exact this
  obtain ⟨T₀, hx₀, hT₀⟩ := ((C.eventually_not_mem_image_Ici x).and
    (Filter.eventually_gt_atTop 0)).exists
  have hχ₀ : C.endCutoff T₀ x = 1 := C.endCutoff_eq_one T₀ hx₀
  have hA0 : A T₀ ≤ 0 := by
    by_contra hpos'
    have hpos : 0 < A T₀ := not_le.mp hpos'
    set η := A T₀ with hη
    set K : ℝ := M ^ 2 * |B| + 1 with hK
    have hK0 : 0 < K := by rw [hK]; positivity
    set ε : ℝ := 4 * K / η with hε
    have hε0 : 0 < ε := div_pos (by linarith) hpos
    have hev := hdiff.eventually (gt_mem_nhds (show (0 : ℝ) < η / (4 * ε) from div_pos hpos (by linarith)))
    obtain ⟨T, hTd, hTge⟩ := (hev.and (Filter.eventually_ge_atTop (max T₀ 2))).exists
    have hT1 : 1 ≤ T := le_trans (by norm_num) ((le_max_right T₀ 2).trans hTge)
    have hTT₀ : T₀ ≤ T := (le_max_left T₀ 2).trans hTge
    have hb := hbd T (by linarith) ε hε0
    have hq : M ^ 2 / ε * (∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
        Q x ∂μU) ≤ η / 4 := by
      have h1 : M ^ 2 / ε * (∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
          Q x ∂μU) ≤ M ^ 2 / ε * |B| :=
        mul_le_mul_of_nonneg_left ((hQB T hT1).trans (le_abs_self B))
          (div_nonneg (sq_nonneg M) hε0.le)
      have h2 : M ^ 2 / ε * |B| ≤ K / ε := by
        rw [div_mul_eq_mul_div]
        gcongr
        linarith [hK]
      have h3 : K / ε = η / 4 := by
        have := hK0.ne'
        have := hpos.ne'
        rw [hε]
        field_simp
      linarith
    have hp : ε * ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
        C.endCutoff T x ^ 2 * P x ∂μU ≤ η / 4 := by
      have h1 := (hSP T).trans (C.integral_strip_le_sub hPc hP0 T)
      have h2 : ε * ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
          C.endCutoff T x ^ 2 * P x ∂μU ≤ ε * (η / (4 * ε)) :=
        mul_le_mul_of_nonneg_left (h1.trans hTd.le) hε0.le
      have h3 : ε * (η / (4 * ε)) = η / 4 := by
        have := hε0.ne'
        field_simp
      linarith
    have hmono := hAm hTT₀
    have : η ≤ η / 2 := by
      show A T₀ ≤ A T₀ / 2
      have : A T ≤ η / 4 + η / 4 := hb.trans (add_le_add hq hp)
      linarith
    linarith
  have hAnn : 0 ≤ A T₀ := MeasureTheory.integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hP0 y)
  have hJ : A T₀ = 0 := le_antisymm hA0 hAnn
  let _ := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    (M := U) g
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg
    (fun y => mul_nonneg (sq_nonneg (C.endCutoff T₀ y)) (hP0 y))
    (C.integrable_cutoff_sq_mul T₀ hPc)).mp hJ
  have he := (((C.contMDiff_endCutoff T₀).continuous.pow 2).mul hPc).ae_eq_iff_eq μU
    continuous_const |>.mp hae
  have hx : C.endCutoff T₀ x ^ 2 * P x = 0 := congrFun he x
  rw [hχ₀, one_pow, one_mul] at hx
  exact hx

/-- **Gaffney on the cylindrical end, functions with bounded strip integrals.** If `δ df = 0` and
the integrals of `|f|²` over the strips `[T, T+1]` are bounded, then `df = 0`. -/
theorem d_eq_zero_of_bdd_zero (C : CylindricalEnd U Y g o h oY) {f : Ω 0} {B : ℝ}
    (hf : ∀ T : ℝ, 1 ≤ T → ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
      metricExteriorInnerAt g x (f x) (f x) ∂μU ≤ B)
    (hδ : metricCodifferentialOneForm g o (DifferentialForm.exteriorDerivative f) = 0) :
    DifferentialForm.exteriorDerivative f = 0 := by
  obtain ⟨M, hM⟩ := exists_abs_deriv_endRamp_le
  have hP := fun x => C.eq_zero_of_cutoff_bound_bdd
    (contMDiff_metricExteriorInnerAt g (DifferentialForm.exteriorDerivative f)
      (DifferentialForm.exteriorDerivative f)).continuous
    (fun x => metricExteriorInnerAt_self_nonneg g x _) M B hf
    (fun T hT ε hε => C.cutoff_sq_d_zero_le_eps hT hM hδ hε) x
  apply ContMDiffSection.ext
  intro x
  exact (metricExteriorInnerAt_self_eq_zero g x _).mp (hP x)

/-- **Gaffney on the cylindrical end, one-forms with bounded strip integrals.** If `δ dφ = 0` and
the integrals of `|φ|²` over the strips are bounded, then `dφ = 0`. -/
theorem d_eq_zero_of_bdd_one (C : CylindricalEnd U Y g o h oY) {φ : Ω 1} {B : ℝ}
    (hφ : ∀ T : ℝ, 1 ≤ T → ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
      metricExteriorInnerAt g x (φ x) (φ x) ∂μU ≤ B)
    (hδ : metricCodifferentialTwoForm g o (DifferentialForm.exteriorDerivative φ) = 0) :
    DifferentialForm.exteriorDerivative φ = 0 := by
  obtain ⟨M, hM⟩ := exists_abs_deriv_endRamp_le
  have hP := fun x => C.eq_zero_of_cutoff_bound_bdd
    (contMDiff_metricExteriorInnerAt g (DifferentialForm.exteriorDerivative φ)
      (DifferentialForm.exteriorDerivative φ)).continuous
    (fun x => metricExteriorInnerAt_self_nonneg g x _) M B hφ
    (fun T hT ε hε => C.cutoff_sq_d_one_le_eps hT hM hδ hε) x
  apply ContMDiffSection.ext
  intro x
  exact (metricExteriorInnerAt_self_eq_zero g x _).mp (hP x)

/-- **Bounded solutions of the signature operator are closed.** For a smooth `φ = (φ₀, …, φ₄)` with
`Dφ = 0` whose components of degree `0, 1, 4` have bounded strip integrals, every component is
closed. -/
theorem d_eq_zero_of_dirac_bdd (C : CylindricalEnd U Y g o h oY)
    (φ : (Ω 0) × (Ω 1) × (Ω 2) × (Ω 3) × (Ω 4)) {B : ℝ}
    (h0 : ∀ T : ℝ, 1 ≤ T → ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
      metricExteriorInnerAt g x (φ.1 x) (φ.1 x) ∂μU ≤ B)
    (h1 : ∀ T : ℝ, 1 ≤ T → ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
      metricExteriorInnerAt g x (φ.2.1 x) (φ.2.1 x) ∂μU ≤ B)
    (h4 : ∀ T : ℝ, 1 ≤ T → ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
      metricExteriorInnerAt g x (φ.2.2.2.2 x) (φ.2.2.2.2 x) ∂μU ≤ B)
    (hD : (signatureComplex4 g o).dirac φ = 0) :
    DifferentialForm.exteriorDerivative φ.1 = 0 ∧
      DifferentialForm.exteriorDerivative φ.2.1 = 0 ∧
      DifferentialForm.exteriorDerivative φ.2.2.1 = 0 ∧
      DifferentialForm.exteriorDerivative φ.2.2.2.1 = 0 := by
  obtain ⟨φ₀, φ₁, φ₂, φ₃, φ₄⟩ := φ
  simp only at h0 h1 h4 ⊢
  rw [signatureComplex4_dirac_apply] at hD
  simp only [Prod.mk_eq_zero] at hD
  obtain ⟨-, c1, c2, c3, c4⟩ := hD
  have hδ0 : metricCodifferentialOneForm g o (DifferentialForm.exteriorDerivative φ₀) = 0 := by
    rw [eq_neg_of_add_eq_zero_left c1, map_neg, metricCodifferentialOneForm_twoForm, neg_zero]
  have e0 := C.d_eq_zero_of_bdd_zero h0 hδ0
  have hδ1 : metricCodifferentialTwoForm g o (DifferentialForm.exteriorDerivative φ₁) = 0 := by
    rw [eq_neg_of_add_eq_zero_left c2, map_neg, metricCodifferentialTwoForm_threeForm, neg_zero]
  have e1 := C.d_eq_zero_of_bdd_one h1 hδ1
  set f := metricHodgeStarFourForm g o φ₄ with hfdef
  have hf : ∀ T : ℝ, 1 ≤ T → ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
      metricExteriorInnerAt g x (f x) (f x) ∂μU ≤ B := fun T hT =>
    (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
      metricExteriorInnerAt_hodgeStarFourForm g o φ₄ φ₄ x)).le.trans (h4 T hT)
  have h4' : metricCodifferentialFourForm g o φ₄ = -DifferentialForm.exteriorDerivative φ₂ :=
    eq_neg_of_add_eq_zero_right c3
  have hdf : DifferentialForm.exteriorDerivative f =
      -metricHodgeStarThreeForm g o (DifferentialForm.exteriorDerivative φ₂) := by
    have h5 : metricHodgeStarOneForm g o (DifferentialForm.exteriorDerivative f) =
        DifferentialForm.exteriorDerivative φ₂ := by
      have h6 := h4'
      rw [metricCodifferentialFourForm_apply] at h6
      exact neg_inj.mp h6
    have h7 := congrArg (metricHodgeStarThreeForm g o) h5
    rw [metricHodgeStarThreeForm_oneForm] at h7
    rw [← h7, neg_neg]
  have hδf : metricCodifferentialOneForm g o (DifferentialForm.exteriorDerivative f) = 0 := by
    rw [hdf, metricCodifferentialOneForm_apply, map_neg, metricHodgeStarOneForm_threeForm,
      neg_neg, DifferentialForm.exteriorDerivative_sq, map_zero, neg_zero]
  have ef := C.d_eq_zero_of_bdd_zero hf hδf
  have hs : metricHodgeStarThreeForm g o (DifferentialForm.exteriorDerivative φ₂) = 0 := by
    rw [ef] at hdf
    exact neg_eq_zero.mp hdf.symm
  have e2' : DifferentialForm.exteriorDerivative φ₂ = 0 := by
    have h8 := metricHodgeStarOneForm_threeForm g o (DifferentialForm.exteriorDerivative φ₂)
    rw [hs, map_zero] at h8
    exact neg_eq_zero.mp h8.symm
  exact ⟨e0, e1, e2', c4⟩

end CylindricalEnd

end BoundedGaffney

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

section ExtendedClosed

open Collar SpectralEta
open scoped ENNReal

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

local notation "μU" => riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g
local notation "μY" => riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h
local notation "Tup" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4

namespace CylindricalEnd

omit [T2Space U] [SigmaCompactSpace U] in
/-- **The slice integral of `Σ|ψ_k|²`** (`ψ ∈ Ω⁻`, `u ≥ 0`): `∫_Y Σ|ψ_k|²(e(y,u)) = 2 E(u)`. -/
theorem lintegral_slice_totalNormSq (C : CylindricalEnd U Y g o h oY) {ψ : Tup}
    (hψ : ψ ∈ (signatureComplex4 g o).minus) {u : ℝ} (hu0 : 0 ≤ u) :
    ∫⁻ y, ENNReal.ofReal (totalNormSq g ψ (C.toFun (y, u))) ∂μY =
      ENNReal.ofReal (2 * C.sliceEnergy ψ u) := by
  simp_rw [C.totalNormSq_end_minus hψ _ hu0]
  rw [C.sliceEnergy_eq ψ u]
  unfold metricFormL2Inner
  have i1 := integrable_metricExteriorInnerAt h
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1))
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1))
  have i2 := integrable_metricExteriorInnerAt h
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1))
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1))
  have i3 := integrable_metricExteriorInnerAt h
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1))
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1))
  have i4 := integrable_metricExteriorInnerAt h
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1))
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1))
  have hI := (((i1.add i2).add i3).add i4).const_mul 2
  have e : ∫ y, 2 * (metricExteriorInnerAt h y
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y)
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y) +
      metricExteriorInnerAt h y (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y)
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y) +
      metricExteriorInnerAt h y (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y)
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y) +
      metricExteriorInnerAt h y
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y)
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y)) ∂μY =
      2 * ((∫ y, metricExteriorInnerAt h y
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y)
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y) ∂μY) +
      (∫ y, metricExteriorInnerAt h y (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y)
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y) ∂μY) +
      (∫ y, metricExteriorInnerAt h y
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y)
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y) ∂μY) +
      (∫ y, metricExteriorInnerAt h y
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y)
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y) ∂μY)) := by
    rw [integral_const_mul]
    congr 1
    rw [integral_add, integral_add, integral_add]
    · exact i1
    · exact i2
    · exact i1.add i2
    · exact i3
    · exact (i1.add i2).add i3
    · exact i4
  rw [← e]
  refine (ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun y => ?_)).symm
  have := metricExteriorInnerAt_self_nonneg h y
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y)
  have := metricExteriorInnerAt_self_nonneg h y
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y)
  have := metricExteriorInnerAt_self_nonneg h y
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y)
  have := metricExteriorInnerAt_self_nonneg h y
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y)
  show (0 : ℝ) ≤ 2 * (_ + _ + _ + _)
  positivity

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace Y] in
/-- A point `e(y, u)` lies in the strip `e(Y × [T, T+1])` iff `u ∈ [T, T+1]`. -/
theorem mem_strip_iff (C : CylindricalEnd U Y g o h oY) (T : ℝ) (y : Y) (u : ℝ) :
    C.toFun (y, u) ∈ C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)) ↔
      u ∈ Set.Icc T (T + 1) := by
  constructor
  · rintro ⟨p, ⟨-, hp⟩, hpe⟩
    have := C.isOpenEmbedding.injective hpe
    rw [this] at hp
    exact hp
  · intro hu
    exact ⟨(y, u), ⟨Set.mem_univ _, hu⟩, rfl⟩

/-- **The strip integral of `Σ|ψ_k|²` in terms of the slice energy** (`ψ ∈ Ω⁻`, `T > 0`). -/
theorem lintegral_strip_totalNormSq (C : CylindricalEnd U Y g o h oY) {ψ : Tup}
    (hψ : ψ ∈ (signatureComplex4 g o).minus) {T : ℝ} (hT : 0 < T) :
    ∫⁻ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
        ENNReal.ofReal (totalNormSq g ψ x) ∂μU =
      ∫⁻ u in Set.Icc T (T + 1), ENNReal.ofReal (2 * C.sliceEnergy ψ u) := by
  set S := C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)) with hSdef
  set E := C.toFun '' {p : Y × ℝ | 0 < p.2} with hEdef
  have hSc : IsCompact S := (isCompact_univ.prod isCompact_Icc).image C.contMDiff.continuous
  have hSm : MeasurableSet S := hSc.isClosed.measurableSet
  have hsub : S ⊆ E := by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    exact ⟨p, lt_of_lt_of_le hT hp.1, rfl⟩
  set G : U → ℝ≥0∞ := fun x => ENNReal.ofReal (totalNormSq g ψ x) with hGdef
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp (continuous_totalNormSq ψ).measurable
  have h1 : ∫⁻ x in S, G x ∂μU = ∫⁻ x in E, S.indicator G x ∂μU := by
    rw [lintegral_indicator hSm, Measure.restrict_restrict hSm, Set.inter_eq_left.mpr hsub]
  rw [h1, C.lintegral_image_end' _ (hGm.indicator hSm)]
  have h2 : ∀ u : ℝ, 0 < u → ∫⁻ y, S.indicator G (C.toFun (y, u)) ∂μY =
      (Set.Icc T (T + 1)).indicator (fun u => ENNReal.ofReal (2 * C.sliceEnergy ψ u)) u := by
    intro u hu
    by_cases hmem : u ∈ Set.Icc T (T + 1)
    · rw [Set.indicator_of_mem hmem, ← C.lintegral_slice_totalNormSq hψ hu.le]
      refine lintegral_congr fun y => ?_
      rw [Set.indicator_of_mem ((C.mem_strip_iff T y u).mpr hmem)]
    · rw [Set.indicator_of_notMem hmem]
      have : ∀ y, S.indicator G (C.toFun (y, u)) = 0 := fun y =>
        Set.indicator_of_notMem (fun hm => hmem ((C.mem_strip_iff T y u).mp hm)) _
      simp only [this, lintegral_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun u hu => h2 u hu),
    lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr (show Set.Icc T (T + 1) ⊆ Set.Ioi 0 from
      fun u hu => lt_of_lt_of_le hT hu.1)]

/-- **Extended solutions have bounded strip integrals**: for `ψ ∈ ext⁻` there is `B` with
`∫_{e(Y × [T, T+1])} Σ|ψ_k|² ≤ B` for all `T ≥ 1`. -/
theorem exists_strip_bound (C : CylindricalEnd U Y g o h oY) {ψ : Tup}
    (hψ : ψ ∈ C.extKernelMinus) : ∃ B : ℝ, ∀ T : ℝ, 1 ≤ T →
      ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)), totalNormSq g ψ x ∂μU ≤ B := by
  obtain ⟨hmin, -, c, hc⟩ := (C.mem_ext_iff_bounded ψ).mp hψ
  have : IsFiniteMeasureOnCompacts μU := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  refine ⟨4 * c ^ 2, fun T hT => ?_⟩
  have hSc : IsCompact (C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1))) :=
    (isCompact_univ.prod isCompact_Icc).image C.contMDiff.continuous
  have hE : ∀ u ∈ Set.Icc T (T + 1), 2 * C.sliceEnergy ψ u ≤ 4 * c ^ 2 := by
    intro u hu
    have hu1 : 0 ≤ u - 1 := by linarith [hu.1]
    obtain ⟨he, ho⟩ := hc (u - 1) hu1
    rw [sub_add_cancel] at he ho
    have he0 := norm_nonneg (evenFormToL2 h (C.evenSlices ψ u))
    have ho0 := norm_nonneg (evenFormToL2 h (C.oddSlices ψ u))
    unfold sliceEnergy
    nlinarith [mul_le_mul he he he0 (he0.trans he), mul_le_mul ho ho ho0 (ho0.trans ho)]
  have hlin : ∫⁻ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
      ENNReal.ofReal (totalNormSq g ψ x) ∂μU ≤ ENNReal.ofReal (4 * c ^ 2) := by
    rw [C.lintegral_strip_totalNormSq hmin (by linarith)]
    calc ∫⁻ u in Set.Icc T (T + 1), ENNReal.ofReal (2 * C.sliceEnergy ψ u)
        ≤ ∫⁻ u in Set.Icc T (T + 1), ENNReal.ofReal (4 * c ^ 2) :=
          setLIntegral_mono measurable_const fun u hu => ENNReal.ofReal_le_ofReal (hE u hu)
      _ = ENNReal.ofReal (4 * c ^ 2) := by
          rw [setLIntegral_const, Real.volume_Icc, show T + 1 - T = 1 by ring, ENNReal.ofReal_one,
            mul_one]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x =>
    totalNormSq_nonneg ψ x) (continuous_totalNormSq ψ).aestronglyMeasurable]
  have h4 : 0 ≤ 4 * c ^ 2 := by positivity
  calc (∫⁻ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
        ENNReal.ofReal (totalNormSq g ψ x) ∂μU).toReal
      ≤ (ENNReal.ofReal (4 * c ^ 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    _ = 4 * c ^ 2 := ENNReal.toReal_ofReal h4

/-- A component bound from the total norm on a strip. -/
theorem integral_strip_le_of_le (C : CylindricalEnd U Y g o h oY) (ψ : Tup) {P : U → ℝ}
    (hPc : Continuous P) (hP : ∀ x, P x ≤ totalNormSq g ψ x) (T : ℝ) :
    ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)), P x ∂μU ≤
      ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)), totalNormSq g ψ x ∂μU := by
  have : IsFiniteMeasureOnCompacts μU := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hSc : IsCompact (C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1))) :=
    (isCompact_univ.prod isCompact_Icc).image C.contMDiff.continuous
  exact MeasureTheory.setIntegral_mono_on (hPc.continuousOn.integrableOn_compact hSc)
    ((continuous_totalNormSq ψ).continuousOn.integrableOn_compact hSc)
    hSc.isClosed.measurableSet fun x _ => hP x

/-- **Extended `L²` solutions of `D⁻` are closed** (APS I, extended solutions are harmonic): every
component of `ψ ∈ ext⁻` is closed. This is `ExtendedSolutionsClosed`. -/
theorem d_eq_zero_of_mem_ext (C : CylindricalEnd U Y g o h oY) {ψ : Tup}
    (hψ : ψ ∈ C.extKernelMinus) :
    DifferentialForm.exteriorDerivative ψ.1 = 0 ∧
      DifferentialForm.exteriorDerivative ψ.2.1 = 0 ∧
      DifferentialForm.exteriorDerivative ψ.2.2.1 = 0 ∧
      DifferentialForm.exteriorDerivative ψ.2.2.2.1 = 0 := by
  obtain ⟨B, hB⟩ := C.exists_strip_bound hψ
  have hD := hψ.2.1
  have n0 := fun x => metricExteriorInnerAt_self_nonneg g x (ψ.1 x)
  have n1 := fun x => metricExteriorInnerAt_self_nonneg g x (ψ.2.1 x)
  have n2 := fun x => metricExteriorInnerAt_self_nonneg g x (ψ.2.2.1 x)
  have n3 := fun x => metricExteriorInnerAt_self_nonneg g x (ψ.2.2.2.1 x)
  have n4 := fun x => metricExteriorInnerAt_self_nonneg g x (ψ.2.2.2.2 x)
  refine C.d_eq_zero_of_dirac_bdd ψ (B := B) (fun T hT => ?_) (fun T hT => ?_) (fun T hT => ?_) hD
  · refine (C.integral_strip_le_of_le ψ (contMDiff_metricExteriorInnerAt g _ _).continuous
      (fun x => ?_) T).trans (hB T hT)
    unfold totalNormSq
    linarith [n1 x, n2 x, n3 x, n4 x]
  · refine (C.integral_strip_le_of_le ψ (contMDiff_metricExteriorInnerAt g _ _).continuous
      (fun x => ?_) T).trans (hB T hT)
    unfold totalNormSq
    linarith [n0 x, n2 x, n3 x, n4 x]
  · refine (C.integral_strip_le_of_le ψ (contMDiff_metricExteriorInnerAt g _ _).continuous
      (fun x => ?_) T).trans (hB T hT)
    unfold totalNormSq
    linarith [n0 x, n1 x, n2 x, n3 x]

end CylindricalEnd

end ExtendedClosed

end IndexTheory

end
