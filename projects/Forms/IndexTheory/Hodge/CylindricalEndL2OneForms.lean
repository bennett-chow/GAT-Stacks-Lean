import IndexTheory.Hodge.CylindricalEndL2FiniteDim
import IndexTheory.Hodge.CylindricalEndGrowth

/-!
# `L²` harmonic one-forms on a manifold with a cylindrical end

* `CylindricalEnd.integral_cutoff_exact_le`: the weighted cut-off estimate
  `∫ ψ_T² |df|² ≤ M (l ∫_{strip} f² + l⁻¹ ∫_{strip} |df|²)` for smooth `f` with `δ df = 0`.
* `CylindricalEnd.d_eq_zero_of_l2_exact`: an `L²` exact one-form `df` with `δ df = 0` vanishes
  (linear growth of `f` along the end, summability of the strip integrals, weighted cut-off).
* `CylindricalEnd.finiteDim_l2HarmonicOneForms`: on `int K` the `L²` harmonic one-forms inject
  into `H¹_dR(int K)`, hence are finite-dimensional.
* `CylindricalEnd.boundarySig_eq_l2Index`: `boundarySignature = L²` index of `D⁺`, with only the
  regularity hypothesis `WeakHarmonicTwoFormsSmooth` left.
-/

noncomputable section

open Set Function Filter Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

section ExactVanishing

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

/-- **The weighted cut-off estimate for exact one-forms.** For any smooth `f` with `δ df = 0`
and any `l > 0`: `∫ ψ_T² |df|² ≤ M (l ∫_{strip} f² + l⁻¹ ∫_{strip} |df|²)`. -/
theorem integral_cutoff_exact_le (C : CylindricalEnd U Y g o h oY) {T : ℝ} (hT : 0 < T)
    {M : ℝ} (hM : ∀ s, |_root_.deriv endRamp s| ≤ M) {f : Ω 0}
    (hδ : metricCodifferentialOneForm g o (DifferentialForm.exteriorDerivative f) = 0)
    {l : ℝ} (hl : 0 < l) :
    ∫ x, C.endCutoff T x ^ 2 * metricExteriorInnerAt g x
        (DifferentialForm.exteriorDerivative f x) (DifferentialForm.exteriorDerivative f x) ∂μU ≤
      M * (l * ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)), f x ![] ^ 2 ∂μU +
        l⁻¹ * ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
          metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative f x)
            (DifferentialForm.exteriorDerivative f x) ∂μU) := by
  obtain ⟨hFval, hdF, hFc⟩ := C.cutoffSq_facts T
  set Fz := DifferentialForm.ofFunction (C.endCutoff T) (C.contMDiff_endCutoff T) with hFzdef
  set F := DifferentialForm.wedge (k := 0) (l := 0) Fz Fz with hFdef
  set ψ := DifferentialForm.exteriorDerivative f with hψdef
  set dz := DifferentialForm.exteriorDerivative Fz with hdzdef
  set S := C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)) with hSdef
  have : IsFiniteMeasureOnCompacts μU := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hSc : IsCompact S := (isCompact_univ.prod isCompact_Icc).image C.contMDiff.continuous
  have hSm : MeasurableSet S := hSc.isClosed.measurableSet
  have hdz0 : ∀ x, x ∉ S → dz x = 0 := fun x hx => C.d_endCutoff_eq_zero T hx
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hdzle := fun x => C.norm_d_endCutoff_le hT hM x
  have hfun : (fun x => f x ![]) = DifferentialForm.toFunction f := by
    funext x
    exact congrArg (f x).toFun (funext fun i => Fin.elim0 i)
  have hfc : Continuous fun x => f x ![] := by
    rw [hfun]
    exact (DifferentialForm.contMDiff_toFunction f).continuous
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
  -- the weighted pointwise bound
  have hbd : ∀ x, -metricExteriorInnerAt g x
      (DifferentialForm.wedge (k := 1) (l := 0) (DifferentialForm.exteriorDerivative F) f x)
      (ψ x) ≤ M * l * S.indicator (fun y => f y ![] ^ 2) x +
        M * l⁻¹ * S.indicator (fun y => metricExteriorInnerAt g y (ψ y) (ψ y)) x := by
    intro x
    have hP := metricExteriorInnerAt_self_nonneg g x (ψ x)
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS, wedge_one_zero_form_apply, hdF,
        smul_smul, metricExteriorInnerAt_smul_left]
      set a := metricExteriorInnerAt g x (dz x) (ψ x)
      set P := metricExteriorInnerAt g x (ψ x) (ψ x)
      set χ := C.endCutoff T x
      have ha : a ^ 2 ≤ M ^ 2 * P := by
        refine (metricExteriorInnerAt_sq_le g x (dz x) (ψ x)).trans ?_
        exact mul_le_mul_of_nonneg_right (hdzle x) hP
      have hχ := C.endCutoff_mem_Icc T x
      have hχ2 : χ ^ 2 ≤ 1 := by nlinarith [hχ.1, hχ.2]
      have hll : l * l⁻¹ = 1 := mul_inv_cancel₀ hl.ne'
      have hR : 0 ≤ M * l * f x ![] ^ 2 + M * l⁻¹ * P := by
        have : 0 ≤ l⁻¹ := inv_nonneg.mpr hl.le
        positivity
      have hsq : (f x ![] * (2 * χ) * a) ^ 2 ≤ (M * l * f x ![] ^ 2 + M * l⁻¹ * P) ^ 2 := by
        have h1 : (f x ![] * (2 * χ) * a) ^ 2 ≤ 4 * f x ![] ^ 2 * (M ^ 2 * P) := by
          have e : (f x ![] * (2 * χ) * a) ^ 2 = 4 * f x ![] ^ 2 * (χ ^ 2 * a ^ 2) := by ring
          rw [e]
          have h2 : χ ^ 2 * a ^ 2 ≤ 1 * (M ^ 2 * P) :=
            mul_le_mul hχ2 ha (sq_nonneg _) zero_le_one
          rw [one_mul] at h2
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
        refine h1.trans ?_
        have key : (M * l * f x ![] ^ 2 + M * l⁻¹ * P) ^ 2 =
            (M * (l * f x ![] ^ 2 - l⁻¹ * P)) ^ 2 + 4 * (l * l⁻¹) * (M ^ 2 * f x ![] ^ 2 * P) := by
          ring
        rw [key, hll]
        nlinarith [sq_nonneg (M * (l * f x ![] ^ 2 - l⁻¹ * P))]
      have := abs_le_of_sq_le_sq hsq hR
      exact (neg_le_abs _).trans this
    · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxS, hβ0 x hxS,
        metricExteriorInnerAt_zero_left, neg_zero, mul_zero, mul_zero, add_zero]
  have hint4a : Integrable (S.indicator fun y => f y ![] ^ 2) μU :=
    ((hfc.pow 2).continuousOn.integrableOn_compact hSc).integrable_indicator hSm
  have hint4b : Integrable (S.indicator fun y => metricExteriorInnerAt g y (ψ y) (ψ y)) μU :=
    ((hcont ψ ψ).continuousOn.integrableOn_compact hSc).integrable_indicator hSm
  have hmono := MeasureTheory.integral_mono hint2.neg ((hint4a.const_mul (M * l)).add
    (hint4b.const_mul (M * l⁻¹))) hbd
  simp only [Pi.neg_apply, Pi.add_apply] at hmono
  rw [integral_neg, ← hI, integral_add (hint4a.const_mul (M * l)) (hint4b.const_mul (M * l⁻¹)),
    integral_const_mul, integral_const_mul, integral_indicator hSm,
    integral_indicator hSm] at hmono
  calc _ ≤ _ := hmono
    _ = _ := by ring

/-- **`L²` exact coclosed one-forms vanish on a manifold with a cylindrical end**: if `df` is
square integrable and `δ df = 0`, then `df = 0`. -/
theorem d_eq_zero_of_l2_exact (C : CylindricalEnd U Y g o h oY) {f : Ω 0}
    (hdf : Integrable (fun x => metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative f x)
      (DifferentialForm.exteriorDerivative f x)) μU)
    (hδ : metricCodifferentialOneForm g o (DifferentialForm.exteriorDerivative f) = 0) :
    DifferentialForm.exteriorDerivative f = 0 := by
  obtain ⟨M, hM⟩ := exists_abs_deriv_endRamp_le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨a, b, ha, hb, hgrow⟩ := C.exists_integral_strip_sq_le f hdf
  set ψ := DifferentialForm.exteriorDerivative f with hψ
  set P : U → ℝ := fun x => metricExteriorInnerAt g x (ψ x) (ψ x) with hPdef
  have hPc : Continuous P := (contMDiff_metricExteriorInnerAt g ψ ψ).continuous
  have hP0 : ∀ x, 0 ≤ P x := fun x => metricExteriorInnerAt_self_nonneg g x _
  have : IsFiniteMeasureOnCompacts μU := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hint : ∀ T : ℝ, Integrable (fun x => C.endCutoff T x ^ 2 * P x) μU := by
    intro T
    obtain ⟨hFval, -, hFc⟩ := C.cutoffSq_facts T
    refine (((C.contMDiff_endCutoff T).continuous.pow 2).mul hPc).integrable_of_hasCompactSupport ?_
    refine hFc.of_isClosed_subset isClosed_closure (closure_mono fun y hy h0 => hy ?_)
    show C.endCutoff T y ^ 2 * _ = 0
    rw [← hFval y, h0]
    simp
  have hsum := C.summable_integral_strip hdf hP0
  have hJ : ∀ T₀ : ℝ, 0 < T₀ → ∫ x, C.endCutoff T₀ x ^ 2 * P x ∂μU = 0 := by
    intro T₀ hT₀
    set J := ∫ x, C.endCutoff T₀ x ^ 2 * P x ∂μU with hJdef
    have hJ0 : 0 ≤ J := integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hP0 y)
    have hJle : ∀ η : ℝ, 0 < η → J ≤ M * η * (a + 2 * b + 1) := by
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_ge T₀
      obtain ⟨n, hn, hnb⟩ := exists_mul_le_of_summable hsum (pow_pos hη 2) N
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hT : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
      have hTT : T₀ ≤ 2 * (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have h1 : J ≤ ∫ x, C.endCutoff (2 * (n : ℝ) + 1) x ^ 2 * P x ∂μU := by
        refine MeasureTheory.integral_mono (hint T₀) (hint _) fun y => ?_
        have hc := C.endCutoff_mem_Icc T₀ y
        have hm := C.endCutoff_mono hTT y
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.1 hm 2) (hP0 y)
      set l := η / ((n : ℝ) + 1) with hldef
      have hl : 0 < l := by positivity
      have h2 := C.integral_cutoff_exact_le hT hM hδ hl
      set A := ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ
        Set.Icc (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 1 + 1)), f x ![] ^ 2 ∂μU with hA
      set B := ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ
        Set.Icc (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 1 + 1)), P x ∂μU with hB
      have hAle : A ≤ a + b * (2 * (n : ℝ) + 1 + 1) := hgrow _ hT
      have hlA : l * A ≤ η * (a + 2 * b) := by
        calc l * A ≤ l * (a + b * (2 * (n : ℝ) + 1 + 1)) := mul_le_mul_of_nonneg_left hAle hl.le
          _ = η * a / ((n : ℝ) + 1) + 2 * η * b := by
            rw [hldef]
            field_simp
            ring
          _ ≤ η * a + 2 * η * b := by
            have : η * a / ((n : ℝ) + 1) ≤ η * a := div_le_self (by positivity) hn1
            linarith
          _ = η * (a + 2 * b) := by ring
      have hlB : l⁻¹ * B ≤ η := by
        rw [hldef, inv_div, div_mul_eq_mul_div, div_le_iff₀ hη]
        nlinarith [hnb]
      have hM' : M * (l * A + l⁻¹ * B) ≤ M * (η * (a + 2 * b) + η) :=
        mul_le_mul_of_nonneg_left (by linarith) hM0
      calc J ≤ _ := h1
        _ ≤ M * (l * A + l⁻¹ * B) := h2
        _ ≤ M * (η * (a + 2 * b) + η) := hM'
        _ = M * η * (a + 2 * b + 1) := by ring
    by_contra hne
    have hJpos : 0 < J := lt_of_le_of_ne hJ0 (Ne.symm hne)
    have hc0 : 0 ≤ M * (a + 2 * b + 1) := by positivity
    have h := hJle (J / (M * (a + 2 * b + 1) + 1)) (by positivity)
    have hlt : M * (J / (M * (a + 2 * b + 1) + 1)) * (a + 2 * b + 1) < J := by
      have e : M * (J / (M * (a + 2 * b + 1) + 1)) * (a + 2 * b + 1) =
          J * (M * (a + 2 * b + 1) / (M * (a + 2 * b + 1) + 1)) := by ring
      rw [e]
      have : M * (a + 2 * b + 1) / (M * (a + 2 * b + 1) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
    linarith
  apply ContMDiffSection.ext
  intro x
  obtain ⟨T₀, hx₀, hT₀⟩ := ((C.eventually_not_mem_image_Ici x).and
    (Filter.eventually_gt_atTop 0)).exists
  let _ := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    (M := U) g
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg
    (fun y => mul_nonneg (sq_nonneg (C.endCutoff T₀ y)) (hP0 y)) (hint T₀)).mp (hJ T₀ hT₀)
  have he := (((C.contMDiff_endCutoff T₀).continuous.pow 2).mul hPc).ae_eq_iff_eq μU
    continuous_const |>.mp hae
  have hx : C.endCutoff T₀ x ^ 2 * P x = 0 := congrFun he x
  rw [C.endCutoff_eq_one T₀ hx₀, one_pow, one_mul] at hx
  exact (metricExteriorInnerAt_self_eq_zero g x _).mp hx

end CylindricalEnd

end ExactVanishing

section OneFormsFiniteDim

open DeRham IndexTheory.Topology DifferentialGeometry.DifferentialForm

attribute [local instance] interiorOpensChartedSpace DeRham.interiorOpens_isManifoldSig
  DeRham.interiorOpens_sigmaCompactSig

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
  [IsManifold (𝓡∂ 4) ∞ K] [T2Space K] [CompactSpace K]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K))}
  {o : ManifoldOrientation (𝓡∂ 4) K 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

/-- **`L²` harmonic one-forms on `int K` form a finite-dimensional space**: they are closed, and
an `L²` harmonic one-form which is exact vanishes (`d_eq_zero_of_l2_exact`), so they inject into
`H¹_dR(int K)`. -/
theorem CylindricalEnd.finiteDim_l2HarmonicOneForms
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY) :
    FiniteDimensional ℝ (l2HarmonicOneForms g (interiorOrientation o)) := by
  have : FiniteDimensional ℝ ((deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := interiorOpens (n := 3) (M := K))).homology 1) :=
    finiteDimensional_deRhamCohomology_one o
  have hle : l2HarmonicOneForms g (interiorOrientation o) ≤ cocomplexCycles (deRhamCochainComplex
      (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := interiorOpens (n := 3) (M := K))) 1 := by
    intro β hβ
    show ((deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := interiorOpens (n := 3) (M := K))).d 1 (1 + 1)).hom β = 0
    rw [deRhamCochainComplex_d]
    exact (Submodule.mem_inf.mp (Submodule.mem_inf.mp hβ).1).2
  refine FiniteDimensional.of_injective ((cocomplexCycleClass (deRhamCochainComplex
      (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := interiorOpens (n := 3) (M := K))) 1).comp
      (Submodule.inclusion hle)) (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_))
  intro β hβ0
  obtain ⟨f, hf⟩ := (cocomplexCycleClass_eq_zero_iff_succ (deRhamCochainComplex
      (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := interiorOpens (n := 3) (M := K))) 0
      (Submodule.inclusion hle β)).mp hβ0
  rw [deRhamCochainComplex_d] at hf
  have hdf : DifferentialForm.exteriorDerivative f = (β : DifferentialForm
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)) 1) := hf
  have hβm := β.2
  have hL2 := (Submodule.mem_inf.mp (Submodule.mem_inf.mp hβm).1).1
  have hδ := (Submodule.mem_inf.mp hβm).2
  have h0 := C.d_eq_zero_of_l2_exact (f := f) (by rw [hdf]; exact hL2) (by rw [hdf]; exact hδ)
  exact Subtype.ext (hdf.symm.trans h0)

/-- **T1, Hodge half, without finiteness hypotheses**: on `int K` with a cylindrical end, the
boundary signature is the `L²` index of the signature operator, given only the regularity
hypothesis (Weyl's lemma for weakly harmonic two-forms). -/
theorem CylindricalEnd.boundarySig_eq_l2Index
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY)
    (hreg : WeakHarmonicTwoFormsSmooth g (interiorOrientation o)) :
    boundarySignature o =
      (Module.finrank ℝ (l2DiracKernelPlus g (interiorOrientation o)) : ℤ) -
        Module.finrank ℝ (l2DiracKernelMinus g (interiorOrientation o)) := by
  have := finiteDimensional_l2ClosedFunctions o g
  have := C.finiteDim_l2HarmonicOneForms
  exact C.boundarySig_eq_l2DiracIndex hreg

end OneFormsFiniteDim

end IndexTheory
