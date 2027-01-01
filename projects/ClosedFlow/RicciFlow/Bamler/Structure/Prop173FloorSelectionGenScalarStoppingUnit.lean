/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenScalarStoppingJacobian
import RicciFlow.Bamler.Entropy.PointedScalarSquareBound
import RicciFlow.Bamler.Structure.AlmostStaticScalarCriterion

/-! # `k`-coordinate scalar stopping produces unit staticity in every dimension

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rprime_A_b` (line 6774ff.).
The `k`-coordinate, dimension-`n` form of
`exists_unit_static_tolerance_of_two_coordinate_scalar_stopping_general`:

* `scalar_sq_integrable_and_le_on_short_unit_band_finrank`: the scalar square energy on
  `[-ε, -ε/2]` is at most `n (n/ε + ε) / 2` (dimension-`n` form of
  `scalar_sq_integrable_and_le_on_short_unit_band`, whose constant `8/ε + 2ε` is the case
  `n = 4`);
* `exists_unit_static_tolerance_of_gram_scalar_stopping`: for a strong `(k, δ, 1)`-splitting
  map at the unit pole, a scalar floor and the unit scalar stopping inequality with the Gram
  Jacobian `|ω_k|` give literal `(ε, 1)`-staticity.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Matrix ENNReal
namespace RicciFlow.Bamler.Structure

section ScalarSquare
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Scalar square energy in dimension `n`.** One initial scalar lower bound `R ≥ -ε` gives
`∫_{-ε}^{-ε/2} ∫ R² dν ≤ n (n/ε + ε) / 2`, `n = dim`. -/
theorem scalar_sq_integrable_and_le_on_short_unit_band_finrank
    (hn : 0 < Module.finrank ℝ E)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b ε : ℝ} {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a 0 ⊆ J.regular) (hcarrier : Icc a 0 ⊆ J.carrier)
    (hε : 0 < ε) (ha : a ≤ -ε) (hb : 0 ≤ b) (p : M)
    (hR : ∀ x, -ε ≤ metricScalarAt (S.base.metric (-ε)) x) :
    IntegrableOn (fun t => ∫ x, metricScalarAt (S.base.metric t) x ^ 2
      ∂conjugateKernelMeasure S.base.metric K 0 p t) (Icc (-ε) (-ε / 2)) ∧
    (∫ t in (-ε)..(-ε / 2), ∫ x, metricScalarAt (S.base.metric t) x ^ 2
      ∂conjugateKernelMeasure S.base.metric K 0 p t) ≤
      (Module.finrank ℝ E : ℝ) * (((Module.finrank ℝ E : ℝ) / ε + ε) / 2) := by
  let ν := fun t => conjugateKernelMeasure S.base.metric K 0 p t
  let G := fun t => ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) ∂ν t
  let F := fun t => ∫ x, metricScalarAt (S.base.metric t) x ^ 2 ∂ν t
  have huv : -ε < -ε / 2 := by linarith only [hε]
  have hv0 : -ε / 2 < 0 := by linarith only [hε]
  have ha0 : a < 0 := by linarith only [ha, hε]
  have htime (t : ℝ) (ht : t ∈ Icc (-ε) (-ε / 2)) : t ∈ Icc a 0 :=
    ⟨ha.trans ht.1, ht.2.trans hv0.le⟩
  have hscalar : ContinuousOn (fun q : ℝ × M => metricScalarAt (S.base.metric q.1) q.2)
      (Icc (-ε) (-ε / 2) ×ˢ univ) := by
    simpa only [SolutionOn.scalar, SolutionFamily.scalar, SolutionOn.family] using
      hS.scalarCont.mono (prod_mono (fun t ht => hcarrier (htime t ht)) Subset.rfl)
  have hFc : ContinuousOn F (Icc (-ε) (-ε / 2)) :=
    hK.continuousOn_conjugate_moving_integral hg ha0 hb p htime
      (fun t x => metricScalarAt (S.base.metric t) x ^ 2) (hscalar.pow 2)
  have hFi : IntervalIntegrable F volume (-ε) (-ε / 2) :=
    hFc.intervalIntegrable_of_Icc huv.le
  have henergy := conjugate_ricci_energy_integrable_and_le_of_initial_scalar_lower
    S hS hK hg hflow hcarrier ha huv.le hv0 hb hn p hR
  have hGi : IntervalIntegrable G volume (-ε) (-ε / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv.le).mpr henergy.1
  have hformula : ((Module.finrank ℝ E : ℝ) / (2 * (0 - (-ε / 2))) - -ε) / 2 =
      ((Module.finrank ℝ E : ℝ) / ε + ε) / 2 := by
    rw [show 2 * (0 - (-ε / 2)) = ε by ring, sub_neg_eq_add]
  have hGb : (∫ t in (-ε)..(-ε / 2), G t) ≤ ((Module.finrank ℝ E : ℝ) / ε + ε) / 2 := by
    simpa only [hformula] using henergy.2
  have hpoint (t : ℝ) (ht : t ∈ Icc (-ε) (-ε / 2)) :
      F t ≤ (Module.finrank ℝ E : ℝ) * G t := by
    let _ : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (htime t ht).1 (htime t ht).2 hb p
    have hRc := (metricScalar_smooth (S.base.metric t)).continuous
    have hAc : Continuous
        (fun x => normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)) := by
      simpa only [metricRicci_apply] using
        (Tensor.RSTensor.normSq0S_smooth (S.base.metric t)
          (metricRicci (S.base.metric t))).continuous
    have hiR := (hRc.pow 2).integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    have hiA := hAc.integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    change (∫ x, metricScalarAt (S.base.metric t) x ^ 2 ∂ν t) ≤ (Module.finrank ℝ E : ℝ) *
      ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) ∂ν t
    rw [← integral_const_mul]
    apply integral_mono hiR (hiA.const_mul _)
    intro x
    simpa only [Pi.pow_apply] using scalar_sq_le_dim_mul_normSq_ricci (S.base.metric t) x
  have hh := intervalIntegral.integral_mono_on huv.le hFi (hGi.const_mul _) hpoint
  rw [intervalIntegral.integral_const_mul] at hh
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le huv.le).mp hFi, ?_⟩
  exact hh.trans (mul_le_mul_of_nonneg_left hGb (Nat.cast_nonneg _))

end ScalarSquare

private theorem abs_mul_abs_le_quadratic_gram {R d lam : ℝ} (hlam : 0 < lam) :
    |R| * |d| ≤ lam * R ^ 2 + d ^ 2 / (4 * lam) := by
  have hh : |R| * |d| ≤ (4 * lam ^ 2 * R ^ 2 + d ^ 2) / (4 * lam) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * lam)).mpr
    nlinarith only [sq_nonneg (2 * lam * |R| - |d|), sq_abs R, sq_abs d]
  convert hh using 1; field_simp [hlam.ne']

private theorem integral_le_two_of_one_sub_sq_le_one_gram
    {M : Type*} [MeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    (u : M → ℝ) (hu : Integrable u μ)
    (he : Integrable (fun x => (1 - u x) ^ 2) μ)
    (hsmall : (∫ x, (1 - u x) ^ 2 ∂μ) ≤ 1) : (∫ x, u x ∂μ) ≤ 2 := by
  have h3 : Integrable (fun _ : M => (3 : ℝ)) μ := integrable_const _
  have hh := integral_mono hu ((h3.add he).div_const 2)
    (fun x => show u x ≤ (3 + (1 - u x) ^ 2) / 2 by
      nlinarith only [sq_nonneg (u x - 2)])
  rw [integral_div] at hh
  simp only [Pi.add_apply] at hh
  rw [integral_add h3 he] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  linarith only [hh, hsmall]

universe uE uH uM
set_option maxHeartbeats 800000 in
-- Check the full dependent source, scalar evolution and stopping integrals together.
/-- **Unit staticity from `k`-coordinate scalar stopping, dimension `n`.** The tolerance
precedes every source manifold and every coordinate map. The strong `(k, δ, 1)`-splitting map
gives the `L²` Jacobian closeness, the scalar floor gives the Ricci and scalar-square budgets;
the stopping integral then bounds the final scalar mean. -/
theorem exists_unit_static_tolerance_of_gram_scalar_stopping
    (n k : ℕ) (hn : 0 < n) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (_hdim : Module.finrank ℝ E = n) {H : Type uH} [TopologicalSpace H]
        {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [CompactSpace M] {J : RealTimeInterval}
        (S : SolutionOn (I := I) (M := M) J) (_hS : IsSolutionOn S)
        {a b : ℝ} {K : KernelFunction M} (_hK : IsEvolvingHeatKernel S.base.metric a b K)
        (_hg : MetricFamilyLocallySmoothOn S.base.metric a b)
        (_hflow : Ioo a 0 ⊆ J.regular) (_hcarrier : Icc a 0 ⊆ J.carrier)
        (_hb : 0 ≤ b) (p : M) {δ : ℝ} (_hδ : δ ∈ Ioc (0 : ℝ) δ₀)
        (_ha : a ≤ splittingStart 0 δ 1) (y : Fin k → ℝ → M → ℝ)
        (_hy : IsStrongSplittingMap S.base.metric K 0 δ 1 p y),
      (∀ t ∈ Icc (splittingStart 0 ε 1) (splittingEnd 0 ε 1), ∀ x,
        -ε ≤ metricScalarAt (S.base.metric t) x) →
      (∫ t in (-ε)..(-ε / 2), ∫ x, |metricScalarAt (S.base.metric t) x| *
        scalarStoppingGramJacobian S.base.metric y t x
          ∂conjugateKernelMeasure S.base.metric K 0 p t) ≤
        (ε ^ 2 / 4) * (∫ t in (-1 : ℝ)..(-1 / 2), ∫ x,
          scalarStoppingGramJacobian S.base.metric y t x
            ∂conjugateKernelMeasure S.base.metric K 0 p t) →
      IsAlmostStatic S K 0 ε 1 p := by
  have hε0 : 0 < ε := hε.1
  have hk2 : (0 : ℝ) < 2 * k + 2 := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let e := min (ε / 2) (1 / (2 * k + 2))
  let κ := ε ^ 4 / (4 * n * (n + 1))
  let D := 4 * detPerturbationConstant k ^ 2 * (k : ℝ) ^ 4 + 1
  let C := (3 : ℝ) ^ e⁻¹
  let δ₀ := min (e ^ 2 / 32) (e * κ ^ 2 / (9 * D ^ 2 * C ^ 2))
  have he0 : 0 < e := lt_min (half_pos hε0) (by positivity)
  have heε : e ≤ ε / 2 := min_le_left _ _
  have hek : e ≤ 1 / (2 * k + 2) := min_le_right _ _
  have he1 : e < 1 := by linarith only [heε, hε.2]
  have heinvk : (2 * k + 2 : ℝ) ≤ e⁻¹ := by
    have hh := inv_anti₀ he0 hek
    rwa [one_div, inv_inv] at hh
  have heinv : 1 ≤ e⁻¹ := (one_le_inv₀ he0).mpr he1.le
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hC : 0 < C := Real.rpow_pos_of_pos (by norm_num) _
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  refine ⟨δ₀, hδ₀, ?_⟩
  intro E _ _ _ hdim H _ I _ M _ _ _ _ _ J S hS a b K hK hg hflow hcarrier hb p δ hδ ha y hy
    hlower hstop
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  have hδpos : 0 < δ := hδ.1
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K 0 p t
  let U := scalarStoppingGramJacobian g y
  let m := fun t => ∫ x, metricScalarAt (g t) x ∂ν t
  let Q := Icc (-1 : ℝ) (-ε / 2)
  have hsmall : δ ≤ e ^ 2 / 32 := hδ.2.trans (min_le_left _ _)
  have hesq : e ^ 2 ≤ e := by nlinarith only [mul_nonneg he0.le (sub_nonneg.mpr he1.le)]
  have hδe : δ ≤ e := by linarith only [hsmall, hesq, he0]
  have hδε : δ ≤ ε := by linarith only [hδe, heε, hε0]
  have hδ1 : δ < 1 := hδε.trans_lt hε.2
  have hinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδpos).mpr hδ1.le
  have ha1 : a ≤ -1 := by
    have hh := ha
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have ha0 : a < 0 := by linarith only [ha1]
  have hQtime (t : ℝ) (ht : t ∈ Q) : t ∈ Icc a 0 :=
    ⟨ha1.trans ht.1, by linarith only [ht.2, hε.1]⟩
  have hQδ : Q ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, hinv, hδe, heε]
  have hQe : Q ⊆ Icc (splittingStart 0 e 1) (splittingEnd 0 e 1) := by
    intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, heinv, heε]
  have hord := splitting_time_order (T := 0) hδ.1 hδ1 (by norm_num : (0 : ℝ) < 1)
  have hQab : Q ⊆ Icc a b := fun t ht => ⟨(hQtime t ht).1, (hQtime t ht).2.trans hb⟩
  have hUc : ContinuousOn (Function.uncurry U) (Q ×ˢ univ) :=
    scalarStoppingGramJacobian_continuousOn g hg hQab y
      (fun i => (hy.smooth i).mono (prod_mono hQδ Subset.rfl))
  have hRc : ContinuousOn (fun z : ℝ × M => metricScalarAt (g z.1) z.2) (Q ×ˢ univ) := by
    simpa only [SolutionOn.scalar, SolutionFamily.scalar, SolutionOn.family] using
      hS.scalarCont.mono (prod_mono (fun t ht => hcarrier (hQtime t ht)) Subset.rfl)
  have hIntC {w : ℝ → M → ℝ}
      (hw : ContinuousOn (Function.uncurry w) (Q ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, w t x ∂ν t) Q :=
    hK.continuousOn_conjugate_moving_integral hg ha0 hb p hQtime w hw
  have hAvgC := hIntC hUc
  have hAbsUC := hIntC (w := fun t x => |metricScalarAt (g t) x| * U t x)
    (hRc.abs.mul hUc)
  have hMixC := hIntC (w := fun t x => |metricScalarAt (g t) x| * |1 - U t x|)
    (hRc.abs.mul (continuousOn_const.sub hUc).abs)
  have hMeanC := hIntC (w := fun t x => metricScalarAt (g t) x) hRc
  have hIQ : Icc (-ε) (-ε / 2) ⊆ Q := by
    apply Icc_subset_Icc
    · linarith only [hε.2]
    · exact le_rfl
  have hBQ : Icc (-1 : ℝ) (-1 / 2) ⊆ Q := by
    apply Icc_subset_Icc le_rfl
    linarith only [hε.2]
  have hI : -ε < -ε / 2 := by linarith only [hε.1]
  have hB : (-1 : ℝ) < -1 / 2 := by norm_num
  have hUniformError (t : ℝ) (ht : t ∈ Q) :
      (∫ x, (1 - U t x) ^ 2 ∂ν t) ≤ κ := by
    have hh := hy.integral_scalarStoppingGramJacobian_error_sq_le
      hS hK hg ha hb (fun r hr => hflow ⟨ha.trans_lt hr.1, hr.2⟩)
      (fun r hr => hcarrier ⟨ha.trans hr.1, hr.2.trans hord.2.le⟩)
      hδ.1 ⟨he0, he1⟩ hsmall heinvk (by norm_num : (0 : ℝ) < 1) (hQe ht)
    have hc := (le_div_iff₀ (by positivity : 0 < 9 * D ^ 2 * C ^ 2)).mp
      (hδ.2.trans (min_le_right _ _))
    have hsq : 9 * δ / e ≤ (κ / (D * C)) ^ 2 := by
      rw [div_le_iff₀ he0]
      have hid : (κ / (D * C)) ^ 2 * e * (9 * D ^ 2 * C ^ 2) = 9 * (e * κ ^ 2) := by
        field_simp
      have hpos : 0 < 9 * D ^ 2 * C ^ 2 := by positivity
      nlinarith only [hc, hid, hpos]
    have hroot : Real.sqrt (9 * δ / e) ≤ κ / (D * C) := by
      calc Real.sqrt (9 * δ / e) ≤ Real.sqrt ((κ / (D * C)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = κ / (D * C) := Real.sqrt_sq (by positivity)
    have hD0 : 4 * detPerturbationConstant k ^ 2 * (k : ℝ) ^ 4 ≤ D := by
      dsimp only [D]; linarith only
    have hKbound : 4 * detPerturbationConstant k ^ 2 * (k : ℝ) ^ 4 *
        (Real.sqrt (9 * δ / e) * C) ≤ κ := by
      calc _ ≤ D * (Real.sqrt (9 * δ / e) * C) :=
            mul_le_mul_of_nonneg_right hD0 (by positivity)
        _ ≤ D * (κ / (D * C) * C) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hroot hC.le) hD.le
        _ = κ := by field_simp
    have hfun : (fun x => (1 - U t x) ^ 2) = (fun x => (U t x - 1) ^ 2) := by
      funext x
      ring
    rw [hfun]
    exact hh.trans hKbound
  have hε4 : ε ^ 4 ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) ^ 4 := by gcongr; exact hε.2.le
      _ = _ := by norm_num
  have hκ1 : κ ≤ 1 := by
    dsimp only [κ]
    rw [div_le_one (by positivity)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [hε4, hn1]
  have hspatial {t : ℝ} (ht : t ∈ Q) {w : M → ℝ} (hw : Continuous w) : Integrable w (ν t) := by
    let _ : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (hQtime t ht).1 (hQtime t ht).2 hb p
    exact hw.integrable_of_hasCompactSupport (μ := ν t) (HasCompactSupport.of_compactSpace _)
  have hUslice (t : ℝ) (ht : t ∈ Q) : Continuous (U t) :=
    continuousOn_univ.mp (hUc.uncurry_left t ht)
  have hRslice (t : ℝ) : Continuous (fun x => metricScalarAt (g t) x) :=
    (metricScalar_smooth (g t)).continuous
  have hAvg (t : ℝ) (ht : t ∈ Q) : (∫ x, U t x ∂ν t) ≤ 2 := by
    let _ : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (hQtime t ht).1 (hQtime t ht).2 hb p
    apply integral_le_two_of_one_sub_sq_le_one_gram (ν t) (U t)
      (hspatial ht (hUslice t ht))
      (hspatial ht (((continuous_const (y := (1 : ℝ))).sub (hUslice t ht)).pow 2))
    exact (hUniformError t ht).trans hκ1
  have hdenom : (∫ t in (-1 : ℝ)..(-1 / 2), ∫ x, U t x ∂ν t) ≤ 1 := by
    have hh : (∫ t in (-1 : ℝ)..(-1 / 2), ∫ x, U t x ∂ν t) ≤
        ∫ _t in (-1 : ℝ)..(-1 / 2), (2 : ℝ) :=
      intervalIntegral.integral_mono_on (μ := volume) hB.le
        ((hAvgC.mono hBQ).intervalIntegrable_of_Icc hB.le) intervalIntegrable_const
        (fun t ht => hAvg t (hBQ ht))
    have hvalue : (∫ _t in (-1 : ℝ)..(-1 / 2), (2 : ℝ)) = 1 := by norm_num
    rw [hvalue] at hh
    exact hh
  have hstop' : (∫ t in (-ε)..(-ε / 2), ∫ x, |metricScalarAt (g t) x| * U t x ∂ν t) ≤
      ε ^ 2 / 4 :=
    hstop.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hdenom (by positivity : 0 ≤ ε ^ 2 / 4))
  have hRinitial (x : M) : -ε ≤ metricScalarAt (g (-ε)) x := by
    have hh := hlower (splittingEnd 0 ε 1)
      ⟨(splitting_time_order hε.1 hε.2 (by norm_num : (0 : ℝ) < 1)).1.le, le_rfl⟩ x
    simpa only [splittingEnd, one_pow, mul_one, zero_sub] using hh
  have hR2 := scalar_sq_integrable_and_le_on_short_unit_band_finrank
    (by rw [hdim]; exact hn) S hS hK hg
    hflow hcarrier hε.1 (by linarith only [ha1, hε.2]) hb p hRinitial
  rw [hdim] at hR2
  let CR := (n : ℝ) * (((n : ℝ) / ε + ε) / 2)
  let lam := ε ^ 2 / (8 * CR)
  have hCR : 0 < CR := by dsimp only [CR]; positivity
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hMix (t : ℝ) (ht : t ∈ Q) :
      (∫ x, |metricScalarAt (g t) x| * |1 - U t x| ∂ν t) ≤
        lam * (∫ x, metricScalarAt (g t) x ^ 2 ∂ν t) + κ / (4 * lam) := by
    have hiR := hspatial ht ((hRslice t).pow 2)
    have hiE := hspatial ht (((continuous_const (y := (1 : ℝ))).sub (hUslice t ht)).pow 2)
    have hiM := hspatial ht ((hRslice t).abs.mul
      (((continuous_const (y := (1 : ℝ))).sub (hUslice t ht)).abs))
    have hh := integral_mono hiM ((hiR.const_mul lam).add (hiE.div_const (4 * lam)))
      (fun x => abs_mul_abs_le_quadratic_gram (R := metricScalarAt (g t) x)
        (d := 1 - U t x) hlam)
    have hadd := integral_add (hiR.const_mul lam) (hiE.div_const (4 * lam))
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at hh hadd
    rw [hadd, integral_const_mul, integral_div] at hh
    have he := div_le_div_of_nonneg_right (hUniformError t ht) (by positivity : 0 ≤ 4 * lam)
    linarith only [hh, he]
  have hMixIntegral : (∫ t in (-ε)..(-ε / 2), ∫ x,
      |metricScalarAt (g t) x| * |1 - U t x| ∂ν t) ≤ ε ^ 2 / 4 := by
    have hiR : IntervalIntegrable (fun t => ∫ x, metricScalarAt (g t) x ^ 2 ∂ν t)
        volume (-ε) (-ε / 2) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hI.le).mpr hR2.1
    have hh := intervalIntegral.integral_mono_on (μ := volume) hI.le
      ((hMixC.mono hIQ).intervalIntegrable_of_Icc hI.le)
      ((hiR.const_mul lam).add intervalIntegrable_const) (fun t ht => hMix t (hIQ ht))
    rw [intervalIntegral.integral_add (hiR.const_mul lam) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hh
    have henergy := mul_le_mul_of_nonneg_left hR2.2 hlam.le
    have hbudget : lam * CR + ((-ε / 2) - -ε) * (κ / (4 * lam)) ≤ ε ^ 2 / 4 := by
      have hεsq : ε ^ 2 ≤ 1 := by nlinarith only [mul_nonneg hε.1.le (sub_nonneg.mpr hε.2.le)]
      have hfirst : lam * CR = ε ^ 2 / 8 := by
        dsimp only [lam]
        field_simp [hCR.ne']
      have hsecond : ((-ε / 2) - -ε) * (κ / (4 * lam)) =
          ε ^ 2 * (n + ε ^ 2) / (8 * (n + 1)) := by
        dsimp only [lam, CR, κ]
        field_simp
        ring
      have hfac : ε ^ 2 * (n + ε ^ 2) ≤ ε ^ 2 / 8 * (8 * (n + 1)) := by
        have hh := mul_le_mul_of_nonneg_left
          (show (n : ℝ) + ε ^ 2 ≤ n + 1 by linarith only [hεsq]) (sq_nonneg ε)
        linarith only [hh]
      have hthird : ε ^ 2 * (n + ε ^ 2) / (8 * (n + 1)) ≤ ε ^ 2 / 8 :=
        (div_le_iff₀ (by positivity)).mpr hfac
      rw [hfirst, hsecond]
      linarith only [hthird]
    simp only [smul_eq_mul] at hh
    change lam * _ ≤ lam * CR at henergy
    linarith only [hh, henergy, hbudget]
  have hMeanIntegral : (∫ t in (-ε)..(-ε / 2), m t) ≤ ε ^ 2 / 2 := by
    have hpoint (t : ℝ) (ht : t ∈ Icc (-ε) (-ε / 2)) :
        m t ≤ (∫ x, |metricScalarAt (g t) x| * U t x ∂ν t) +
          ∫ x, |metricScalarAt (g t) x| * |1 - U t x| ∂ν t := by
      have hiR := hspatial (hIQ ht) (hRslice t)
      have hiU := hspatial (hIQ ht) ((hRslice t).abs.mul (hUslice t (hIQ ht)))
      have hiM := hspatial (hIQ ht) ((hRslice t).abs.mul
        (((continuous_const (y := (1 : ℝ))).sub (hUslice t (hIQ ht))).abs))
      have hadd := integral_add hiU hiM
      simp only [Pi.sub_apply, Pi.mul_apply] at hadd
      rw [← hadd]
      apply integral_mono hiR (hiU.add hiM)
      intro x
      change metricScalarAt (g t) x ≤ |metricScalarAt (g t) x| * U t x +
        |metricScalarAt (g t) x| * |1 - U t x|
      have hh := mul_le_mul_of_nonneg_left (le_abs_self (1 - U t x))
        (abs_nonneg (metricScalarAt (g t) x))
      nlinarith only [hh, le_abs_self (metricScalarAt (g t) x)]
    have hh := intervalIntegral.integral_mono_on (μ := volume) hI.le
      ((hMeanC.mono hIQ).intervalIntegrable_of_Icc hI.le)
      (((hAbsUC.mono hIQ).intervalIntegrable_of_Icc hI.le).add
        ((hMixC.mono hIQ).intervalIntegrable_of_Icc hI.le)) hpoint
    rw [intervalIntegral.integral_add
      ((hAbsUC.mono hIQ).intervalIntegrable_of_Icc hI.le)
      ((hMixC.mono hIQ).intervalIntegrable_of_Icc hI.le)] at hh
    linarith only [hh, hstop', hMixIntegral]
  have hMeanEnd : m (-ε) ≤ ε := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) hI.le intervalIntegrable_const
      ((hMeanC.mono hIQ).intervalIntegrable_of_Icc hI.le) (fun t ht =>
        integral_conjugate_scalar_mono S hS hflow hg hK
          (by linarith only [ha1, hε.2]) ht.1 (hQtime t (hIQ ht)).2 hb
          (fun r hr => hcarrier ⟨by linarith only [ha1, hε.2, hr.1],
            hr.2.trans (hQtime t (hIQ ht)).2⟩) p)
    rw [intervalIntegral.integral_const] at hh
    simp only [smul_eq_mul] at hh
    have hscaled : (ε / 2) * m (-ε) ≤ (ε / 2) * ε := by
      nlinarith only [hh, hMeanIntegral]
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < ε / 2)).mp hscaled
  have hstart : splittingStart 0 δ 1 ≤ splittingStart 0 ε 1 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ.1 hδε) (sq_nonneg (1 : ℝ))) 0
  apply isAlmostStatic_unit_of_scalar_bounds S hS hK hg hflow (ha.trans hstart) hb
    (fun t ht => hcarrier ⟨(ha.trans hstart).trans ht.1, ht.2⟩) hε p hlower
  simpa only [splittingEnd, one_pow, mul_one, zero_sub] using hMeanEnd

end RicciFlow.Bamler.Structure
