/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingJacobianError
import RicciFlow.Bamler.Entropy.PointedScalarSquareBound
import RicciFlow.Bamler.Structure.AlmostStaticScalarCriterion

/-! # Actual two-coordinate scalar stopping produces unit staticity

Bamler III arXiv:2009.03243v2, Cl_rprime_A_b. Jacobian error, Ricci/scalar
energy and the final scalar mean are derived from actual strong coordinates,
original kernel, scalar floor and the scalar stopping integral.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff Matrix ENNReal
namespace RicciFlow.Bamler.Structure

private theorem abs_mul_abs_le_quadratic {R d lam : ℝ} (hlam : 0 < lam) :
    |R| * |d| ≤ lam * R ^ 2 + d ^ 2 / (4 * lam) := by
  have hh : |R| * |d| ≤ (4 * lam ^ 2 * R ^ 2 + d ^ 2) / (4 * lam) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * lam)).mpr
    nlinarith only [sq_nonneg (2 * lam * |R| - |d|), sq_abs R, sq_abs d]
  convert hh using 1; field_simp [hlam.ne']

private theorem integral_le_two_of_one_sub_sq_le_one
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

universe uH uM
set_option maxHeartbeats 800000 in
-- Check the full dependent source, scalar evolution and stopping integrals together.
/-- The genuine normalized scalar-stopping producer. Its positive tolerance
precedes EVERY source manifold and both coordinate fields. The actual strong
map produces Jacobian closeness; actual scalar evolution produces Ricci and
scalar-square budgets. The stopping integral and pointwise scalar floor are
the geometric inputs. No final scalar mean, energy or staticity is assumed. -/
theorem exists_unit_static_tolerance_of_two_coordinate_scalar_stopping
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {H : Type uH} [TopologicalSpace H]
        {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
        {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [CompactSpace M] {J : RealTimeInterval}
        (S : SolutionOn (I := I) (M := M) J) (_hS : IsSolutionOn S)
        {a b : ℝ} {K : KernelFunction M} (_hK : IsEvolvingHeatKernel S.base.metric a b K)
        (_hg : MetricFamilyLocallySmoothOn S.base.metric a b)
        (_hflow : Ioo a 0 ⊆ J.regular) (_hcarrier : Icc a 0 ⊆ J.carrier)
        (_hb : 0 ≤ b) (p : M) {δ : ℝ} (_hδ : δ ∈ Ioc (0 : ℝ) δ₀)
        (_ha : a ≤ splittingStart 0 δ 1) (y : Fin 2 → ℝ → M → ℝ)
        (_hy : IsStrongSplittingMap S.base.metric K 0 δ 1 p y),
      (∀ t ∈ Icc (splittingStart 0 ε 1) (splittingEnd 0 ε 1), ∀ x,
        -ε ≤ metricScalarAt (S.base.metric t) x) →
      (∫ t in (-ε)..(-ε / 2), ∫ x, |metricScalarAt (S.base.metric t) x| *
        Real.sqrt (spatialTwoScalarGram (S.base.metric t) (y 0 t) (y 1 t) x).det
          ∂conjugateKernelMeasure S.base.metric K 0 p t) ≤
        (ε ^ 2 / 4) * (∫ t in (-1 : ℝ)..(-1 / 2), ∫ x,
          Real.sqrt (spatialTwoScalarGram (S.base.metric t) (y 0 t) (y 1 t) x).det
            ∂conjugateKernelMeasure S.base.metric K 0 p t) →
      IsAlmostStatic S K 0 ε 1 p := by
  have hε0 : 0 < ε := hε.1
  let e := ε / 2
  let κ := ε ^ 4 / 80
  let C := (3 : ℝ) ^ e⁻¹
  let δ₀ := min (e ^ 2 / 32) (e * κ ^ 2 / (729 * C ^ 2))
  have he : e ∈ Ioc (0 : ℝ) (1 / 2) := by
    dsimp only [e]
    constructor <;> linarith only [hε.1, hε.2]
  have he0 : 0 < e := he.1
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hC : 0 < C := Real.rpow_pos_of_pos (by norm_num) _
  have hδ₀ : 0 < δ₀ := lt_min (by dsimp only [e]; positivity) (by positivity)
  refine ⟨δ₀, hδ₀, ?_⟩
  intro H _ I _ M _ _ _ _ _ J S hS a b K hK hg hflow hcarrier hb p δ hδ ha y hy hlower hstop
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  have hδpos : 0 < δ := hδ.1
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K 0 p t
  let U := fun t x => Real.sqrt (spatialTwoScalarGram (g t) (y 0 t) (y 1 t) x).det
  let m := fun t => ∫ x, metricScalarAt (g t) x ∂ν t
  let Q := Icc (-1 : ℝ) (-ε / 2)
  have hsmall : δ ≤ e ^ 2 / 32 := hδ.2.trans (min_le_left _ _)
  have hesq : e ^ 2 ≤ e := by
    nlinarith only [mul_nonneg he.1.le
      (sub_nonneg.mpr (he.2.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)))]
  have hδe : δ ≤ e := by linarith only [hsmall, hesq, he.1]
  have hδε : δ ≤ ε := by dsimp only [e] at hδe; linarith only [hδe, hε.1]
  have hδ1 : δ < 1 := hδε.trans_lt hε.2
  have hinv : 1 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ1]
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
    dsimp only [Q] at ht
    dsimp only [e] at hδe
    constructor <;> linarith only [ht.1, ht.2, hinv, hδe]
  have heinv : 1 ≤ e⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ he.1]
    linarith only [he.2]
  have hQe : Q ⊆ Icc (splittingStart 0 e 1) (splittingEnd 0 e 1) := by
    intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    dsimp only [Q] at ht
    dsimp only [e] at heinv ⊢
    constructor <;> linarith only [ht.1, ht.2, heinv]
  have hord := splitting_time_order (T := 0) hδ.1 hδ1 (by norm_num : (0 : ℝ) < 1)
  have hmetric := hg.contMDiffOn.mono (prod_mono
    (show Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ⊆ Icc a b from
      fun t ht => ⟨ha.trans ht.1, (ht.2.trans hord.2.le).trans hb⟩) Subset.rfl)
  have hpair (i j : Fin 2) : ContinuousOn (fun z : ℝ × M => (g z.1).inner z.2
      (gradientFun (g z.1) (y i z.1) z.2) (gradientFun (g z.1) (y j z.1) z.2))
      (Q ×ˢ univ) :=
    (gradient_pairing_contMDiffOn_family S.base.metric hmetric
      (y i) (y j) (hy.smooth i) (hy.smooth j)).continuousOn.mono (prod_mono hQδ Subset.rfl)
  have hUc : ContinuousOn (Function.uncurry U) (Q ×ˢ univ) := by
    apply (((hpair 0 0).mul (hpair 1 1)).sub ((hpair 0 1).pow 2)).sqrt.congr
    intro z _hz
    change Real.sqrt (spatialTwoScalarGram (g z.1) (y 0 z.1) (y 1 z.1) z.2).det =
      Real.sqrt ((g z.1).inner z.2
        (gradientFun (g z.1) (y 0 z.1) z.2) (gradientFun (g z.1) (y 0 z.1) z.2) *
        (g z.1).inner z.2
          (gradientFun (g z.1) (y 1 z.1) z.2) (gradientFun (g z.1) (y 1 z.1) z.2) -
        ((g z.1).inner z.2
          (gradientFun (g z.1) (y 0 z.1) z.2) (gradientFun (g z.1) (y 1 z.1) z.2)) ^ 2)
    congr 1
    simp only [spatialTwoScalarGram, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [(g z.1).symm z.2 (gradientFun (g z.1) (y 1 z.1) z.2)
      (gradientFun (g z.1) (y 0 z.1) z.2)]
    ring
  have hRc : ContinuousOn (fun z : ℝ × M => metricScalarAt (g z.1) z.2) (Q ×ˢ univ) := by
    simpa only [SolutionOn.scalar, SolutionFamily.scalar, SolutionOn.family] using
      hS.scalarCont.mono (prod_mono (fun t ht => hcarrier (hQtime t ht)) Subset.rfl)
  have hIntC {w : ℝ → M → ℝ}
      (hw : ContinuousOn (Function.uncurry w) (Q ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, w t x ∂ν t) Q :=
    hK.continuousOn_conjugate_moving_integral hg ha0 hb p hQtime w hw
  have hAvgC := hIntC hUc
  have hErrC := hIntC (w := fun t x => (1 - U t x) ^ 2)
    (show ContinuousOn (fun z : ℝ × M => (1 - U z.1 z.2) ^ 2) (Q ×ˢ univ) from
      (continuousOn_const.sub hUc).pow 2)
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
    have hh := hy.integral_two_coordinate_jacobian_error_sq_le_on_epsilon_band
      hS hK hg ha hb (fun r hr => hflow ⟨ha.trans_lt hr.1, hr.2⟩)
      (fun r hr => hcarrier ⟨ha.trans hr.1, hr.2.trans hord.2.le⟩)
      hδ.1 he hsmall (by norm_num : (0 : ℝ) < 1) (hQe ht)
    have hc := (le_div_iff₀ (by positivity : 0 < 729 * C ^ 2)).mp
      (hδ.2.trans (min_le_right _ _))
    have hKbound : 9 * Real.sqrt (9 * δ / e) * C ≤ κ := by
      apply (sq_le_sq₀ (by positivity) hκ.le).mp
      apply (mul_le_mul_iff_right₀ he.1).mp
      have hid : e * (9 * Real.sqrt (9 * δ / e) * C) ^ 2 = 729 * δ * C ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 9 * δ / e)]
        field_simp [he.1.ne']
        ring
      rw [hid]
      nlinarith only [hc]
    have hfun : (fun x => (1 - U t x) ^ 2) = (fun x => (U t x - 1) ^ 2) := by
      funext x
      ring
    rw [hfun]
    exact hh.trans hKbound
  have hε4 : ε ^ 4 ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) ^ 4 := by gcongr; exact hε.2.le
      _ = _ := by norm_num
  have hκ1 : κ ≤ 1 := by dsimp only [κ]; linarith only [hε4]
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
    apply integral_le_two_of_one_sub_sq_le_one (ν t) (U t)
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
  have hstop' : (∫ t in (-ε)..(-ε / 2), ∫ x, |metricScalarAt (g t) x| * U t x ∂ν t) ≤ ε ^ 2 / 4 :=
    hstop.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hdenom (by positivity : 0 ≤ ε ^ 2 / 4))
  have hRinitial (x : M) : -ε ≤ metricScalarAt (g (-ε)) x := by
    have hh := hlower (splittingEnd 0 ε 1)
      ⟨(splitting_time_order hε.1 hε.2 (by norm_num : (0 : ℝ) < 1)).1.le, le_rfl⟩ x
    simpa only [splittingEnd, one_pow, mul_one, zero_sub] using hh
  have hR2 := scalar_sq_integrable_and_le_on_short_unit_band (by simp) S hS hK hg
    hflow hcarrier hε.1 (by linarith only [ha1, hε.2]) hb p hRinitial
  let CR := 8 / ε + 2 * ε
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
      (fun x => abs_mul_abs_le_quadratic (R := metricScalarAt (g t) x) (d := 1 - U t x) hlam)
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
          ε ^ 2 * (8 + 2 * ε ^ 2) / 80 := by
        dsimp only [lam, CR, κ]
        field_simp [hε.1.ne', hCR.ne']
        ring
      have hfac := mul_le_mul_of_nonneg_left
        (show 8 + 2 * ε ^ 2 ≤ 10 by linarith only [hεsq]) (sq_nonneg ε)
      rw [hfirst, hsecond]
      linarith only [hfac]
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
