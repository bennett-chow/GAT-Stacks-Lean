/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryNegativePartEnergy
import RicciFlow.Analysis.Sobolev.ScalarH1Hardy
import DifferentialGeometry.Topology.Manifold.SublevelCutoff
import DifferentialGeometry.Geometry.Operator.MetricComparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Hardy cutoffs and comparison for moving weak scalar evolution

The actual logarithmic Hardy multiplier controls cutoff errors for arbitrary
native finite-energy data. No scalar supremum bound is required.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
private lemma integrable_slab_mul {lo hi : ℝ} {f w : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Icc lo hi)))
    (hw : ContinuousOn w (Icc lo hi)) :
    Integrable (fun r => w r * f r) (volume.restrict (Icc lo hi)) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  apply hf.bdd_mul (c := R) (hw.aestronglyMeasurable measurableSet_Icc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hR t ht

private lemma slab_interval {Y : Type*} [NormedAddCommGroup Y]
    {lo hi : ℝ} {f : ℝ → Y} (hf : Integrable f (volume.restrict (Icc lo hi)))
    (a b : Icc lo hi) : IntervalIntegrable f volume a.val b.val :=
  (intervalIntegrable_iff').mpr (IntegrableOn.mono_set hf (uIcc_subset_Icc a.property b.property))

private lemma ac_of_deriv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f f' : ℝ → Y} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hc : ContinuousOn f' (Icc a b)) : AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hl : LipschitzOnWith (Real.toNNReal (max 0 R)) f (Icc a b) := by
    apply (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd
    intro t ht
    apply NNReal.coe_le_coe.mp
    simpa only [coe_nnnorm, Real.coe_toNNReal' (max 0 R), max_eq_left (le_max_left 0 R)] using
      (hR t ht).trans (le_max_right 0 R)
  rw [← uIcc_of_le hab] at hl
  exact hl.absolutelyContinuousOnInterval

private lemma ac_integral_identity {lo hi : ℝ} (hlt : lo < hi) {f d : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f lo hi)
    (hd : ∀ᵐ r ∂volume.restrict (Icc lo hi), HasDerivAt f (d r) r)
    (a b : Icc lo hi) : ∫ r in a.val..b.val, d r = f b.val - f a.val := by
  have hab : uIcc a.val b.val ⊆ uIcc lo hi := by
    rw [uIcc_of_le hlt.le]
    exact uIcc_subset_Icc a.property b.property
  calc
    _ = ∫ r in a.val..b.val, deriv f r := by
      apply intervalIntegral.integral_congr_ae_restrict
      have hs : uIoc a.val b.val ⊆ Icc lo hi :=
        uIoc_subset_uIcc.trans (uIcc_subset_Icc a.property b.property)
      filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hd] with r hr
      exact hr.deriv.symm
    _ = _ := (hf.mono hab).integral_deriv_eq_sub

private lemma weighted_estimate {lo hi : ℝ} (hlt : lo < hi) {Z d e q : ℝ → ℝ}
    (rate : ℝ) (hZ : AbsolutelyContinuousOnInterval Z lo hi)
    (hdint : Integrable d (volume.restrict (Icc lo hi)))
    (he : Integrable e (volume.restrict (Icc lo hi)))
    (hq : Integrable q (volume.restrict (Icc lo hi)))
    (hd : ∀ᵐ t ∂volume.restrict (Icc lo hi), HasDerivAt Z (d t) t)
    (hbound : ∀ᵐ t ∂volume.restrict (Icc lo hi), d t + 2 * e t ≤ rate * Z t + q t)
    (a b : Icc lo hi) (hab : a.val ≤ b.val) :
    Real.exp (-rate * (b.val - a.val)) * Z b.val +
      2 * ∫ r in a.val..b.val, Real.exp (-rate * (r - a.val)) * e r ≤
    Z a.val + ∫ r in a.val..b.val, Real.exp (-rate * (r - a.val)) * q r := by
  let w := fun r : ℝ => Real.exp (-rate * (r - a.val))
  have hw : ContinuousOn w (Icc lo hi) := by dsimp [w]; fun_prop
  have hzc : ContinuousOn Z (Icc lo hi) := by
    simpa only [uIcc_of_le hlt.le] using hZ.continuousOn
  have hwd (t : ℝ) : HasDerivAt w (w t * (-rate)) t := by
    simpa only [w, id_eq, mul_one, sub_zero] using
      ((((hasDerivAt_id t).sub_const a.val).const_mul (-rate)).exp)
  have hwac : AbsolutelyContinuousOnInterval w lo hi :=
    ac_of_deriv hlt.le (fun t _ => (hwd t).hasDerivWithinAt) (hw.mul continuousOn_const)
  have hei := slab_interval (integrable_slab_mul he hw) a b
  have hqi := slab_interval (integrable_slab_mul hq hw) a b
  have hdi := slab_interval
    (integrable_slab_mul (hdint.sub (hzc.integrableOn_Icc.const_mul rate)) hw) a b
  have hd' : ∀ᵐ t ∂volume.restrict (Icc lo hi),
      HasDerivAt (fun r => w r * Z r) (w t * (d t - rate * Z t)) t := by
    filter_upwards [hd] with t ht
    convert (hwd t).mul ht using 1
    ring
  have hftc := ac_integral_identity hlt (hwac.fun_mul hZ) hd' a b
  have hmono := intervalIntegral.integral_mono_ae_restrict hab hdi
    (hqi.sub (hei.const_mul 2)) (by
      filter_upwards [ae_mono (Measure.restrict_mono
        (Icc_subset_Icc a.property.1 b.property.2) le_rfl) hbound] with t ht
      have hh := mul_le_mul_of_nonneg_left ht (Real.exp_pos (-rate * (t - a.val))).le
      dsimp only [w, Pi.mul_apply, Pi.sub_apply]
      nlinarith)
  simp only [Pi.sub_apply] at hmono hftc
  rw [hftc, intervalIntegral.integral_sub hqi (hei.const_mul 2),
    intervalIntegral.integral_const_mul] at hmono
  have hwa : w a.val = 1 := by simp [w]
  rw [hwa, one_mul] at hmono
  change w b.val * Z b.val + 2 * (∫ r in a.val..b.val, w r * e r) ≤
    Z a.val + ∫ r in a.val..b.val, w r * q r
  linarith



private lemma ac_integrable_bound {lo hi κ : ℝ} (hlt : lo < hi) (hκ : 0 ≤ κ)
    {Z d q : ℝ → ℝ} (hZ : AbsolutelyContinuousOnInterval Z lo hi)
    (hdint : Integrable d (volume.restrict (Icc lo hi)))
    (hq : Integrable q (volume.restrict (Icc lo hi))) (hqn : ∀ r, 0 ≤ q r)
    (hz : Z lo = 0)
    (hd : ∀ᵐ t ∂volume.restrict (Icc lo hi), HasDerivAt Z (d t) t)
    (hb : ∀ᵐ t ∂volume.restrict (Icc lo hi), d t ≤ κ * Z t + q t)
    (t : ℝ) (ht : t ∈ Icc lo hi) :
    Z t ≤ Real.exp (κ * (hi - lo)) * ∫ r, q r ∂volume.restrict (Icc lo hi) := by
  let a : Icc lo hi := ⟨lo, left_mem_Icc.mpr hlt.le⟩
  let b : Icc lo hi := ⟨t, ht⟩
  have hw := weighted_estimate hlt (e := fun _ => 0) κ hZ hdint
    (integrable_const 0) hq hd (by simpa only [mul_zero, add_zero] using hb) a b ht.1
  simp only [a, b, hz, mul_zero, intervalIntegral.integral_zero, add_zero, zero_add] at hw
  have hwi := slab_interval (integrable_slab_mul hq
    (show ContinuousOn (fun r => Real.exp (-κ * (r - lo))) (Icc lo hi) by fun_prop)) a b
  have hqi := slab_interval hq a b
  have he : (∫ r in lo..t, Real.exp (-κ * (r - lo)) * q r) ≤
      ∫ r, q r ∂volume.restrict (Icc lo hi) := by
    apply le_trans (intervalIntegral.integral_mono_ae_restrict ht.1 hwi hqi ?_)
    · rw [intervalIntegral.integral_of_le ht.1]
      exact integral_mono_measure
        (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl)
        (ae_of_all _ hqn) hq
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ)
          (sub_nonneg.mpr hr.1))) (hqn r)).trans_eq (one_mul _)
  have hh := mul_le_mul_of_nonneg_left (hw.trans he) (Real.exp_pos (κ * (t - lo))).le
  have hc : Real.exp (κ * (t - lo)) * Real.exp (-κ * (t - lo)) = 1 := by
    rw [← Real.exp_add, show κ * (t - lo) + -κ * (t - lo) = 0 by ring, Real.exp_zero]
  rw [← mul_assoc, hc, one_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 lo) hκ))
    (integral_nonneg hqn))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- The physical manifold uses its Borel measurable structure. -/
private local instance : MeasurableSpace M := borel M
/-- Compatibility of the physical topology and measurable structure. -/
private local instance : BorelSpace M := ⟨rfl⟩

private def logCutoff (ell : M → ℝ) (n : ℕ) (x : M) : ℝ :=
  DifferentialGeometry.Analysis.CutoffProfile.value (Real.log (ell x) / (n + 1 : ℝ))

private def logCoef (ell : M → ℝ) (n : ℕ) (x : M) : ℝ :=
  deriv DifferentialGeometry.Analysis.CutoffProfile.value
    (Real.log (ell x) / (n + 1 : ℝ)) / (n + 1 : ℝ)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma log_smooth (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell)
    (hpos : ∀ x, 1 ≤ ell x) : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.log (ell x)) := by
  intro x
  exact (Real.contDiffAt_log.2 (lt_of_lt_of_le zero_lt_one (hpos x)).ne').comp_contMDiffAt
    (hell x)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma logCutoff_smooth (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell)
    (hpos : ∀ x, 1 ≤ ell x) (n : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (logCutoff ell n) :=
  DifferentialGeometry.Analysis.CutoffProfile.contDiff.comp_contMDiff
    ((log_smooth ell hell hpos).div_const _)

omit [I.Boundaryless] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma logCutoff_properties (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell)
    (hpos : ∀ x, 1 ≤ ell x) (hproper : IsProperMap ell) (n : ℕ) :
    ContMDiff I 𝓘(ℝ) ∞ (logCutoff ell n) ∧ HasCompactSupport (logCutoff ell n) ∧
    (∀ x, logCutoff ell n x ∈ Icc 0 1) ∧
    (∀ x, ell x ≤ Real.exp (n + 1 : ℝ) → logCutoff ell n x = 1) ∧
    tsupport (logCutoff ell n) ⊆ {x | ell x ≤ Real.exp (2 * (n + 1 : ℝ))} := by
  let ρ : C^∞⟮I, M; ℝ⟯ := ⟨fun x => Real.log (ell x), log_smooth ell hell hpos⟩
  have hn : 0 < (n + 1 : ℝ) := by positivity
  have hs : tsupport (logCutoff ell n) ⊆ {x | ell x ≤ Real.exp (2 * (n + 1 : ℝ))} := by
    intro x hx
    have hx' := DifferentialGeometry.Analysis.tsupport_sublevelCutoff_subset ρ hn hx
    exact (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (hpos x))).mp hx'
  have hc : IsCompact {x | ell x ≤ Real.exp (2 * (n + 1 : ℝ))} := by
    have he : {x | ell x ≤ Real.exp (2 * (n + 1 : ℝ))} =
        ell ⁻¹' Icc 1 (Real.exp (2 * (n + 1 : ℝ))) := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, mem_Icc]
      exact ⟨fun h => ⟨hpos x, h⟩, fun h => h.2⟩
    rw [he]
    exact hproper.isCompact_preimage isCompact_Icc
  refine ⟨logCutoff_smooth ell hell hpos n, ?_, ?_, ?_, hs⟩
  · exact HasCompactSupport.of_support_subset_isCompact hc
      (subset_tsupport _ |>.trans hs)
  · intro x
    exact DifferentialGeometry.Analysis.CutoffProfile.mem_Icc _
  · intro x hx
    exact DifferentialGeometry.Analysis.sublevelCutoff_eq_one ρ hn
      ((Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (hpos x))).mpr hx)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma logCutoff_tendsto (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell)
    (hpos : ∀ x, 1 ≤ ell x) (x : M) :
    Tendsto (fun n => logCutoff ell n x) atTop (𝓝 1) := by
  let ρ : C^∞⟮I, M; ℝ⟯ := ⟨fun x => Real.log (ell x), log_smooth ell hell hpos⟩
  apply tendsto_const_nhds.congr'
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (ell x))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  exact (DifferentialGeometry.Analysis.sublevelCutoff_eq_one ρ (by positivity)
    (show ρ x ≤ (n + 1 : ℝ) by change Real.log (ell x) ≤ (n + 1 : ℝ); linarith)).symm

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma logCoef_continuous (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell)
    (hpos : ∀ x, 1 ≤ ell x) (n : ℕ) : Continuous (logCoef ell n) := by
  have hd : Continuous (deriv DifferentialGeometry.Analysis.CutoffProfile.value) :=
    (DifferentialGeometry.Analysis.CutoffProfile.contDiff.of_le (by simp) :
      ContDiff ℝ 1 DifferentialGeometry.Analysis.CutoffProfile.value).continuous_deriv_one
  exact (hd.comp ((log_smooth ell hell hpos).continuous.div_const _)).div_const _

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] in
private lemma logCoef_bound (ell : M → ℝ) (n : ℕ) (x : M) :
    |logCoef ell n x| ≤ DifferentialGeometry.Analysis.CutoffProfile.derivBound /
      (n + 1 : ℝ) := by
  rw [logCoef, abs_div, abs_of_pos (by positivity : 0 < (n + 1 : ℝ))]
  exact div_le_div_of_nonneg_right
    (DifferentialGeometry.Analysis.CutoffProfile.abs_deriv_le_derivBound _) (by positivity)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma logCutoff_gradient (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (n : ℕ) (x : M) : gradFun g (logCutoff ell n) x =
      (logCoef ell n x / ell x) • gradFun g ell x := by
  let φ : ℝ → ℝ := fun s =>
    DifferentialGeometry.Analysis.CutoffProfile.value (Real.log s / (n + 1 : ℝ))
  have hd : HasDerivAt φ (logCoef ell n x / ell x) (ell x) := by
    have hp := (DifferentialGeometry.Analysis.CutoffProfile.contDiff.differentiable (by simp)
      (Real.log (ell x) / (n + 1 : ℝ))).hasDerivAt
    have hl := (Real.hasDerivAt_log (lt_of_lt_of_le zero_lt_one (hpos x)).ne').div_const
      (n + 1 : ℝ)
    convert hp.comp (ell x) hl using 1 <;> dsimp only [φ, Function.comp_def, logCoef]
    ring
  change gradFun g (fun y => φ (ell y)) x = _
  rw [gradFun_comp g hd.differentiableAt (hell.mdifferentiable (by simp) x), hd.deriv]

omit [I.Boundaryless] in
private lemma bounded_mul_memLp (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : Continuous φ) (A : ℝ) (ha : ∀ x, |φ x| ≤ A)
    {u : M → ℝ} (hu : MemLp u 2 (riemannianVolumeMeasure I M g)) :
    MemLp (fun x => φ x * u x) 2 (riemannianVolumeMeasure I M g) :=
  (memLp_top_of_bound hφ.aestronglyMeasurable A
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (ha x))).fun_mul hu

private def boundedMul (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : Continuous φ) (A : ℝ) (ha : ∀ x, |φ x| ≤ A) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) := by
  let F := fun u : Lp ℝ 2 (riemannianVolumeMeasure I M g) =>
    (bounded_mul_memLp g φ hφ A ha (Lp.memLp u)).toLp (fun x => φ x * u x)
  let T : Lp ℝ 2 (riemannianVolumeMeasure I M g) →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    { toFun := F
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [(bounded_mul_memLp g φ hφ A ha (Lp.memLp (u + v))).coeFn_toLp,
          (bounded_mul_memLp g φ hφ A ha (Lp.memLp u)).coeFn_toLp,
          (bounded_mul_memLp g φ hφ A ha (Lp.memLp v)).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add (F u) (F v)] with x hx hu hv huv hF
        rw [hF]
        dsimp only [Pi.add_apply, F]
        rw [hx, hu, hv, huv]
        simp only [Pi.add_apply]
        exact mul_add _ _ _
      map_smul' := by
        intro c u
        simp only [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [(bounded_mul_memLp g φ hφ A ha (Lp.memLp (c • u))).coeFn_toLp,
          (bounded_mul_memLp g φ hφ A ha (Lp.memLp u)).coeFn_toLp,
          Lp.coeFn_smul c u, Lp.coeFn_smul c (F u)] with x hx hu hcu hF
        rw [hF]
        dsimp only [Pi.smul_apply, F]
        rw [hx, hu, hcu]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  exact T.mkContinuous A (fun u => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(bounded_mul_memLp g φ hφ A ha (Lp.memLp u)).coeFn_toLp] with x hx
    change ‖F u x‖ ≤ A * ‖u x‖
    rw [hx, norm_mul, Real.norm_eq_abs (φ x)]
    exact mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _))


omit [I.Boundaryless] in
private lemma boundedMul_coe (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : Continuous φ) (A : ℝ) (ha : ∀ x, |φ x| ≤ A)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    (fun x => boundedMul g φ hφ A ha u x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => φ x * u x) :=
  (bounded_mul_memLp g φ hφ A ha (Lp.memLp u)).coeFn_toLp

omit [I.Boundaryless] in
private lemma boundedMul_norm (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : Continuous φ) (A : ℝ) (ha : ∀ x, |φ x| ≤ A)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ‖boundedMul g φ hφ A ha u‖ ≤ A * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [boundedMul_coe g φ hφ A ha u] with x hx
  rw [hx, norm_mul, Real.norm_eq_abs (φ x)]
  exact mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)

private def logWeighted (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (A : ℝ) (hA : 0 ≤ A) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ A) (n : ℕ) :
    TensorH1Compl g 0 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (boundedMul g (logCoef ell n) (logCoef_continuous ell hell hpos n)
    (DifferentialGeometry.Analysis.CutoffProfile.derivBound / (n + 1 : ℝ))
    (logCoef_bound ell n)).comp (scalarH1Hardy g ell hell hpos A hA hlap)

private lemma logWeighted_coe (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (A : ℝ) (hA : 0 ≤ A) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ A)
    (n : ℕ) (a : TensorH1Compl g 0 0) :
    (fun x => logWeighted g ell hell hpos A hA hlap n a x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => logCoef ell n x * (scalarH1ToL2 g a x / ell x *
        Real.sqrt (g.inner x (gradFun g ell x) (gradFun g ell x)))) := by
  filter_upwards [boundedMul_coe g (logCoef ell n) (logCoef_continuous ell hell hpos n)
    (DifferentialGeometry.Analysis.CutoffProfile.derivBound / (n + 1 : ℝ))
    (logCoef_bound ell n) (scalarH1Hardy g ell hell hpos A hA hlap a),
    scalarH1Hardy_realization g ell hell hpos A hA hlap a] with x hx hy
  exact hx.trans (congrArg (fun z => logCoef ell n x * z) hy)

private lemma logWeighted_energy (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (A : ℝ) (hA : 0 ≤ A) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ A)
    (n : ℕ) (a : TensorH1Compl g 0 0) :
    Integrable (fun x => (scalarH1ToL2 g a x)^2 *
      g.inner x (gradFun g (logCutoff ell n) x) (gradFun g (logCutoff ell n) x))
      (riemannianVolumeMeasure I M g) ∧
    ‖logWeighted g ell hell hpos A hA hlap n a‖^2 =
      ∫ x, (scalarH1ToL2 g a x)^2 *
        g.inner x (gradFun g (logCutoff ell n) x) (gradFun g (logCutoff ell n) x)
        ∂riemannianVolumeMeasure I M g := by
  have he : (fun x => (logWeighted g ell hell hpos A hA hlap n a x)^2)
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarH1ToL2 g a x)^2 *
        g.inner x (gradFun g (logCutoff ell n) x) (gradFun g (logCutoff ell n) x)) := by
    filter_upwards [logWeighted_coe g ell hell hpos A hA hlap n a] with x hx
    rw [hx, logCutoff_gradient g ell hell hpos n x]
    simp only [mul_pow, div_pow, Real.sq_sqrt (metric_inner_self_nonneg g x _),
      map_smul, smul_apply, smul_eq_mul]
    ring
  refine ⟨(Lp.memLp (logWeighted g ell hell hpos A hA hlap n a)).integrable_sq.congr he, ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simpa only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] using integral_congr_ae he

private lemma logWeighted_bound (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (A : ℝ) (hA : 0 ≤ A) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ A)
    (n : ℕ) (a : TensorH1Compl g 0 0) :
    ‖logWeighted g ell hell hpos A hA hlap n a‖^2 ≤
      (DifferentialGeometry.Analysis.CutoffProfile.derivBound^2 * (2*A+4)) /
        (n + 1 : ℝ)^2 * ‖a‖^2 := by
  have hd := DifferentialGeometry.Analysis.CutoffProfile.derivBound_nonneg
  have hcoef : 0 ≤ DifferentialGeometry.Analysis.CutoffProfile.derivBound /
      (n + 1 : ℝ) := div_nonneg hd (by positivity)
  have hn := boundedMul_norm g (logCoef ell n) (logCoef_continuous ell hell hpos n)
    (DifferentialGeometry.Analysis.CutoffProfile.derivBound / (n + 1 : ℝ))
    (logCoef_bound ell n) (scalarH1Hardy g ell hell hpos A hA hlap a)
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hcoef (norm_nonneg _))).mpr hn
  rw [mul_pow] at hs
  refine hs.trans ?_
  convert mul_le_mul_of_nonneg_left (scalarH1Hardy_norm_sq_le g ell hell hpos A hA hlap a)
    (sq_nonneg (DifferentialGeometry.Analysis.CutoffProfile.derivBound / (n + 1 : ℝ))) using 1
  simp only [div_pow]
  ring

private lemma logWeighted_time (g₀ : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hEll : ContMDiff I 𝓘(ℝ) ∞ ell) (hEllPos : ∀ x, 1 ≤ ell x)
    (A : ℝ) (hA : 0 ≤ A) (hLap : ∀ x, ΔG g₀ ⟨ell, hEll⟩ x ≤ A)
    (ν : Measure ℝ) (V : Lp (TensorH1Compl g₀ 0 0) 2 ν) :
    let Err := fun (n : ℕ) (a : TensorH1Compl g₀ 0 0) =>
      ∫ x, (scalarH1ToL2 g₀ a x)^2 * g₀.inner x
        (gradFun g₀ (logCutoff ell n) x) (gradFun g₀ (logCutoff ell n) x)
        ∂riemannianVolumeMeasure I M g₀
    let Q := DifferentialGeometry.Analysis.CutoffProfile.derivBound^2 * (2*A+4)
    (∀ n, Integrable (fun r => Err n (V r)) ν ∧
      0 ≤ (∫ r, Err n (V r) ∂ν) ∧
      (∫ r, Err n (V r) ∂ν) ≤ Q / (n + 1 : ℝ)^2 * ‖V‖^2) ∧
    Tendsto (fun n => ∫ r, Err n (V r) ∂ν) atTop (𝓝 0) := by
  dsimp only
  let W := fun n => logWeighted g₀ ell hEll hEllPos A hA hLap n
  let Q := DifferentialGeometry.Analysis.CutoffProfile.derivBound^2 * (2*A+4)
  have hVi : Integrable (fun r => ‖V r‖^2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp V).aestronglyMeasurable).mp (Lp.memLp V)
  have hVnorm : (∫ r, ‖V r‖^2 ∂ν) = ‖V‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) V V).symm
  have hint (n : ℕ) : Integrable (fun r => ‖W n (V r)‖^2) ν := by
    apply (hVi.const_mul (Q / (n + 1 : ℝ)^2)).mono_nonneg
    · exact ((W n).continuous.norm.pow 2).comp_aestronglyMeasurable
        (Lp.memLp V).aestronglyMeasurable
    · filter_upwards with r
      positivity
    · filter_upwards with r
      exact logWeighted_bound g₀ ell hEll hEllPos A hA hLap n (V r)
  have hbound (n : ℕ) : (∫ r, ‖W n (V r)‖^2 ∂ν) ≤ Q / (n + 1 : ℝ)^2 * ‖V‖^2 := by
    rw [← hVnorm, ← integral_const_mul]
    exact integral_mono (hint n) (hVi.const_mul _)
      (fun r => logWeighted_bound g₀ ell hEll hEllPos A hA hLap n (V r))
  have he (n : ℕ) (r : ℝ) := (logWeighted_energy g₀ ell hEll hEllPos A hA hLap n (V r)).2.symm
  refine ⟨?_, ?_⟩
  · intro n
    simp_rw [he]
    exact ⟨hint n, integral_nonneg (fun _ => sq_nonneg _), hbound n⟩
  · simp_rw [he]
    apply squeeze_zero (fun n => integral_nonneg (fun _ => sq_nonneg _)) hbound
    have ht := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul Q
    have ht' := ht.mul_const (‖V‖^2)
    simpa only [one_div, inv_pow, ← div_eq_mul_inv, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul] using ht'

/- Transparent elaboration boundary for the full dependent time-L² conclusion. -/
private abbrev hardyTailConclusion (g₀ : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (A : ℝ) : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let X := TensorH1Compl g₀ 0 0
  let χ : ℕ → M → ℝ := fun n x =>
    DifferentialGeometry.Analysis.CutoffProfile.value (Real.log (ell x) / (n + 1 : ℝ))
  let Q := DifferentialGeometry.Analysis.CutoffProfile.derivBound ^ 2 * (2 * A + 4)
  let Err := fun (n : ℕ) (a : X) =>
    ∫ x, (scalarH1ToL2 g₀ a x) ^ 2 *
      g₀.inner x (gradFun g₀ (χ n) x) (gradFun g₀ (χ n) x) ∂μ₀
  0 ≤ Q ∧
  (∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
    (∀ x, χ n x ∈ Icc 0 1) ∧
    (∀ x, ell x ≤ Real.exp (n + 1 : ℝ) → χ n x = 1) ∧
    tsupport (χ n) ⊆ {x | ell x ≤ Real.exp (2 * (n + 1 : ℝ))}) ∧
  (∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) ∧
  (∀ (a : X) (n : ℕ),
    Integrable (fun x => (scalarH1ToL2 g₀ a x) ^ 2 *
      g₀.inner x (gradFun g₀ (χ n) x) (gradFun g₀ (χ n) x)) μ₀ ∧
    0 ≤ Err n a ∧ Err n a ≤ Q / (n + 1 : ℝ) ^ 2 * ‖a‖ ^ 2) ∧
  (∀ lo hi : ℝ,
    let ν := volume.restrict (Icc lo hi)
    ∀ V : Lp X 2 ν,
      (∀ n, Integrable (fun r => Err n (V r)) ν ∧
        0 ≤ (∫ r, Err n (V r) ∂ν) ∧
        (∫ r, Err n (V r) ∂ν) ≤ Q / (n + 1 : ℝ) ^ 2 * ‖V‖ ^ 2) ∧
      Tendsto (fun n => ∫ r, Err n (V r) ∂ν) atTop (𝓝 0))

/-- Literal logarithmic compact cutoffs have vanishing weighted spatial and temporal
energy for every native finite-energy input. -/
theorem scalarHardyLogCutoffTail
    (g₀ : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hEll : ContMDiff I 𝓘(ℝ) ∞ ell)
    (hEllPos : ∀ x, 1 ≤ ell x) (hProper : IsProperMap ell)
    (A : ℝ) (hA : 0 ≤ A) (hLap : ∀ x, ΔG g₀ ⟨ell, hEll⟩ x ≤ A) :
  hardyTailConclusion g₀ ell A
 := by
  unfold hardyTailConclusion
  dsimp only
  have hD := DifferentialGeometry.Analysis.CutoffProfile.derivBound_nonneg
  refine ⟨by positivity, ?_, logCutoff_tendsto ell hEll hEllPos, ?_, ?_⟩
  · intro n
    exact logCutoff_properties ell hEll hEllPos hProper n
  · intro a n
    obtain ⟨hi, he⟩ := logWeighted_energy g₀ ell hEll hEllPos A hA hLap n a
    refine ⟨hi, ?_, ?_⟩
    · exact he ▸ sq_nonneg _
    · exact he ▸ logWeighted_bound g₀ ell hEll hEllPos A hA hLap n a
  · intro lo hi V
    exact logWeighted_time g₀ ell hEll hEllPos A hA hLap _ V

private lemma mul_scalar_ae (g : SmoothRiemannianMetric I M)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |ρ x| ≤ A)
    (hg : ∀ x, Real.sqrt (g.inner x (gradFun g ρ x) (gradFun g ρ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    (fun x => scalarH1ToL2 g (scalarH1Mul g ρ hρ A B hA hB ha hg a) x) =ᵐ[
      riemannianVolumeMeasure I M g] fun x => ρ x * scalarH1ToL2 g a x := by
  obtain ⟨hp, he⟩ := scalarH1Mul_scalar g ρ hρ A B hA hB ha hg a
  rw [he]
  exact hp.coeFn_toLp

private lemma energy_physical (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) :
    scalarMinimalEnergy g a b = ∫ x,
      g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x)
      ∂riemannianVolumeMeasure I M g := by
  have hh := (scalarGlobalGradient_pairing g a b).2
  change ⟪a, b⟫_ℝ - ⟪scalarH1ToL2 g a, scalarH1ToL2 g b⟫_ℝ = _
  linarith

private lemma mul_transport (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) g h C)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (A B A' B' : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |ρ x| ≤ A)
    (hg : ∀ x, Real.sqrt (g.inner x (gradFun g ρ x) (gradFun g ρ x)) ≤ B)
    (hA' : 0 ≤ A') (hB' : 0 ≤ B') (ha' : ∀ x, |ρ x| ≤ A')
    (hh : ∀ x, Real.sqrt (h.inner x (gradFun h ρ x) (gradFun h ρ x)) ≤ B')
    (a : TensorH1Compl g 0 0) :
    scalarH1MetricEquiv g h he (scalarH1Mul g ρ hρ A B hA hB ha hg a) =
      scalarH1Mul h ρ hρ A' B' hA' hB' ha' hh (scalarH1MetricEquiv g h he a) := by
  apply scalarH1ToL2_injective h
  apply Lp.ext
  have hac : riemannianVolumeMeasure I M h ≪ riemannianVolumeMeasure I M g := by
    rw [riemannianVolumeMeasure_eq_withDensity g h]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [(scalarH1MetricEquiv_ae g h he
      (scalarH1Mul g ρ hρ A B hA hB ha hg a)).2,
    hac.ae_eq (mul_scalar_ae g ρ hρ A B hA hB ha hg a),
    (scalarH1MetricEquiv_ae g h he a).2,
    mul_scalar_ae h ρ hρ A' B' hA' hB' ha' hh (scalarH1MetricEquiv g h he a)]
    with x h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans (by rw [h₄, h₃]))

private lemma cutoff_energy_identity (g : SmoothRiemannianMetric I M)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (A B A₂ B₂ : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |ρ x| ≤ A)
    (hg : ∀ x, Real.sqrt (g.inner x (gradFun g ρ x) (gradFun g ρ x)) ≤ B)
    (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) (ha₂ : ∀ x, |ρ x ^ 2| ≤ A₂)
    (hg₂ : ∀ x, Real.sqrt (g.inner x (gradFun g (fun y => ρ y ^ 2) x)
      (gradFun g (fun y => ρ y ^ 2) x)) ≤ B₂) (a : TensorH1Compl g 0 0) :
    let Lρ := scalarH1Mul g ρ hρ A B hA hB ha hg
    let L₂ := scalarH1Mul g (fun y => ρ y ^ 2) (hρ.pow 2) A₂ B₂ hA₂ hB₂ ha₂ hg₂
    scalarMinimalEnergy g a (L₂ a) = scalarMinimalEnergy g (Lρ a) (Lρ a) -
      ∫ x, (scalarH1ToL2 g a x) ^ 2 * g.inner x (gradFun g ρ x) (gradFun g ρ x)
      ∂riemannianVolumeMeasure I M g := by
  dsimp only
  rw [energy_physical, energy_physical]
  rw [← integral_sub (scalarGlobalGradient_pairing g _ _).1
    (scalarH1Mul_energy_terms g ρ hρ A B hA hB ha hg a).2]
  apply integral_congr_ae
  filter_upwards [scalarH1Mul_gradient g ρ hρ A B hA hB ha hg a,
    scalarH1Mul_gradient g (fun y => ρ y ^ 2) (hρ.pow 2)
      A₂ B₂ hA₂ hB₂ ha₂ hg₂ a] with x hr hs
  have hsq : gradFun g (fun y => ρ y ^ 2) x =
      ρ x • gradFun g ρ x + ρ x • gradFun g ρ x := by
    simpa only [pow_two] using
      DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse.gradFun_mul_pointwise g
      (hρ.mdifferentiable (by simp)).mdifferentiableAt
      (hρ.mdifferentiable (by simp)).mdifferentiableAt
  change (scalarGlobalGradient g (scalarH1Mul g ρ hρ A B hA hB ha hg a) x :
    TangentSpace I x) = _ at hr
  change (scalarGlobalGradient g (scalarH1Mul g (fun y => ρ y ^ 2) (hρ.pow 2)
    A₂ B₂ hA₂ hB₂ ha₂ hg₂ a) x : TangentSpace I x) = _ at hs
  rw [hr, hs, hsq]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  rw [g.symm x (gradFun g ρ x) (scalarGlobalGradient g a x)]
  ring

private lemma transported_cutoff_identity (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) g h C)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hc : HasCompactSupport ρ)
    (A B A₂ B₂ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |ρ x| ≤ A)
    (hg : ∀ x, Real.sqrt (g.inner x (gradFun g ρ x) (gradFun g ρ x)) ≤ B)
    (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) (ha₂ : ∀ x, |ρ x ^ 2| ≤ A₂)
    (hg₂ : ∀ x, Real.sqrt (g.inner x (gradFun g (fun y => ρ y ^ 2) x)
      (gradFun g (fun y => ρ y ^ 2) x)) ≤ B₂) (a : TensorH1Compl g 0 0) :
    let T := scalarH1MetricEquiv g h he
    let Lρ := scalarH1Mul g ρ hρ A B hA hB ha hg
    let L₂ := scalarH1Mul g (fun y => ρ y ^ 2) (hρ.pow 2) A₂ B₂ hA₂ hB₂ ha₂ hg₂
    scalarMinimalEnergy h (T a) (T (L₂ a)) =
      scalarMinimalEnergy h (T (Lρ a)) (T (Lρ a)) -
      ∫ x, (scalarH1ToL2 g a x) ^ 2 * h.inner x (gradFun h ρ x) (gradFun h ρ x)
      ∂riemannianVolumeMeasure I M h := by
  dsimp only
  have hc₂ : HasCompactSupport (fun y => ρ y ^ 2) := by
    apply hc.mono
    intro x hx hz
    exact hx (by simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)])
  obtain ⟨A', B', hA', hB', ha', hg'⟩ := exists_scalarH1Mul_bounds_of_compactSupport h ρ hρ hc
  obtain ⟨A₂', B₂', hA₂', hB₂', ha₂', hg₂'⟩ :=
    exists_scalarH1Mul_bounds_of_compactSupport h (fun y => ρ y ^ 2) (hρ.pow 2) hc₂
  have hm₂ := mul_transport g h he (fun y => ρ y ^ 2) (hρ.pow 2)
    A₂ B₂ A₂' B₂' hA₂ hB₂ ha₂ hg₂ hA₂' hB₂' ha₂' hg₂' a
  have hm := mul_transport g h he ρ hρ A B A' B' hA hB ha hg hA' hB' ha' hg' a
  have hp := cutoff_energy_identity h ρ hρ A' B' A₂' B₂'
    hA' hB' ha' hg' hA₂' hB₂' ha₂' hg₂' (scalarH1MetricEquiv g h he a)
  dsimp only at hp
  have hl := congrArg (fun z => scalarMinimalEnergy h (scalarH1MetricEquiv g h he a) z) hm₂
  have hr := congrArg (fun z => scalarMinimalEnergy h z z) hm
  have hi : (∫ x, (scalarH1ToL2 h (scalarH1MetricEquiv g h he a) x) ^ 2 *
      h.inner x (gradFun h ρ x) (gradFun h ρ x) ∂riemannianVolumeMeasure I M h) =
      ∫ x, (scalarH1ToL2 g a x) ^ 2 * h.inner x (gradFun h ρ x) (gradFun h ρ x)
        ∂riemannianVolumeMeasure I M h := by
    apply integral_congr_ae
    filter_upwards [(scalarH1MetricEquiv_ae g h he a).2] with x hx
    rw [hx]
  exact hl.trans (hp.trans (congrArg₂ (· - ·) hr.symm hi))


private abbrev weakBoundary
    (g₀ : SmoothRiemannianMetric I M) {g : ℝ → SmoothRiemannianMetric I M}
    {lo hi C : ℝ} (hlt : lo < hi)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (f₀ : Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi))) : Prop :=
  ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
    let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
    let μ := fun r => riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r))
    let Pψ := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
    let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) -
      scalarMetricFamilyEnergy g₀ g hb (projIcc lo hi hlt.le r) (V r) b -
      ∫ x, metricScalarAt (g (projIcc lo hi hlt.le r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
    ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
      Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) (volume.restrict (Icc lo hi)) ∧
      (∫ r, deriv η r * Pψ r + η r * Qψ r ∂volume.restrict (Icc lo hi)) =
        -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)

omit [I.Boundaryless] in
private lemma volume_ac (g h : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure I M h ≪ riemannianVolumeMeasure I M g := by
  rw [riemannianVolumeMeasure_eq_withDensity g h]
  exact withDensity_absolutelyContinuous _ _

omit [I.Boundaryless] in
private lemma zero_integral (g h : SmoothRiemannianMetric I M) (ψ : M → ℝ) :
    (∫ x, (0 : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x * ψ x
      ∂riemannianVolumeMeasure I M h) = 0 := by
  calc
    _ = ∫ x, (0 : ℝ) ∂riemannianVolumeMeasure I M h := by
      apply integral_congr_ae
      filter_upwards [(volume_ac g h).ae_eq
        (Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g))] with x hx
      simp only [hx, Pi.zero_apply, zero_mul]
    _ = 0 := integral_zero _ _

private lemma cutoff_error_bound (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) g h C)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hc : HasCompactSupport ρ)
    (a : TensorH1Compl g 0 0) :
    (∫ x, (scalarH1ToL2 g a x)^2 * h.inner x (gradFun h ρ x) (gradFun h ρ x)
      ∂riemannianVolumeMeasure I M h) ≤
    C * Real.sqrt (C ^ Module.finrank ℝ E) *
      ∫ x, (scalarH1ToL2 g a x)^2 * g.inner x (gradFun g ρ x) (gradFun g ρ x)
        ∂riemannianVolumeMeasure I M g := by
  let q := fun x => (scalarH1ToL2 g a x)^2 * g.inner x (gradFun g ρ x) (gradFun g ρ x)
  let J := Real.sqrt (C ^ Module.finrank ℝ E)
  have hC : 0 ≤ C := zero_le_one.trans he.1
  have hv : riemannianVolumeMeasure I M h ≤
      ENNReal.ofReal J • riemannianVolumeMeasure I M g :=
    volumeMeasure_le g h (zero_lt_one.trans_le he.1)
      (fun x v => (he.2 x (mem_univ x) v).2)
  obtain ⟨A₀, D₀, hA₀, hD₀, hρA₀, hρD₀⟩ := exists_scalarH1Mul_bounds_of_compactSupport g ρ hρ hc
  have hi : Integrable q (riemannianVolumeMeasure I M g) :=
    (scalarH1Mul_energy_terms g ρ hρ A₀ D₀ hA₀ hD₀ hρA₀ hρD₀ a).2
  have hsm : Integrable (fun x => C * q x)
      (ENNReal.ofReal J • riemannianVolumeMeasure I M g) :=
    (hi.const_mul C).smul_measure ENNReal.ofReal_ne_top
  obtain ⟨A, D, hA, hD, hρA, hρD⟩ := exists_scalarH1Mul_bounds_of_compactSupport h ρ hρ hc
  have hie : Integrable (fun x => (scalarH1ToL2 g a x)^2 *
      h.inner x (gradFun h ρ x) (gradFun h ρ x)) (riemannianVolumeMeasure I M h) := by
    apply (scalarH1Mul_energy_terms h ρ hρ A D hA hD hρA hρD
      (scalarH1MetricEquiv g h he a)).2.congr
    filter_upwards [(scalarH1MetricEquiv_ae g h he a).2] with x hx
    rw [hx]
  calc
    _ ≤ ∫ x, C * q x ∂riemannianVolumeMeasure I M h := by
      apply integral_mono_ae hie (hsm.mono_measure hv)
      filter_upwards with x
      have hg := mul_le_mul_of_nonneg_left
        (inner_gradFun_le_of_metricUniformEquivalentOn g h he ρ (mem_univ x))
        (sq_nonneg (scalarH1ToL2 g a x))
      exact hg.trans_eq (by dsimp only [q]; ring)
    _ ≤ ∫ x, C * q x ∂ENNReal.ofReal J • riemannianVolumeMeasure I M g :=
      integral_mono_measure hv (ae_of_all _ fun x =>
        mul_nonneg hC (mul_nonneg (sq_nonneg _) (metric_inner_self_nonneg g x _))) hsm
    _ = _ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), integral_const_mul]
      simp only [smul_eq_mul]
      dsimp only [J, q]
      ring

private lemma negPart_transport (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) g h C) (a : TensorH1Compl g 0 0) :
    scalarH1MetricEquiv g h he (scalarH1NegPart g a) =
      scalarH1NegPart h (scalarH1MetricEquiv g h he a) := by
  apply scalarH1ToL2_injective h
  apply Lp.ext
  filter_upwards [(scalarH1MetricEquiv_ae g h he (scalarH1NegPart g a)).2,
    (volume_ac g h).ae_eq (scalarH1NegPart_scalar g a),
    scalarH1NegPart_scalar h (scalarH1MetricEquiv g h he a),
    (scalarH1MetricEquiv_ae g h he a).2] with x ht hn hn' ha
  rw [ht, hn, hn', ha]

private lemma negPart_energy_identity (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    scalarMinimalEnergy g a (scalarH1Mul g φ hφ A B hA hB ha hb (scalarH1NegPart g a)) =
      -scalarMinimalEnergy g (scalarH1NegPart g a)
        (scalarH1Mul g φ hφ A B hA hB ha hb (scalarH1NegPart g a)) := by
  rw [energy_physical, energy_physical, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [scalarH1NegPart_scalar g a, scalarH1NegPart_gradient g a,
    scalarH1Mul_gradient g φ hφ A B hA hB ha hb (scalarH1NegPart g a)] with x hs hn hm
  change (scalarGlobalGradient g (scalarH1NegPart g a) x : TangentSpace I x) =
    (if scalarH1ToL2 g a x < 0 then -scalarGlobalGradient g a x else 0) at hn
  change (scalarGlobalGradient g (scalarH1Mul g φ hφ A B hA hB ha hb
    (scalarH1NegPart g a)) x : TangentSpace I x) = _ at hm
  by_cases hx : scalarH1ToL2 g a x < 0
  · rw [ite_eq_left hx] at hn
    rw [hn]
    simp only [map_neg, neg_apply, neg_neg]
  · rw [ite_eq_right hx] at hn
    have hz : scalarH1ToL2 g (scalarH1NegPart g a) x = 0 :=
      hs.trans (max_eq_right (neg_nonpos.mpr (le_of_not_gt hx)))
    rw [hm, hn, hz]
    simp

private lemma transported_negPart_identity (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) g h C)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    let T := scalarH1MetricEquiv g h he
    let Lφ := scalarH1Mul g φ hφ A B hA hB ha hb
    scalarMinimalEnergy h (T a) (T (Lφ (scalarH1NegPart g a))) =
      -scalarMinimalEnergy h (T (scalarH1NegPart g a)) (T (Lφ (scalarH1NegPart g a))) := by
  dsimp only
  obtain ⟨A', B', hA', hB', ha', hb'⟩ := exists_scalarH1Mul_bounds_of_compactSupport h φ hφ hc
  rw [mul_transport g h he φ hφ A B A' B' hA hB ha hb hA' hB' ha' hb',
    negPart_transport g h he a]
  exact negPart_energy_identity h φ hφ A' B' hA' hB' ha' hb' (scalarH1MetricEquiv g h he a)


private lemma cutoff_negative_bound
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hScalar : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hc : HasCompactSupport ρ)
    (f₀ : Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi)))
    (hw : weakBoundary g₀ hlt hb f₀ F V)
    (hf₀ : ∀ᵐ x ∂riemannianVolumeMeasure I M g₀, 0 ≤ f₀ x)
    (hF : ∀ᵐ r ∂volume.restrict (Icc lo hi),
      ∀ᵐ x ∂riemannianVolumeMeasure I M g₀, 0 ≤ F r x)
    (hErr : Integrable (fun r => ∫ x, (scalarH1ToL2 g₀ (V r) x)^2 *
      g₀.inner x (gradFun g₀ ρ x) (gradFun g₀ ρ x) ∂riemannianVolumeMeasure I M g₀)
      (volume.restrict (Icc lo hi))) :
    ∀ᵐ r ∂volume.restrict (Icc lo hi),
      (∫ x, ρ x ^ 2 * (max (-scalarH1ToL2 g₀ (V r) x) 0)^2
        ∂riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r))) ≤
      Real.exp (κ * (hi - lo)) * (2 * C * Real.sqrt (C ^ Module.finrank ℝ E)) *
      ∫ r, (∫ x, (scalarH1ToL2 g₀ (V r) x)^2 *
        g₀.inner x (gradFun g₀ ρ x) (gradFun g₀ ρ x) ∂riemannianVolumeMeasure I M g₀)
        ∂volume.restrict (Icc lo hi) := by
  let μ₀ := riemannianVolumeMeasure I M g₀
  let ν := volume.restrict (Icc lo hi)
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let j := scalarH1ToL2 g₀
  let e := scalarMetricFamilyEnergy g₀ g hb
  let χ := fun x => ρ x ^ 2
  let N := fun r => scalarH1NegPart g₀ (V r)
  let cap := fun r => ∫ x, (j (V r) x)^2 *
    g₀.inner x (gradFun g₀ ρ x) (gradFun g₀ ρ x) ∂μ₀
  let err := fun r => C * Real.sqrt (C ^ Module.finrank ℝ E) * cap r
  have herr (r : ℝ) : 0 ≤ err r := mul_nonneg
    (mul_nonneg (zero_le_one.trans (hb lo (left_mem_Icc.mpr hlt.le)).1)
      (Real.sqrt_nonneg _))
    (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (metric_inner_self_nonneg g₀ x _))
  have herrInt : Integrable err ν := hErr.const_mul _
  obtain ⟨A₂, B₂, hA₂, hB₂, ha₂, hg₂, hout⟩ :=
    scalarWeakBoundaryNegativePartEnergy g₀ hg hlt hKD hb hpde ρ hρ hc
  let Lχ := scalarH1Mul g₀ χ (hρ.pow 2) A₂ B₂ hA₂ hB₂ ha₂ hg₂
  have he := hout f₀ F V hw
  dsimp only at he
  rcases he with ⟨_, hNscalar, _, hs, _, _, _, _, hrate, Z, hZ, _, hZE, hZlo, _, hd, _⟩
  have hz : Z lo = 0 := by
    rw [hZlo]
    calc
      _ = ∫ x, (0 : ℝ) ∂riemannianVolumeMeasure I M (g lo) := by
        apply integral_congr_ae
        filter_upwards [(volume_ac g₀ (g lo)).ae_le hf₀] with x hx
        rw [max_eq_right (neg_nonpos.mpr hx)]
        simp
      _ = 0 := integral_zero _ _
  have hload : ∀ᵐ r ∂ν, 0 ≤ ∫ x, F r x * χ x * max (-j (V r) x) 0 ∂μ r := by
    filter_upwards [hF] with r hr
    apply integral_nonneg_of_ae
    filter_upwards [(volume_ac g₀ (g (pt r))).ae_le hr] with x hx
    exact mul_nonneg (mul_nonneg hx (sq_nonneg _)) (le_max_right _ _)
  obtain ⟨A, Dρ, hA, hDρ, ha, hgρ⟩ := exists_scalarH1Mul_bounds_of_compactSupport g₀ ρ hρ hc
  let Lρ := scalarH1Mul g₀ ρ hρ A Dρ hA hDρ ha hgρ
  have hc₂ : HasCompactSupport χ := by
    apply hc.mono
    intro x hx hz
    exact hx (by simp only [χ, hz, zero_pow (by decide : (2 : ℕ) ≠ 0)])
  have hgrad (r : ℝ) : e (pt r) (V r) (Lχ (N r)) ≤ err r := by
    have hid := transported_cutoff_identity g₀ (g (pt r)) (hb _ (pt r).property)
      ρ hρ hc A Dρ A₂ B₂ hA hDρ ha hgρ hA₂ hB₂ ha₂ hg₂ (N r)
    have hbnd := cutoff_error_bound g₀ (g (pt r)) (hb _ (pt r).property) ρ hρ hc (N r)
    have hpos := scalarMinimalEnergy_nonneg (g (pt r))
      (scalarH1MetricEquiv g₀ (g (pt r)) (hb _ (pt r).property) (Lρ (N r)))
    have hneg := transported_negPart_identity g₀ (g (pt r)) (hb _ (pt r).property)
      χ (hρ.pow 2) hc₂ A₂ B₂ hA₂ hB₂ ha₂ hg₂ (V r)
    change e (pt r) (N r) (Lχ (N r)) = _ at hid
    change e (pt r) (V r) (Lχ (N r)) = -e (pt r) (N r) (Lχ (N r)) at hneg
    have hnv : (∫ x, (j (N r) x)^2 *
        g₀.inner x (gradFun g₀ ρ x) (gradFun g₀ ρ x) ∂μ₀) ≤ cap r := by
      apply integral_mono_ae (scalarH1Mul_energy_terms g₀ ρ hρ A Dρ hA hDρ ha hgρ (N r)).2
        (scalarH1Mul_energy_terms g₀ ρ hρ A Dρ hA hDρ ha hgρ (V r)).2
      filter_upwards [(hNscalar r).1] with x hx
      change (j (N r) x)^2 * _ ≤ _
      rw [hx]
      apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g₀ x _)
      by_cases hx0 : 0 ≤ j (V r) x
      · rw [max_eq_right (neg_nonpos.mpr hx0), zero_pow (by decide : (2 : ℕ) ≠ 0)]
        exact sq_nonneg _
      · rw [max_eq_left (neg_nonneg.mpr (le_of_not_ge hx0)), neg_sq]
    have heB := hbnd.trans (mul_le_mul_of_nonneg_left hnv
      (mul_nonneg (zero_le_one.trans (hb _ (pt r).property).1) (Real.sqrt_nonneg _)))
    change _ ≤ err r at heB
    linarith
  have hcurv (r : ℝ) : -κ * (∫ x, χ x * (max (-j (V r) x) 0)^2 ∂μ r) ≤
      ∫ x, metricScalarAt (g (pt r)) x * χ x * (max (-j (V r) x) 0)^2 ∂μ r := by
    rw [← integral_const_mul]
    apply integral_mono_ae ((hs r).1.const_mul (-κ)) (hs r).2.2.1
    filter_upwards with x
    have hh := mul_le_mul_of_nonneg_right (hScalar _ (pt r).property x)
      (mul_nonneg (sq_nonneg (ρ x)) (sq_nonneg (max (-j (V r) x) 0)))
    nlinarith only [hh]
  have hdiff : ∀ᵐ r ∂ν,
      -2 * (∫ x, F r x * χ x * max (-j (V r) x) 0 ∂μ r) +
        2 * e (pt r) (V r) (Lχ (N r)) -
        (∫ x, metricScalarAt (g (pt r)) x * χ x * (max (-j (V r) x) 0)^2 ∂μ r) ≤
      κ * Z r + 2 * err r := by
    filter_upwards [hload, hZE] with r hl hz'
    have hg' := hgrad r
    have hh := hcurv r
    change Z r = ∫ x, χ x * (max (-j (V r) x) 0)^2 ∂μ r at hz'
    rw [hz']
    linarith
  have hfinal (t : ℝ) (ht : t ∈ Icc lo hi) :
      Z t ≤ Real.exp (κ * (hi - lo)) * ∫ r, 2 * err r ∂ν :=
    ac_integrable_bound hlt hκ hZ hrate (herrInt.const_mul 2)
      (fun r => mul_nonneg (by norm_num) (herr r)) hz hd hdiff t ht
  filter_upwards [hZE, ae_restrict_mem measurableSet_Icc] with r hr hrt
  have hh := hfinal r hrt
  rw [hr] at hh
  convert hh using 1
  dsimp only [err]
  rw [integral_const_mul, integral_const_mul]
  ring


private lemma weakBoundary_neg_zero
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hScalar : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x)
    (ell : M → ℝ) (hEll : ContMDiff I 𝓘(ℝ) ∞ ell)
    (hEllPos : ∀ x, 1 ≤ ell x) (hProper : IsProperMap ell)
    (A : ℝ) (hA : 0 ≤ A) (hLap : ∀ x, ΔG g₀ ⟨ell, hEll⟩ x ≤ A)
    (f₀ : Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi)))
    (hw : weakBoundary g₀ hlt hb f₀ F V)
    (hf₀ : ∀ᵐ x ∂riemannianVolumeMeasure I M g₀, 0 ≤ f₀ x)
    (hF : ∀ᵐ r ∂volume.restrict (Icc lo hi),
      ∀ᵐ x ∂riemannianVolumeMeasure I M g₀, 0 ≤ F r x)
 :
    ∀ᵐ r ∂volume.restrict (Icc lo hi), scalarH1NegPart g₀ (V r) = 0 := by
  let ρ := logCutoff ell
  have hρ := logCutoff_properties ell hEll hEllPos hProper
  have hpoint := logCutoff_tendsto ell hEll hEllPos
  let μ₀ := riemannianVolumeMeasure I M g₀
  let ν := volume.restrict (Icc lo hi)
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let j := scalarH1ToL2 g₀
  let K := Real.exp (κ * (hi - lo)) * (2 * C * Real.sqrt (C ^ Module.finrank ℝ E))
  let cap := fun n => ∫ r, (∫ x, (j (V r) x)^2 *
    g₀.inner x (gradFun g₀ (ρ n) x) (gradFun g₀ (ρ n) x) ∂μ₀) ∂ν
  have htime := logWeighted_time g₀ ell hEll hEllPos A hA hLap ν V
  have hn (n : ℕ) : ∀ᵐ r ∂ν,
      (∫ x, ρ n x ^ 2 * (max (-j (V r) x) 0)^2 ∂μ r) ≤ K * cap n :=
    cutoff_negative_bound g₀ hg hlt hKD hb hpde κ hκ hScalar (ρ n) (hρ n).1
      (hρ n).2.1 f₀ F V hw hf₀ hF (htime.1 n).1
  filter_upwards [ae_all_iff.mpr hn] with r hr
  let n := scalarH1NegPart g₀ (V r)
  have hns : (fun x => j n x) =ᵐ[μ r] fun x => max (-j (V r) x) 0 :=
    (volume_ac g₀ (g (pt r))).ae_eq (scalarH1NegPart_scalar g₀ (V r))
  have hnj : MemLp (fun x => j n x) 2 (μ r) :=
    MemLp.ae_eq (scalarH1MetricEquiv_ae g₀ (g (pt r)) (hb _ (pt r).property) n).2
      (Lp.memLp (scalarH1ToL2 (g (pt r))
        (scalarH1MetricEquiv g₀ (g (pt r)) (hb _ (pt r).property) n)))
  have hj : MemLp (fun x => max (-j (V r) x) 0) 2 (μ r) := hnj.ae_eq hns
  have hdct : Tendsto (fun n => ∫ x, ρ n x ^ 2 * (max (-j (V r) x) 0)^2 ∂μ r) atTop
      (𝓝 (∫ x, (max (-j (V r) x) 0)^2 ∂μ r)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (max (-j (V r) x) 0)^2)
    · intro n
      exact ((hρ n).1.continuous.pow 2).aestronglyMeasurable.mul
        hj.integrable_sq.aestronglyMeasurable
    · exact hj.integrable_sq
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hsq : ρ n x ^ 2 ≤ 1 := by
        nlinarith [((hρ n).2.2.1 x).1, ((hρ n).2.2.1 x).2]
      exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (one_mul _)
    · filter_upwards with x
      simpa only [one_pow, one_mul] using ((hpoint x).pow 2).mul_const ((max (-j (V r) x) 0)^2)
  have hmass : (∫ x, (max (-j (V r) x) 0)^2 ∂μ r) = 0 := by
    apply le_antisymm
    · have hzero : Tendsto (fun n => K * cap n) atTop (𝓝 0) := by
        simpa only [mul_zero] using htime.2.const_mul K
      exact le_of_tendsto_of_tendsto' hdct hzero hr
    · exact integral_nonneg (fun _ => sq_nonneg _)
  have hsqzero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hj.integrable_sq).mp hmass
  have hnzero : (fun x => j n x) =ᵐ[μ r] fun _ => 0 := by
    filter_upwards [hns, hsqzero] with x hx hs
    rw [hx]
    exact eq_zero_of_pow_eq_zero (by simpa only [Pi.zero_apply] using hs)
  have hjzero : j n = 0 := by
    apply Lp.ext
    exact ((volume_ac (g (pt r)) g₀).ae_eq hnzero).trans (Lp.coeFn_zero ℝ 2 μ₀).symm
  exact scalarH1ToL2_injective g₀ (by simpa only [map_zero] using hjzero)

private lemma nonneg_of_negPart_zero (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (ha : scalarH1NegPart g a = 0) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ scalarH1ToL2 g a x := by
  have hs := scalarH1NegPart_scalar g a
  rw [ha, map_zero] at hs
  filter_upwards [hs, Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hx hz
  rw [hz] at hx
  simp only [Pi.zero_apply] at hx
  have hn := (le_max_left (-scalarH1ToL2 g a x) 0).trans_eq hx.symm
  exact neg_nonpos.mp hn

private lemma weakBoundary_sub_data
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (f₁ f₂ : Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (F₁ F₂ : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (V₁ V₂ : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi)))
    (h₁ : weakBoundary g₀ hlt hb f₁ F₁ V₁) (h₂ : weakBoundary g₀ hlt hb f₂ F₂ V₂) :
    weakBoundary g₀ hlt hb (f₁ - f₂) (F₁ - F₂) (V₁ - V₂) := by
  intro ψ hψ hψc
  dsimp only
  intro η hη hηhi
  obtain ⟨B, R, _, hR, _⟩ := scalarMetricCompactTest g₀ hg hlt hKD hb hpde ψ hψ hψc
  let μ₀ := riemannianVolumeMeasure I M g₀
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
  let m := scalarMetricFamilyMass g₀ g hb
  let e := scalarMetricFamilyEnergy g₀ g hb
  let J := scalarL2MetricFamilyMass g₀ g hb
  have hψMem : MemLp ψ 2 μ₀ := by
    let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g₀
    exact hψ.continuous.memLp_of_hasCompactSupport hψc
  let ψL := hψMem.toLp ψ
  have hpair (t : Icc lo hi) (f : Lp ℝ 2 μ₀) :
      (∫ x, f x * ψ x ∂riemannianVolumeMeasure I M (g t)) = J t f ψL := by
    rw [(scalarL2MetricFamilyMass_pair g₀ g hb t f ψL).2]
    apply integral_congr_ae
    filter_upwards [(volume_ac g₀ (g t)).ae_eq hψMem.coeFn_toLp] with x hx
    rw [hx]
  let T := fun (F : Lp (Lp ℝ 2 μ₀) 2 (volume.restrict (Icc lo hi)))
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi))) (r : ℝ) =>
    deriv η r * m (pt r) (V r) b + η r * (J (pt r) (F r) ψL - e (pt r) (V r) b + R (pt r) (V r))
  have heq (F : Lp (Lp ℝ 2 μ₀) 2 (volume.restrict (Icc lo hi)))
      (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi))) (r : ℝ) :
      deriv η r * (∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r) +
      η r * ((∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b -
        ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r) = T F V r := by
    dsimp only [T]
    rw [(hR (pt r) (V r)).2.1, (hR (pt r) (V r)).2.2.2.1, hpair (pt r) (F r)]
    ring
  have hh₁ := h₁ ψ hψ hψc η hη hηhi
  have hh₂ := h₂ ψ hψ hψc η hη hηhi
  have h₁i : Integrable (T F₁ V₁) (volume.restrict (Icc lo hi)) :=
    hh₁.1.congr (ae_of_all _ (heq F₁ V₁))
  have h₂i : Integrable (T F₂ V₂) (volume.restrict (Icc lo hi)) :=
    hh₂.1.congr (ae_of_all _ (heq F₂ V₂))
  have h₁e : (∫ r, T F₁ V₁ r ∂volume.restrict (Icc lo hi)) =
      -η lo * ∫ x, f₁ x * ψ x ∂riemannianVolumeMeasure I M (g lo) :=
    (integral_congr_ae (ae_of_all _ (heq F₁ V₁))).symm.trans hh₁.2
  have h₂e : (∫ r, T F₂ V₂ r ∂volume.restrict (Icc lo hi)) =
      -η lo * ∫ x, f₂ x * ψ x ∂riemannianVolumeMeasure I M (g lo) :=
    (integral_congr_ae (ae_of_all _ (heq F₂ V₂))).symm.trans hh₂.2
  have ha : (fun r => deriv η r * (∫ x, scalarH1ToL2 g₀ ((V₁ - V₂) r) x * ψ x ∂μ r) +
      η r * ((∫ x, (F₁ - F₂) r x * ψ x ∂μ r) - e (pt r) ((V₁ - V₂) r) b -
        ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ ((V₁ - V₂) r) x * ψ x ∂μ r))
      =ᵐ[volume.restrict (Icc lo hi)] fun r => T F₁ V₁ r - T F₂ V₂ r := by
    filter_upwards [Lp.coeFn_sub V₁ V₂, Lp.coeFn_sub F₁ F₂] with r hr hf
    rw [heq]
    dsimp only [T]
    rw [hr, hf]
    simp only [Pi.sub_apply, map_sub, sub_apply]
    ring
  refine ⟨(h₁i.sub h₂i).congr ha.symm, ?_⟩
  rw [integral_congr_ae ha, integral_sub h₁i h₂i, h₁e, h₂e]
  have hp := hpair ⟨lo, left_mem_Icc.mpr hlt.le⟩
  simp only at hp
  rw [hp f₁, hp f₂, hp (f₁ - f₂)]
  simp only [map_sub, sub_apply]
  ring


private abbrev comparisonConclusion (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {lo hi C : ℝ} (hlt : lo < hi)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C) : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
  let WeakBoundary := fun (f₀ : L) (F : Lp L 2 ν) (V : Lp X 2 ν) =>
    ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
      let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
      let Pψ := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
      let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b -
        ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
      ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
        Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
        (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) =
          -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)
  ∀ (f₁ f₂ : L) (F₁ F₂ : Lp L 2 ν) (V₁ V₂ : Lp X 2 ν),
    WeakBoundary f₁ F₁ V₁ → WeakBoundary f₂ F₂ V₂ →
    (∀ᵐ x ∂μ₀, f₁ x ≤ f₂ x) →
    (∀ᵐ r ∂ν, ∀ᵐ x ∂μ₀, F₁ r x ≤ F₂ r x) →
    ∀ᵐ r ∂ν,
      scalarH1NegPart g₀ ((V₂ - V₁) r) = 0 ∧
      (∀ᵐ x ∂μ₀, scalarH1ToL2 g₀ (V₁ r) x ≤ scalarH1ToL2 g₀ (V₂ r) x) ∧
      (∀ᵐ x ∂μ r, scalarH1ToL2 g₀ (V₁ r) x ≤ scalarH1ToL2 g₀ (V₂ r) x)

private lemma comparison_of_weak
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hScalar : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x)
    (ell : M → ℝ) (hEll : ContMDiff I 𝓘(ℝ) ∞ ell)
    (hEllPos : ∀ x, 1 ≤ ell x) (hProper : IsProperMap ell)
    (A : ℝ) (hA : 0 ≤ A) (hLap : ∀ x, ΔG g₀ ⟨ell, hEll⟩ x ≤ A) :
  comparisonConclusion g₀ hlt hb
 := by
  unfold comparisonConclusion
  dsimp only
  intro f₁ f₂ F₁ F₂ V₁ V₂ h₁ h₂ hf hF
  let μ₀ := riemannianVolumeMeasure I M g₀
  let ν := volume.restrict (Icc lo hi)
  have hw := weakBoundary_sub_data g₀ hg hlt hKD hb hpde f₂ f₁ F₂ F₁ V₂ V₁ h₂ h₁
  have hfi : ∀ᵐ x ∂μ₀, 0 ≤ (f₂ - f₁) x := by
    filter_upwards [hf, Lp.coeFn_sub f₂ f₁] with x hx hs
    rw [hs]
    exact sub_nonneg.mpr hx
  have hFs : ∀ᵐ r ∂ν, ∀ᵐ x ∂μ₀, 0 ≤ (F₂ - F₁) r x := by
    filter_upwards [hF, Lp.coeFn_sub F₂ F₁] with r hr hs
    rw [hs]
    simp only [Pi.sub_apply]
    filter_upwards [hr, Lp.coeFn_sub (F₂ r) (F₁ r)] with x hx hxs
    rw [hxs]
    exact sub_nonneg.mpr hx
  have hz := weakBoundary_neg_zero g₀ hg hlt hKD hb hpde κ hκ hScalar
    ell hEll hEllPos hProper A hA hLap (f₂ - f₁) (F₂ - F₁) (V₂ - V₁)
    hw hfi hFs
  filter_upwards [hz, Lp.coeFn_sub V₂ V₁] with r hr hs
  have hn := nonneg_of_negPart_zero g₀ ((V₂ - V₁) r) hr
  rw [hs] at hn
  simp only [Pi.sub_apply, map_sub] at hn
  have hle : ∀ᵐ x ∂μ₀, scalarH1ToL2 g₀ (V₁ r) x ≤ scalarH1ToL2 g₀ (V₂ r) x := by
    filter_upwards [hn, Lp.coeFn_sub (scalarH1ToL2 g₀ (V₂ r))
      (scalarH1ToL2 g₀ (V₁ r))] with x hx hxs
    rw [hxs] at hx
    exact sub_nonneg.mp hx
  exact ⟨hr, hle, (volume_ac g₀ (g (projIcc lo hi hlt.le r))).ae_le hle⟩


private abbrev hardyComparisonConclusion (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {lo hi C : ℝ} (hlt : lo < hi)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C) : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
  let WeakBoundary := fun (f₀ : L) (F : Lp L 2 ν) (V : Lp X 2 ν) =>
    ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
      let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
      let Pψ := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
      let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b -
        ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
      ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
        Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
        (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) =
          -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)
  (∀ (f₁ f₂ : L) (F₁ F₂ : Lp L 2 ν) (V₁ V₂ : Lp X 2 ν),
    WeakBoundary f₁ F₁ V₁ → WeakBoundary f₂ F₂ V₂ →
    (∀ᵐ x ∂μ₀, f₁ x ≤ f₂ x) →
    (∀ᵐ r ∂ν, ∀ᵐ x ∂μ₀, F₁ r x ≤ F₂ r x) →
    ∀ᵐ r ∂ν,
      scalarH1NegPart g₀ ((V₂ - V₁) r) = 0 ∧
      (∀ᵐ x ∂μ₀, scalarH1ToL2 g₀ (V₁ r) x ≤ scalarH1ToL2 g₀ (V₂ r) x) ∧
      (∀ᵐ x ∂μ r, scalarH1ToL2 g₀ (V₁ r) x ≤ scalarH1ToL2 g₀ (V₂ r) x)) ∧
  (∀ (f₀ : L) (F : Lp L 2 ν) (V₁ V₂ : Lp X 2 ν),
    WeakBoundary f₀ F V₁ → WeakBoundary f₀ F V₂ → V₁ = V₂) ∧
  (∀ (f₀ : L) (F : Lp L 2 ν) (V : Lp X 2 ν),
    WeakBoundary f₀ F V →
    (∀ᵐ x ∂μ₀, 0 ≤ f₀ x) →
    (∀ᵐ r ∂ν, ∀ᵐ x ∂μ₀, 0 ≤ F r x) →
    ∀ᵐ r ∂ν,
      scalarH1NegPart g₀ (V r) = 0 ∧
      (∀ᵐ x ∂μ₀, 0 ≤ scalarH1ToL2 g₀ (V r) x) ∧
      (∀ᵐ x ∂μ r, 0 ≤ scalarH1ToL2 g₀ (V r) x))


/-- A proper base Lyapunov function with bounded Laplacian gives comparison,
uniqueness and positivity for the original moving weak boundary law, with no scalar bound. -/
theorem scalarWeakBoundaryHardyComparison
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hScalar : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x)
    (ell : M → ℝ) (hEll : ContMDiff I 𝓘(ℝ) ∞ ell)
    (hEllPos : ∀ x, 1 ≤ ell x) (hProper : IsProperMap ell)
    (A : ℝ) (hA : 0 ≤ A) (hLap : ∀ x, ΔG g₀ ⟨ell, hEll⟩ x ≤ A) :
    hardyComparisonConclusion g₀ hlt hb := by
  unfold hardyComparisonConclusion
  dsimp only
  have hcomp := comparison_of_weak g₀ hg hlt hKD hb hpde κ hκ hScalar
    ell hEll hEllPos hProper A hA hLap
  refine ⟨hcomp, ?_, ?_⟩
  · intro f₀ F V₁ V₂ h₁ h₂
    have h12 := hcomp f₀ f₀ F F V₁ V₂ h₁ h₂ (ae_of_all _ fun _ => le_rfl)
      (ae_of_all _ fun _ => ae_of_all _ fun _ => le_rfl)
    have h21 := hcomp f₀ f₀ F F V₂ V₁ h₂ h₁ (ae_of_all _ fun _ => le_rfl)
      (ae_of_all _ fun _ => ae_of_all _ fun _ => le_rfl)
    apply Lp.ext
    filter_upwards [h12, h21] with r hr hs
    apply scalarH1ToL2_injective g₀
    apply Lp.ext
    filter_upwards [hr.2.1, hs.2.1] with x hx hy
    exact le_antisymm hx hy
  · intro f₀ F V hw hf hF
    have hz := weakBoundary_neg_zero g₀ hg hlt hKD hb hpde κ hκ hScalar
      ell hEll hEllPos hProper A hA hLap f₀ F V hw hf hF
    filter_upwards [hz] with r hr
    have hn := nonneg_of_negPart_zero g₀ (V r) hr
    exact ⟨hr, hn, (volume_ac g₀ (g (projIcc lo hi hlt.le r))).ae_le hn⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
