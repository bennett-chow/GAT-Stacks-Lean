/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.TimeSliceEnergy
import RicciFlow.Bamler.Structure.WeightedSeparateInnerSlab
import RicciFlow.Bamler.Structure.WeightedCurvatureIntegral

/-! # Absolute bracket and scalar control at the distinguished time -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- The dimension/entropy constant for the absolute bracket and scalar
expectations at backward scale `r²`. -/
def weightedBracketScalarTimeConstant (n : ℕ) (Y : ℝ) : ℝ :=
  (2920 * ((n : ℝ) + 2) + 2 * ((n : ℝ) + 4)) *
    (weightedCurvatureTimeConstant n Y * Real.log 2) +
    4 * weightedEnergyBoundaryConstant n Y + weightedEnergySourceConstant n Y / 10 +
    weightedScalarSourceConstant n + 10 * n * Real.exp (11 * n)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem signed_time_slice_bound
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T r α Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / (2560 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    let t := T - r ^ 2
    let f := kernelPotential S.base.metric K t T p
    let w := perelmanDifferentialBracket (S.base.metric t) (T - t) f;
    -(∫ x, Real.exp (α * f x) * w x ∂conjugateKernelMeasure S.base.metric K T p t) +
      (∫ x, ((T - t) * metricScalarAt (S.base.metric t) x) * Real.exp (α * f x)
        ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      weightedBracketScalarTimeConstant (Module.finrank ℝ E) Y -
        10 * (Module.finrank ℝ E : ℝ) * Real.exp (11 * Module.finrank ℝ E) := by
  let n : ℝ := Module.finrank ℝ E
  let s := T - (11 / 10 : ℝ) * r ^ 2
  let m := T - r ^ 2
  let d := T - (1 / 2 : ℝ) * r ^ 2
  let f := fun t => kernelPotential S.base.metric K t T p
  let w := fun t => perelmanDifferentialBracket (S.base.metric t) (T - t) (f t)
  let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
  let W := fun t => ∫ x, Real.exp (α * f t x) * w t x ∂ν t
  let P := fun t => ∫ x, ((T - t) * metricScalarAt (S.base.metric t) x) *
    Real.exp (α * f t x) ∂ν t
  let G := fun t => ∫ x, Real.exp (α * f t x) *
    (normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x) +
      normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)) ∂ν t
  let C := weightedCurvatureTimeConstant (Module.finrank ℝ E) Y * Real.log 2
  let D := weightedEnergyBoundaryConstant (Module.finrank ℝ E) Y
  let A := weightedEnergySourceConstant (Module.finrank ℝ E) Y
  let B := weightedScalarSourceConstant (Module.finrank ℝ E)
  let L := 200 * (n + 2)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hsm : s < m := by dsimp only [s, m]; linarith only [hr2]
  have hmd : m < d := by dsimp only [m, d]; linarith only [hr2]
  have hdT : d < T := by dsimp only [d]; linarith only [hr2]
  have has : a < s := by dsimp only [s]; linarith only [ha, hr2]
  have htime (t : ℝ) (ht : t ∈ Icc s d) : t ∈ Ioo a T :=
    ⟨has.trans_le ht.1, ht.2.trans_lt hdT⟩
  have hinner (t : ℝ) (ht : t ∈ Icc s d) : t ∈ Ico (T - (19 / 10) * r ^ 2) T := by
    refine ⟨?_, (htime t ht).2⟩
    dsimp only [s] at ht
    linarith only [ht.1, hr2]
  have hsmall : α * (2560 * (n + 2)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hα.2
  have hquarter : α ∈ Icc (0 : ℝ) (1 / 4) := by
    refine ⟨hα.1, ?_⟩
    nlinarith only [hsmall, mul_nonneg hn hα.1]
  have hWd (t : ℝ) (ht : t ∈ Icc s d) : DifferentiableAt ℝ W t :=
    (integral_exp_kernelPotential_bracket_hasDerivAt S hS hflow hg hK
      (htime t ht) hTb p α).differentiableAt
  have hPd (t : ℝ) (ht : t ∈ Icc s d) : DifferentiableAt ℝ P t :=
    (integral_exp_kernelPotential_tau_scalar_hasDerivAt S hS hflow hg hK
      (htime t ht) hTb p α).differentiableAt
  have hWc : ContinuousOn W (Icc s d) := fun t ht => (hWd t ht).continuousAt.continuousWithinAt
  have hPc : ContinuousOn P (Icc s d) := fun t ht => (hPd t ht).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Icc s d) :=
    integral_exp_kernelPotential_curvature_continuousOn S hS hK hg has.le (hsm.trans hmd)
      hdT hTb (fun t ht => hcarrier ⟨(htime t ht).1.le, (htime t ht).2.le⟩) p α
  have hGpos (t : ℝ) (_ht : t ∈ Icc s d) : 0 ≤ G t :=
    integral_nonneg (fun x => mul_nonneg (Real.exp_pos _).le
      (add_nonneg (normSq0S_nonneg _ _ _ _) (normSq0S_nonneg _ _ _ _)))
  have hcurv : (∫ t in s..d, (T - t) * G t) ≤ C := by
    have hh := integral_exp_kernelPotential_curvature_le_log S hS hflow hcarrier hg hK
      ha hr hTb (θ := 1 / 2) (by norm_num) p hα hN
    have hlog : |Real.log (1 / 2 : ℝ)| = Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
      simp only [zero_sub, abs_neg, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    simpa only [hlog] using hh
  have hEc : ContinuousOn (fun t => (T - t) * G t) (Icc s d) :=
    (continuous_const.continuousOn.sub continuous_id.continuousOn).mul hGc
  have hsubint {u v : ℝ} (hu : s ≤ u) (huv : u ≤ v) (hv : v ≤ d) :
      (∫ t in u..v, (T - t) * G t) ≤ C := by
    apply le_trans ?_ hcurv
    exact intervalIntegral.integral_mono_interval (μ := volume) hu huv hv
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact mul_nonneg (sub_pos.mpr (ht.2.trans_lt hdT)).le
            (hGpos t (Ioc_subset_Icc_self ht)))
      (hEc.intervalIntegrable_of_Icc (hsm.trans hmd).le)
  have hbnd (t : ℝ) (ht : t ∈ Icc s d) :
      -W t ≤ L * (T - t) ^ 2 * G t + 2 * D ∧
        P t ≤ L * (T - t) ^ 2 * G t + 2 * D := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime t ht).1.le (htime t ht).2.le hTb p
    have hf := kernelPotential_contMDiff hK (htime t ht).1.le (htime t ht).2 hTb p
    have he : Continuous (fun x => Real.exp (α * f t x)) :=
      Real.continuous_exp.comp (continuous_const.mul hf.continuous)
    have hw : Continuous (w t) :=
      (perelmanDifferentialBracket_contMDiff (S.base.metric t) (T - t) hf).continuous
    have hR := (metricScalar_smooth (S.base.metric t)).continuous
    have hi {v : M → ℝ} (hc : Continuous v) : Integrable v (ν t) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hV : Integrable (fun x => (|w t x| +
        |(T - t) * metricScalarAt (S.base.metric t) x|) * Real.exp (α * f t x)) (ν t) :=
      hi ((hw.abs.add (continuous_const.mul hR).abs).mul he)
    have hb := integral_abs_weighted_bracket_scalar_le_on_inner_slab S hS hflow hcarrier
      hg hK ha hr hTb (hinner t ht) p hquarter (β := 1) (by norm_num) hN
    have hb' : (∫ x, (|w t x| + |(T - t) * metricScalarAt (S.base.metric t) x|) *
        Real.exp (α * f t x) ∂ν t) ≤ L * (T - t) ^ 2 * G t + 2 * D := by
      dsimp only at hb
      simp only [mul_one, div_one, one_add_one_eq_two] at hb
      change (∫ x, (|w t x| + |(T - t) * metricScalarAt (S.base.metric t) x|) *
        Real.exp (α * f t x) ∂ν t) ≤ L * (T - t) ^ 2 * G t + D * 2 at hb
      linarith only [hb]
    constructor
    · apply le_trans ?_ hb'
      change -(∫ x, Real.exp (α * f t x) * w t x ∂ν t) ≤ _
      rw [← integral_neg]
      apply integral_mono (hi (he.mul hw).neg) hV
      intro x
      have hh := neg_le_abs (w t x)
      have hnon := abs_nonneg ((T - t) * metricScalarAt (S.base.metric t) x)
      have hmul := mul_le_mul_of_nonneg_right (show -w t x ≤ |w t x| +
        |(T - t) * metricScalarAt (S.base.metric t) x| by linarith only [hh, hnon])
        (Real.exp_pos (α * f t x)).le
      change -(Real.exp (α * f t x) * w t x) ≤
        (|w t x| + |(T - t) * metricScalarAt (S.base.metric t) x|) * Real.exp (α * f t x)
      nlinarith only [hmul]
    · apply le_trans ?_ hb'
      apply integral_mono (hi ((continuous_const.mul hR).mul he)) hV
      intro x
      exact mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) (Real.exp_pos _).le
  have hsubL : Icc s m ⊆ Icc s d := Icc_subset_Icc le_rfl hmd.le
  have hsubR : Icc m d ⊆ Icc s d := Icc_subset_Icc hsm.le le_rfl
  have hA : 0 ≤ A := by dsimp only [A, weightedEnergySourceConstant]; positivity
  have hB : 0 ≤ B := by dsimp only [B, weightedScalarSourceConstant]; positivity
  have hleft := right_endpoint_le_time_energy (T := T) hsm (hmd.trans hdT)
    (show 0 ≤ L by dsimp only [L]; positivity) hA
    (show 0 ≤ 320 * (n + 2) by positivity) (hWc.neg.mono hsubL)
    (fun t ht => (hWd t (hsubL (Ioo_subset_Icc_self ht))).neg)
    (hGc.mono hsubL) (fun t ht => hGpos t (hsubL ht))
    (fun t ht => (hbnd t (hsubL ht)).1) (hsubint le_rfl hsm.le hmd.le)
    (fun t ht => by
      rw [deriv.neg]
      exact neg_deriv_weighted_bracket_le_on_inner_slab S hS hflow hcarrier hg hK
        ha hr hTb (hinner t (hsubL (Ioo_subset_Icc_self ht))) p hquarter hN)
  have hright := left_endpoint_le_time_energy (T := T) hmd hdT
    (show 0 ≤ L by dsimp only [L]; positivity) hB
    (show 0 ≤ 2 * (n + 4) by positivity) (hPc.mono hsubR)
    (fun t ht => hPd t (hsubR (Ioo_subset_Icc_self ht)))
    (hGc.mono hsubR) (fun t ht => hGpos t (hsubR ht))
    (fun t ht => (hbnd t (hsubR ht)).2) (hsubint hsm.le hmd.le le_rfl)
    (fun t ht => neg_deriv_weighted_scalar_le_on_inner_slab S hS hflow hcarrier hg hK
      ha hr hTb (hinner t (hsubR (Ioo_subset_Icc_self ht))) p hquarter)
  have hlform : (L * (T - s) * C + 2 * D * (m - s)) / (m - s) +
      A * (m - s) / (T - m) + 320 * (n + 2) * C =
        (11 * L + 320 * (n + 2)) * C + 2 * D + A / 10 := by
    dsimp only [s, m]
    ring_nf
    field_simp [hr.ne']
    ring
  have hrform : (L * (T - m) * C + 2 * D * (d - m)) / (d - m) +
      B * (d - m) / (T - d) + 2 * (n + 4) * C =
        (2 * L + 2 * (n + 4)) * C + 2 * D + B := by
    dsimp only [m, d]
    ring_nf
    field_simp [hr.ne']
    ring
  rw [hlform] at hleft
  rw [hrform] at hright
  change -W m + P m ≤ _
  change -W m ≤ _ at hleft
  dsimp only [weightedBracketScalarTimeConstant]
  change -W m + P m ≤ (2920 * (n + 2) + 2 * (n + 4)) * C + 4 * D + A / 10 + B +
    10 * n * Real.exp (11 * n) - 10 * n * Real.exp (11 * n)
  dsimp only [L] at hleft hright
  linarith only [hleft, hright]

/-- The separate absolute bracket and scalar expectations are uniformly
bounded at `T-r²`, from the single outer Nash entropy lower bound. -/
theorem integral_abs_bracket_scalar_at_scale_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T r α Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / (2560 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    let t := T - r ^ 2
    let f := kernelPotential S.base.metric K t T p
    let w := perelmanDifferentialBracket (S.base.metric t) (T - t) f
    (∫ x, (|w x| + |(T - t) * metricScalarAt (S.base.metric t) x|) * Real.exp (α * f x)
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      weightedBracketScalarTimeConstant (Module.finrank ℝ E) Y := by
  let n : ℝ := Module.finrank ℝ E
  let t := T - r ^ 2
  let f := kernelPotential S.base.metric K t T p
  let w := perelmanDifferentialBracket (S.base.metric t) (T - t) f
  let R := metricScalarAt (S.base.metric t)
  let e := fun x => Real.exp (α * f x)
  let ν := conjugateKernelMeasure S.base.metric K T p t
  let W := ∫ x, e x * w x ∂ν
  let P := ∫ x, ((T - t) * R x) * e x ∂ν
  let Z := ∫ x, e x ∂ν
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have ht : t ∈ Ico (T - (19 / 10) * r ^ 2) T := by
    dsimp only [t]
    constructor <;> linarith only [hr2]
  have hat : a < t := by dsimp only [t]; linarith only [ha, hr2]
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat.le ht.2.le hTb p
  have hf := kernelPotential_contMDiff hK hat.le ht.2 hTb p
  have he : Continuous e := Real.continuous_exp.comp (continuous_const.mul hf.continuous)
  have hw : Continuous w :=
    (perelmanDifferentialBracket_contMDiff (S.base.metric t) (T - t) hf).continuous
  have hR : Continuous R := (metricScalar_smooth (S.base.metric t)).continuous
  have hi {v : M → ℝ} (hc : Continuous v) : Integrable v ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hV : Integrable (fun x => (|w x| + |(T - t) * R x|) * e x) ν :=
    hi ((hw.abs.add (continuous_const.mul hR).abs).mul he)
  have hP : Integrable (fun x => (T - t) * R x * e x) ν :=
    hi ((continuous_const.mul hR).mul he)
  have hsum := ((hi (he.mul hw)).neg.add hP).add ((hi he).const_mul (10 * n))
  have hdom : (∫ x, (|w x| + |(T - t) * R x|) * e x ∂ν) ≤ -W + P + 10 * n * Z := by
    have hh := integral_mono hV hsum (fun x => by
      have hneg := kernel_perelmanDifferentialBracket_nonpos S hS hflow hg hK hat.le ht.2 hTb p x
      change w x ≤ 0 at hneg
      have hlow := scalar_curvature_ge_on_inner_slab S hS hflow hcarrier ha hr ht x
      have hl : -5 * n ≤ (T - t) * R x := by
        have hc := (div_le_iff₀ hr2).mp hlow
        change -5 * n ≤ R x * r ^ 2 at hc
        dsimp only [t]
        nlinarith only [hc]
      have hscalar : |(T - t) * R x| ≤ (T - t) * R x + 10 * n :=
        abs_le.mpr ⟨by linarith only [hl], by linarith only [hn]⟩
      have hmul := mul_le_mul_of_nonneg_right hscalar (Real.exp_pos (α * f x)).le
      rw [abs_of_nonpos hneg]
      change (-w x + |(T - t) * R x|) * e x ≤
        -(e x * w x) + (T - t) * R x * e x + 10 * n * e x
      change |(T - t) * R x| * e x ≤ ((T - t) * R x + 10 * n) * e x at hmul
      nlinarith only [hmul])
    erw [integral_add ((hi (he.mul hw)).neg.add hP) ((hi he).const_mul (10 * n)),
      integral_add (hi (he.mul hw)).neg hP, integral_neg, integral_const_mul] at hh
    exact hh
  have hsmall : α * (2560 * (n + 2)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hα.2
  have hhalf : α ≤ 1 / 2 := by nlinarith only [hsmall, mul_nonneg hn hα.1]
  have hm := integral_exp_kernelPotential_le_on_inner_slab S hS hflow hcarrier hg hK
    ha hr hTb ht p ⟨hα.1, hhalf⟩
  have hZ : Z ≤ Real.exp (11 * n) := hm.trans (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (show 0 ≤ 11 * n by positivity) (hhalf.trans (by norm_num))))
  have hZ' := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 10 * n by positivity)
  have hs := signed_time_slice_bound S hS hflow hcarrier hg hK ha hr hTb p hα hN
  change -W + P ≤ weightedBracketScalarTimeConstant (Module.finrank ℝ E) Y -
    10 * n * Real.exp (11 * n) at hs
  change (∫ x, (|w x| + |(T - t) * R x|) * e x ∂ν) ≤ _
  linarith only [hdom, hZ', hs]

end RicciFlow.Bamler.Structure
