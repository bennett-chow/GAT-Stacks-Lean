/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalRetainedKernelDomination
import RicciFlow.Bamler.Structure.OriginalMacroScalarSquare

/-! # Retained-pole kernel domination and scalar square in every dimension

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_splitting_macr_scale`: the
dimension-four inputs of the original-row stopping startup
(`entropy_lower_at_unit_past_age`, `exists_isHnCenter_near_potential_sublevel`,
`integral_distance_le_at_potential_sublevel`,
`conjugate_measure_le_weighted_macro_at_retained_pole`,
`original_macro_scalar_square_integrable_and_le`) with `finrank ℝ E = 4` replaced by
`0 < finrank ℝ E`. The proofs are those of dimension four; only the dimensional
constants change.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.Energy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Bamler.HeatKernelBootstrap RicciFlow.Geometry.Operator
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff NNReal ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The source-independent center distance at a potential cutoff, in dimension `n`. -/
def potentialSublevelCenterDistanceGen (n : ℕ) (A F : ℝ) : ℝ :=
  Real.sqrt (18 * max 1 (F + 4 * Real.log 2 + (A + 7 * n) +
    Real.log (gaussianKernelBound n (-2) 1) + (n : ℝ) / 2 * Real.log (4 * Real.pi)))

/-- The retained-pole comparison constant in dimension `n`. -/
def retainedKernelComparisonConstantGen (n : ℕ) (A F α d : ℝ) : ℝ :=
  weightedKernelComparisonConstant n α 0 (-1) (A + 7 * n)
    (Real.toNNReal ((potentialSublevelCenterDistanceGen n A F + Real.sqrt (2 * Hn n)) /
      Real.sqrt d)) (Real.toNNReal (2 / d)) 0

/-- The dimension-`n` comparison constant is positive. -/
theorem retainedKernelComparisonConstantGen_pos (n : ℕ) (A F α d : ℝ) :
    0 < retainedKernelComparisonConstantGen n A F α d :=
  weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- Dimension `n` form of `entropy_lower_at_unit_past_age`. -/
theorem ClosedUnitRicciSource.entropy_lower_at_unit_past_age_gen
    (hn : 0 < Module.finrank ℝ E) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ L : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    (hL : L ∈ Icc (1 : ℝ) δ⁻¹) :
    -(A + (Module.finrank ℝ E : ℝ) / 2 *
        Real.log (L * (1 + 2 * (L - 1) / (Module.finrank ℝ E : ℝ)))) ≤
      pointedNashEntropy X.data.S.base.metric X.kernel (-L) 0 X.data.basepoint := by
  let S := X.data.S
  let K := X.kernel
  let a := X.kernelStart
  have hK : IsEvolvingHeatKernel S.base.metric a 0 K := by
    simpa only [S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have ha' : a ≤ -δ⁻¹ := by
    simpa only [a, splittingStart, htime, one_pow, mul_one, zero_sub] using ha
  have hLband : -L ∈ Icc (splittingStart X.time δ 1) (splittingEnd X.time δ 1) := by
    simp only [splittingStart, splittingEnd, htime, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hL.1, hL.2, hδ.2]
  have hscalar (x : X.data.M) : (-1 : ℝ) ≤ S.scalar (0 - L) x := by
    have hh := hstatic.scalar_lower (-L) hLband x
    simp only [one_pow, inv_one, mul_one] at hh
    change -δ ≤ S.scalar (-L) x at hh
    simp only [zero_sub]
    exact (by linarith only [hδ.2] : (-1 : ℝ) ≤ -δ).trans hh
  have hcomp := pointedNashEntropy_two_scale S X.data.isSolution hK hg le_rfl hflow
    hcarrier hn (by norm_num : (0 : ℝ) < 1)
    hL.1 (by linarith only [ha', hL.2] : L ≤ 0 - a) X.data.basepoint hscalar
  have hformula : L / (1 : ℝ) *
      (1 - (2 * (-1) / (Module.finrank ℝ E : ℝ)) * (L - 1)) =
      L * (1 + 2 * (L - 1) / (Module.finrank ℝ E : ℝ)) := by
    ring
  rw [hformula] at hcomp
  have hlower := hcomp.2.1
  have hunit : -A ≤ pointedNashEntropy S.base.metric K (0 - 1) 0 X.data.basepoint := by
    simpa only [ClosedUnitRicciSource.entropy, S, K, htime] using hN
  simp only [zero_sub, SolutionOn.family_metric] at hunit hlower
  change -(A + (Module.finrank ℝ E : ℝ) / 2 *
      Real.log (L * (1 + 2 * (L - 1) / (Module.finrank ℝ E : ℝ)))) ≤
    pointedNashEntropy S.base.metric K (-L) 0 X.data.basepoint
  linarith only [hunit, hlower]

/-- On the ages `[1, 3]` the entropy is at least `-(A + 7 n)`. -/
theorem ClosedUnitRicciSource.entropy_lower_on_one_three_gen
    (hn : 0 < Module.finrank ℝ E) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ v : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    (hv : v ∈ Icc (1 : ℝ) 3) :
    -(A + 7 * (Module.finrank ℝ E : ℝ)) ≤
      pointedNashEntropy X.data.S.base.metric X.kernel (-v) 0 X.data.basepoint := by
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have hh := X.entropy_lower_at_unit_past_age_gen hn A htime hδ ha hJ hN hstatic
    (show v ∈ Icc (1 : ℝ) δ⁻¹ from ⟨hv.1, hv.2.trans (by linarith only [hinv])⟩)
  have hnr : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < Module.finrank ℝ E := by linarith only [hnr]
  have hq0 : 0 ≤ 2 * (v - 1) / (Module.finrank ℝ E : ℝ) :=
    div_nonneg (by linarith only [hv.1]) hnpos.le
  have hq4 : 2 * (v - 1) / (Module.finrank ℝ E : ℝ) ≤ 4 := by
    rw [div_le_iff₀ hnpos]
    nlinarith only [hv.2, hnr]
  have hprod : 0 < v * (1 + 2 * (v - 1) / (Module.finrank ℝ E : ℝ)) :=
    mul_pos (by linarith only [hv.1]) (by linarith only [hq0])
  have hupper : v * (1 + 2 * (v - 1) / (Module.finrank ℝ E : ℝ)) ≤ 15 := by
    nlinarith only [hv.1, hv.2, hq0, hq4]
  have hlog := (Real.log_le_log hprod hupper).trans
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 15))
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity :
    (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2)
  linarith only [hh, hmul]

/-- Dimension `n` form of `exists_isHnCenter_near_potential_sublevel`. -/
theorem ClosedUnitRicciSource.exists_isHnCenter_near_potential_sublevel_gen
    (hn : 0 < Module.finrank ℝ E) (A F : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (y : X.data.M)
    (hy : Real.exp (-F / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint y / 4)) :
    ∃ z : X.data.M, IsHnCenter X.data.S.base.metric X.kernel X.data.basepoint 0 t z ∧
      (riemannianEDistOf (X.data.S.base.metric t) z y).toReal ≤
        potentialSublevelCenterDistanceGen (Module.finrank ℝ E) A F := by
  let S := X.data.S
  let K := X.kernel
  let p := X.data.basepoint
  let a := X.kernelStart
  let nn := Module.finrank ℝ E
  let C := gaussianKernelBound nn (-2) 1
  let Y := A + 7 * (nn : ℝ)
  let L := F + 4 * Real.log 2
  let Z := F + 4 * Real.log 2 + (A + 7 * (nn : ℝ)) + Real.log C +
    (nn : ℝ) / 2 * Real.log (4 * Real.pi)
  let D := Real.sqrt (18 * max 1 Z)
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hK : IsEvolvingHeatKernel S.base.metric a 0 K := by
    simpa only [S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : a ≤ -4 := by
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at ha
    dsimp only [a]
    linarith only [ha, hinv]
  have hR (s : ℝ) (hs : s ∈ Icc (-3 : ℝ) (-1)) (x : X.data.M) :
      -1 ≤ metricScalarAt (S.base.metric s) x := by
    have hband : s ∈ Icc (splittingStart X.time δ 1) (splittingEnd X.time δ 1) := by
      simp only [splittingStart, splittingEnd, htime, one_pow, mul_one, zero_sub]
      constructor <;> linarith only [hs.1, hs.2, hinv, hδ.2]
    have hh := hstatic.scalar_lower s hband x
    simp only [inv_one, one_pow, mul_one] at hh
    exact (by linarith only [hδ.2] : (-1 : ℝ) ≤ -δ).trans hh
  have ht0 : t < 0 := by linarith only [ht.2]
  have hτ : 0 < 0 - t := sub_pos.mpr ht0
  have hat : a ≤ t := by linarith only [ha4, ht.1]
  have hRmin : ∀ x, -2 / (0 - t) ≤ metricScalarAt (S.base.metric t) x := by
    intro x
    apply le_trans _ (hR t ⟨by linarith only [ht.1], ht.2⟩ x)
    apply (div_le_iff₀ hτ).mpr
    linarith only [ht.1]
  have hgau := (kernel_gaussian_bounds S X.data.isSolution hK hg hflow hcarrier hat ht0
    le_rfl hn (-2 / (0 - t)) hRmin (by norm_num : (0 : ℝ) < 1) p).1
  have hSR : ∀ r ∈ Ioo a 0, ∀ (x : X.data.M) (v : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (S.base.metric r) x v v ≤
        deriv (fun q => (S.base.metric q).inner x v v) r := by
    intro r hr x v
    have hh := (metricDerivAt S X.data.isSolution ⟨r, hflow hr⟩ x v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  obtain ⟨z, hz⟩ := hK.exists_isHnCenter hg hSR hat ht0.le le_rfl p
  have hgaussian := hgau z hz y
  have hRparam : (-2 / (0 - t)) * (0 - t) = -2 := div_mul_cancel₀ _ hτ.ne'
  simp only [SolutionOn.family, hRparam, show (8 + 1 : ℝ) = 9 by norm_num] at hgaussian
  have hC : 0 < C := gaussianKernelBound_pos hn (-2) 1
  have hkpos := hK.positive t 0 hat ht0 le_rfl p y
  have hlog := Real.log_le_log hkpos hgaussian
  rw [Real.log_mul (mul_pos (mul_pos hC (Real.rpow_pos_of_pos hτ _))
      (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (mul_pos hC (Real.rpow_pos_of_pos hτ _)).ne' (Real.exp_pos _).ne',
    Real.log_mul hC.ne' (Real.rpow_pos_of_pos hτ _).ne', Real.log_rpow hτ,
    Real.log_exp, Real.log_exp] at hlog
  have hcut := Real.log_le_log (div_pos (Real.exp_pos (-F / 4)) (by norm_num)) hy
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_exp, Real.log_exp] at hcut
  have hf : kernelPotential S.base.metric K t 0 p y ≤ L := by
    dsimp only [L]
    linarith only [hcut]
  unfold kernelPotential at hf
  rw [Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos).ne' hτ.ne'] at hf
  have hNt := X.entropy_lower_on_one_three_gen hn A htime hδ ha hJ hN hstatic
    (v := -t) ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  simp only [neg_neg] at hNt
  have hdistquot : (riemannianEDistOf (S.base.metric t) z y).toReal ^ 2 /
      (9 * (0 - t)) ≤ Z := by
    have hneg : -(riemannianEDistOf (S.base.metric t) z y).toReal ^ 2 / (9 * (0 - t)) =
        -((riemannianEDistOf (S.base.metric t) z y).toReal ^ 2 / (9 * (0 - t))) :=
      neg_div _ _
    rw [hneg] at hlog
    dsimp only [Z, C, L, nn] at hf hNt hlog ⊢
    linear_combination hf + hlog + hNt
  have hdistSq : (riemannianEDistOf (S.base.metric t) z y).toReal ^ 2 ≤ 18 * max 1 Z := by
    have hh := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 9) hτ)).mp hdistquot
    have hscale : 9 * (0 - t) ≤ 18 := by linarith only [ht.1]
    have hm : 0 ≤ max 1 Z := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
    have hh' := hh.trans ((mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) Z)
      (mul_pos (by norm_num : (0 : ℝ) < 9) hτ).le).trans
      (mul_le_mul_of_nonneg_left hscale hm))
    simpa only [mul_comm] using hh'
  have hdist : (riemannianEDistOf (S.base.metric t) z y).toReal ≤ D :=
    Real.le_sqrt_of_sq_le hdistSq
  refine ⟨z, hz, ?_⟩
  simpa only [potentialSublevelCenterDistanceGen, D, Z, C, nn] using hdist

/-- Dimension `n` form of `integral_distance_le_at_potential_sublevel`. -/
theorem ClosedUnitRicciSource.integral_distance_le_at_potential_sublevel_gen
    (hn : 0 < Module.finrank ℝ E) (A F : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (q : X.data.M)
    (hq : Real.exp (-F / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4)) :
    (∫ x, (riemannianEDistOf (X.data.S.base.metric t) q x).toReal
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤
      potentialSublevelCenterDistanceGen (Module.finrank ℝ E) A F +
        Real.sqrt (2 * Hn (Module.finrank ℝ E)) := by
  let g := X.data.S.base.metric
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [g, htime] using X.isKernel
  have hinv : 2 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have hat : X.kernelStart ≤ t := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv, ht.1]
  obtain ⟨z, hz, hdist⟩ := X.exists_isHnCenter_near_potential_sublevel_gen hn A F
    htime hδ ha hJ hN hstatic ht q hq
  let μ := conjugateKernelProbability g X.kernel hK hat hz.1 le_rfl X.data.basepoint
  have htri := riemannianWassersteinOne_toReal_triangle (g t)
    (Measure.dirac q).toProbabilityMeasure (Measure.dirac z).toProbabilityMeasure μ
  rw [riemannianWassersteinOne_dirac_dirac,
    riemannianWassersteinOne_dirac_toReal_eq_integral] at htri
  have hcenter := hz.wassersteinOne_dirac_le hK hat le_rfl
  have hroot : Real.sqrt (Hn (Module.finrank ℝ E) * (0 - t)) ≤
      Real.sqrt (2 * Hn (Module.finrank ℝ E)) := by
    apply Real.sqrt_le_sqrt
    have hh := mul_le_mul_of_nonneg_left
      (show 0 - t ≤ 2 by linarith only [ht.1]) (Hn_pos (Module.finrank ℝ E)).le
    simpa only [mul_comm] using hh
  have hdist' : (riemannianEDistOf (g t) q z).toReal ≤
      potentialSublevelCenterDistanceGen (Module.finrank ℝ E) A F := by
    rw [riemannianEDistOf_comm]
    exact hdist
  exact htri.trans (add_le_add hdist' (hcenter.trans hroot))

/-- **Retained-pole domination in dimension `n`.** Dimension `n` form of
`conjugate_measure_le_weighted_macro_at_retained_pole`. -/
theorem ClosedUnitRicciSource.conjugate_measure_le_weighted_macro_at_retained_pole_gen
    (hn : 0 < Module.finrank ℝ E) (A F : ℝ) {α d : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hd : 0 < d)
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t s : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1))
    (hgap : t - s ∈ Icc d (1 / 10 : ℝ)) (q : X.data.M)
    (hq : Real.exp (-F / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4)) :
    conjugateKernelMeasure X.data.S.base.metric X.kernel t q s ≤
      ENNReal.ofReal (retainedKernelComparisonConstantGen (Module.finrank ℝ E) A F α d) •
        (conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint s).withDensity
          (fun x => ENNReal.ofReal (Real.exp (α *
            kernelPotential X.data.S.base.metric X.kernel s 0 X.data.basepoint x))) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let p := X.data.basepoint
  let a := X.kernelStart
  let Y := A + 7 * (Module.finrank ℝ E : ℝ)
  let B := potentialSublevelCenterDistanceGen (Module.finrank ℝ E) A F +
    Real.sqrt (2 * Hn (Module.finrank ℝ E))
  let D : ℝ≥0 := Real.toNNReal (B / Real.sqrt d)
  let L0 : ℝ≥0 := Real.toNNReal (2 / d)
  have hK : IsEvolvingHeatKernel g a 0 K := by
    simpa only [g, S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hinv : 3 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have haδ : a ≤ -δ⁻¹ := by
    simpa only [a, splittingStart, htime, one_pow, mul_one, zero_sub] using ha
  have ha3 : a ≤ -3 := haδ.trans (neg_le_neg hinv)
  have hs3 : -3 ≤ s := by linarith only [ht.1, hgap.2]
  have hst : s < t := by linarith only [hgap.1, hd]
  have hs0 : s < 0 := by linarith only [hst, ht.2]
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have has : a ≤ s := ha3.trans hs3
  have hat : a ≤ t := has.trans hst.le
  have hδ8 : δ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hδ.1, by linarith only [hδ.2]⟩
  have hN3 : -Y ≤ pointedNashEntropy g K (-3) 0 p :=
    X.entropy_lower_on_one_three_gen hn A htime hδ8 ha hJ hN hstatic
      (show (3 : ℝ) ∈ Icc (1 : ℝ) 3 from ⟨by norm_num, le_rfl⟩)
  have hNs : -Y ≤ pointedNashEntropy g K s 0 p :=
    pointedNashEntropy_ge_of_reference_le S X.data.isSolution hK hg le_rfl hflow
      hcarrier hn ha3 hs3 hs0 p hN3
  have hsδ : s ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hinv, hs3, ht.2, hst, hδ.2]
  have hR (x : X.data.M) : -δ ≤ metricScalarAt (g s) x := by
    have hh := hstatic.scalar_lower s (by simpa only [htime] using hsδ) x
    simpa only [one_pow, inv_one, mul_one] using hh
  have hδgap : δ * (t - s) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hgap.2 hδ.1.le
    nlinarith only [hh, hδ.2]
  have hRnorm (x : X.data.M) : -1 / (t - s) ≤ metricScalarAt (g s) x := by
    have hcap : δ ≤ 1 / (t - s) := (le_div_iff₀ (sub_pos.mpr hst)).2 hδgap
    have hneg : -1 / (t - s) ≤ -δ := by simpa only [neg_div] using neg_le_neg hcap
    exact hneg.trans (hR x)
  have hB : 0 ≤ B := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hD : (D : ℝ) = B / Real.sqrt d :=
    Real.coe_toNNReal _ (div_nonneg hB (Real.sqrt_nonneg d))
  have hL0 : (L0 : ℝ) = 2 / d := Real.coe_toNNReal _ (div_nonneg (by norm_num) hd.le)
  let μ := conjugateKernelProbability g K hK hat ht0 le_rfl p
  let ν := conjugateKernelProbability g K hK hat le_rfl ht0 q
  have hself : ν = (Measure.dirac q).toProbabilityMeasure := by
    apply Subtype.ext
    exact conjugateKernelMeasure_self g K t q
  have hm := X.integral_distance_le_at_potential_sublevel_gen hn A F htime hδ8
    ha hJ hN hstatic ht q hq
  have hW : (riemannianWassersteinOne (g t) μ ν).toReal ≤ D * Real.sqrt (t - s) := by
    rw [hself, riemannianWassersteinOne_comm,
      riemannianWassersteinOne_dirac_toReal_eq_integral]
    apply hm.trans
    rw [hD]
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgap.1)
      (div_nonneg hB (Real.sqrt_nonneg d))
    rw [div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 hd))] at hh
    exact hh
  have hwait : 0 - t ≤ L0 * (t - s) := by
    rw [hL0, div_mul_eq_mul_div, le_div_iff₀ hd]
    have h1 := mul_le_mul_of_nonneg_right (show 0 - t ≤ 2 by linarith only [ht.1]) hd.le
    have h2 := mul_le_mul_of_nonneg_left hgap.1 (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [h1, h2]
  have hcomp := weighted_kernel_measure_comparison_bound hα.1 hα.2 (-1) Y D L0 0
    (by simp) S X.data.isSolution hK hg hflow hcarrier has hst ht0 le_rfl le_rfl ht0
    p q hRnorm hwait (by simp) hW (Or.inl hNs)
  simp only [SolutionOn.family_metric, zero_mul, Real.exp_zero,
    ENNReal.ofReal_one, withDensity_const, one_smul] at hcomp
  convert! (postTransparency := .all) hcomp using 1

/-- Dimension `n` form of `original_macro_scalar_square_integrable_and_le`. -/
theorem ClosedUnitRicciSource.original_macro_scalar_square_integrable_and_le_gen
    (hn : 0 < Module.finrank ℝ E) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hstatic : X.almostStatic δ) :
    let g := X.data.S.base.metric
    let ν := fun t => conjugateKernelMeasure g X.kernel 0 X.data.basepoint t
    IntegrableOn (fun t => ∫ x, (metricScalarAt (g t) x) ^ 2 ∂ν t)
      (Icc (-4 : ℝ) (-1 / 2)) ∧
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, (metricScalarAt (g t) x) ^ 2 ∂ν t) ≤
        (Module.finrank ℝ E : ℝ) * δ := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  let D := Icc (-4 : ℝ) (-1 / 2)
  let ν := fun t => conjugateKernelMeasure g K 0 X.data.basepoint t
  let F := fun t => ∫ x, normSq0S (g t) x 2 (metricRicciAt (g t) x) ∂ν t
  let G := fun t => ∫ x, (metricScalarAt (g t) x) ^ 2 ∂ν t
  let s := splittingStart 0 δ 1
  let d := splittingEnd 0 δ 1
  let nr : ℝ := Module.finrank ℝ E
  have hnr : 0 ≤ nr := Nat.cast_nonneg _
  have hK : IsEvolvingHeatKernel g a 0 K := by simpa only [g, S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have ha' : a ≤ s := by simpa only [a, s, htime] using ha
  have hδ1 : δ < 1 := hδ.2.trans_lt (by norm_num)
  have hord := splitting_time_order (T := (0 : ℝ)) hδ.1 hδ1 (by norm_num : (0 : ℝ) < 1)
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have hsub : D ⊆ Icc s d := by
    intro t ht
    simp only [s, d, splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, hinv, hδ.2]
  have hbandTime : Icc s d ⊆ Icc a 0 := fun t ht =>
    ⟨ha'.trans ht.1, ht.2.trans hord.2.le⟩
  have hcarrier : Icc s d ⊆ X.domain.carrier :=
    hbandTime.trans (hJ'.trans X.domain.regular_subset)
  have hFi : IntervalIntegrable F volume s d :=
    (integral_conjugate_ricciSq_integrable_and_eq S X.data.isSolution
      (Ioo_subset_Icc_self.trans hJ') hg hK ha' hord.1.le hord.2.le le_rfl
      hcarrier X.data.basepoint).1
  have hE := staticRicciEnergy_eq_ofReal_integral S X.data.isSolution hK hg
    (Ioo_subset_Icc_self.trans hJ') ha' le_rfl hcarrier hδ.1 hδ1
    (by norm_num : (0 : ℝ) < 1) X.data.basepoint
  have hstatic' : IsAlmostStatic S K 0 δ 1 X.data.basepoint := by
    simpa only [ClosedUnitRicciSource.almostStatic, S, K, htime] using hstatic
  have hbound : (∫ t in s..d, F t) ≤ δ := by
    have hh := hstatic'.ricci_energy
    rw [hE] at hh
    simp only [one_pow, one_mul] at hh
    exact (ENNReal.ofReal_le_ofReal_iff hδ.1.le).mp hh
  have hFsmall : IntegrableOn F D :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hord.1.le).mp hFi).mono_set hsub
  have hDtime := hsub.trans hbandTime
  have hRc : ContinuousOn (Function.uncurry (fun t x => metricScalarAt (g t) x))
      (D ×ˢ univ) := (contMDiffOn_scalar_of_joint_metric_normed g
    (hg.contMDiffOn.mono (prod_mono hDtime Subset.rfl))).continuousOn
  have hGc := hK.continuousOn_conjugate_moving_integral hg
    (ha'.trans_lt (hord.1.trans hord.2)) le_rfl X.data.basepoint hDtime
    (fun t x => (metricScalarAt (g t) x) ^ 2)
    ((hRc.pow 2).congr (fun _ _ => rfl))
  have hpoint (t : ℝ) (ht : t ∈ D) : G t ≤ nr * F t := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (hDtime ht).1 (hDtime ht).2 le_rfl X.data.basepoint
    have hRs : Continuous (fun x => metricScalarAt (g t) x) :=
      continuousOn_univ.mp (hRc.uncurry_left t ht)
    have hAs : Continuous (fun x => normSq0S (g t) x 2 (metricRicciAt (g t) x)) := by
      simpa only [metricRicci_apply] using
        (Tensor.RSTensor.normSq0S_smooth (g t) (metricRicci (g t))).continuous
    have hiR := (hRs.pow 2).integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    have hiA := hAs.integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    change (∫ x, (metricScalarAt (g t) x) ^ 2 ∂ν t) ≤
      nr * ∫ x, normSq0S (g t) x 2 (metricRicciAt (g t) x) ∂ν t
    rw [← integral_const_mul]
    apply integral_mono hiR (hiA.const_mul nr)
    intro x
    exact scalar_sq_le_dim_mul_normSq_ricci (g t) x
  have hFint : IntervalIntegrable F volume (-4) (-1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hFsmall
  have hFs : (∫ t in (-4 : ℝ)..(-1 / 2), F t) ≤ ∫ t in s..d, F t := by
    apply intervalIntegral.integral_mono_interval
      (hsub (by norm_num [D] : (-4 : ℝ) ∈ D)).1 (by norm_num)
      (hsub (by norm_num [D] : (-1 / 2 : ℝ) ∈ D)).2
      (Filter.Eventually.of_forall (fun t => integral_nonneg
        (fun x => normSq0S_nonneg _ _ _ _))) hFi
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (-4 : ℝ) ≤ -1 / 2)
    (hGc.intervalIntegrable_of_Icc (by norm_num)) (hFint.const_mul nr) hpoint
  rw [intervalIntegral.integral_const_mul] at hmono
  exact ⟨hGc.integrableOn_Icc, hmono.trans (mul_le_mul_of_nonneg_left
    (hFs.trans hbound) hnr)⟩

end RicciFlow.Bamler.Structure
