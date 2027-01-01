/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.IntermediateConjugateMass
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenStartupKernel
import RicciFlow.Bamler.Structure.PotentialSublevelEntropyGen

/-! # Intermediate macro mass of a microscopic half-mass set, every dimension

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_splitting_x_pp` (e). The port of
`ClosedUnitRicciSource.intermediate_conjugate_mass_lower` from `finrank ℝ E = 4` to
`0 < finrank ℝ E = n`: on an original row, a measurable set carrying half of the microscopic
conjugate probability of a pole `(q, t)` of potential `≤ F` at an earlier time `v` has macro
mass `≥ c (t - v)^{n/2}`, with `c` depending only on `n`, `A` and `F`.

The dimension enters through the entropy floor `-(A + 7n)` on ages `[1, 3]`
(`entropy_lower_on_one_three_gen`), the kernel bound `kernelBound n 1 (t - v)^{-n/2} e^Y` with
the sublevel entropy budget `Y = potentialSublevelEntropyBudgetGen n A F`, the terminal
cross-potential defect `n/2 (t - v)` and the volume factor `(4π(-v))^{n/2} ≤ (12π)^{n/2}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- Nonnegative macro-potential floor on the ages `[1, 3]`, dimension `n`. -/
def crDomPotentialFloor (n : ℕ) (A : ℝ) : ℝ :=
  max 0 (A + 7 * (n : ℝ) + Real.log (kernelBound n 3) + (n : ℝ) / 2 * Real.log (4 * Real.pi))

/-- The bound for the microscopic mean of the macro potential, dimension `n`. -/
def crDomPotentialMean (n : ℕ) (F : ℝ) : ℝ := 2 * |F| + n + 1

/-- The microscopic kernel constant at a potential sublevel, dimension `n`. -/
def crDomMicroKernelBound (n : ℕ) (A F : ℝ) : ℝ :=
  kernelBound n 1 * Real.exp (potentialSublevelEntropyBudgetGen n A F)

/-- The intermediate mass constant, dimension `n`. -/
def crDomMassConstant (n : ℕ) (A F : ℝ) : ℝ :=
  Real.exp (crDomPotentialFloor n A -
      4 * (crDomPotentialMean n F + crDomPotentialFloor n A + 1)) /
    (4 * crDomMicroKernelBound n A F * (12 * Real.pi) ^ ((n : ℝ) / 2))

theorem crDomMicroKernelBound_pos {n : ℕ} (hn : 0 < n) (A F : ℝ) :
    0 < crDomMicroKernelBound n A F :=
  mul_pos (kernelBound_pos hn (by norm_num : (0 : ℝ) ≤ 1)) (Real.exp_pos _)

theorem crDomMassConstant_pos {n : ℕ} (hn : 0 < n) (A F : ℝ) :
    0 < crDomMassConstant n A F := by
  unfold crDomMassConstant
  exact div_pos (Real.exp_pos _) (mul_pos
    (mul_pos (by norm_num) (crDomMicroKernelBound_pos hn A F))
    (Real.rpow_pos_of_pos (by positivity) _))

section Probability
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]

/-- A half-mass set retains a fixed exponential integral from an actual
nonnegative shifted potential and its global mean. -/
private theorem crDom_half_mass_exp_integral_lower {f : Y → ℝ} (hf : Continuous f)
    {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) (hlower : ∀ x, -D ≤ f x)
    (hmean : (∫ x, f x ∂μ) ≤ M) {B : Set Y}
    (hhalf : (1 / 2 : ℝ) ≤ μ.real B) :
    Real.exp (D - 4 * (M + D + 1)) / 4 ≤ ∫ x in B, Real.exp (-f x) ∂μ := by
  let Z := 4 * (M + D + 1)
  have hZ : 0 < Z := by dsimp only [Z]; linarith only [hM, hD]
  have hfi : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hshift : Integrable (fun x => f x + D) μ := hfi.add (integrable_const D)
  have hshift0 (x : Y) : 0 ≤ f x + D := by linarith only [hlower x]
  have hlocal : (∫ x in B, f x + D ∂μ) ≤ M + D := by
    calc
      _ ≤ ∫ x, f x + D ∂μ :=
        setIntegral_le_integral hshift (Eventually.of_forall hshift0)
      _ = (∫ x, f x ∂μ) + D := by
        rw [integral_add hfi (integrable_const D)]
        simp only [integral_const, probReal_univ, one_smul]
      _ ≤ M + D := by linarith only [hmean]
  have hpoint (x : Y) :
      Real.exp (D - Z) * (1 - (f x + D) / Z) ≤ Real.exp (-f x) := by
    by_cases hx : f x + D ≤ Z
    · calc
        _ ≤ Real.exp (D - Z) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (sub_le_self (1 : ℝ) (div_nonneg (hshift0 x) hZ.le))
            (Real.exp_nonneg (D - Z))
        _ ≤ Real.exp (-f x) := Real.exp_le_exp.mpr (by linarith only [hx])
    · have hfrac : 1 ≤ (f x + D) / Z :=
        (le_div_iff₀ hZ).mpr (by linarith only [lt_of_not_ge hx])
      exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg (D - Z))
        (by linarith only [hfrac])).trans (Real.exp_nonneg (-f x))
  have hexi : Integrable (fun x => Real.exp (-f x)) μ :=
    (Real.continuous_exp.comp hf.neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlini : Integrable (fun x => Real.exp (D - Z) * (1 - (f x + D) / Z)) μ :=
    ((integrable_const (1 : ℝ)).sub (hshift.div_const Z)).const_mul _
  have htangent : (∫ x in B, Real.exp (D - Z) * (1 - (f x + D) / Z) ∂μ) ≤
      ∫ x in B, Real.exp (-f x) ∂μ :=
    integral_mono hlini.integrableOn hexi.integrableOn hpoint
  rw [integral_const_mul,
    integral_sub (integrable_const _) (hshift.div_const Z).integrableOn,
    integral_div, setIntegral_const, smul_eq_mul, mul_one] at htangent
  have hfrac := div_le_div_of_nonneg_right hlocal hZ.le
  have hbudget : (M + D) / Z ≤ 1 / 4 := by
    apply (div_le_iff₀ hZ).mpr
    dsimp only [Z]
    linarith
  have hinside : (1 / 4 : ℝ) ≤ μ.real B - (∫ x in B, f x + D ∂μ) / Z := by
    linarith only [hhalf, hfrac, hbudget]
  change Real.exp (D - Z) / 4 ≤ _
  calc
    _ = Real.exp (D - Z) * (1 / 4) := by ring
    _ ≤ Real.exp (D - Z) * (μ.real B - (∫ x in B, f x + D ∂μ) / Z) :=
      mul_le_mul_of_nonneg_left hinside (Real.exp_nonneg _)
    _ ≤ _ := htangent
end Probability

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩
private local instance (X : ClosedUnitRicciSource.{u} E) (s : ℝ) :
    IsFiniteMeasure (sliceVolume X.data.S.base.metric s) :=
  DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (X.data.S.base.metric s)

/-- **Intermediate macro mass, dimension `n`.** On an original row, a measurable set of
microscopic conjugate mass `≥ 1/2` for a pole `(q, t)` of potential `≤ F` at an earlier time
`v` with `t - v ≤ 1/10` has macroscopic mass `≥ c (t - v)^{n/2}`, where
`c = crDomMassConstant n A F`. Port of `intermediate_conjugate_mass_lower`. -/
theorem ClosedUnitRicciSource.crDom_conjugate_mass_lower
    (hn : 0 < Module.finrank ℝ E) (A F : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t v : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (hvt : v < t)
    (hage : t - v ≤ 1 / 10) (q : X.data.M)
    (hpotential : kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F)
    {B : Set X.data.M} (hB : MeasurableSet B)
    (hhalf : (1 / 2 : ℝ≥0∞) ≤
      conjugateKernelMeasure X.data.S.base.metric X.kernel t q v B) :
    ENNReal.ofReal (crDomMassConstant (Module.finrank ℝ E) A F *
        (t - v) ^ ((Module.finrank ℝ E : ℝ) / 2)) ≤
      conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint v B := by
  let S := X.data.S
  let K := X.kernel
  let p := X.data.basepoint
  let a := X.kernelStart
  let nn : ℝ := (Module.finrank ℝ E : ℝ)
  let f := kernelPotential S.base.metric K v 0 p
  let μ := conjugateKernelMeasure S.base.metric K t q v
  let ν := conjugateKernelMeasure S.base.metric K 0 p v
  let σ := sliceVolume S.base.metric v
  let D := crDomPotentialFloor (Module.finrank ℝ E) A
  let M := crDomPotentialMean (Module.finrank ℝ E) F
  let C := crDomMicroKernelBound (Module.finrank ℝ E) A F
  let Z := 4 * (M + D + 1)
  let L := Real.exp (D - Z)
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hnn : 0 ≤ nn := Nat.cast_nonneg _
  have hK : IsEvolvingHeatKernel S.base.metric a 0 K := by
    simpa only [S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : a ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    dsimp only [a]
    linarith only [hh, hinv]
  have hv3 : v ∈ Icc (-3 : ℝ) (-1) := by
    constructor <;> linarith only [ht.1, ht.2, hvt, hage]
  have hav : a ≤ v := by linarith only [ha4, hv3.1]
  have ht0 : t < 0 := by linarith only [ht.2]
  have hv0 : v < 0 := hvt.trans ht0
  have hd : 0 < t - v := sub_pos.mpr hvt
  have hR (s : ℝ) (hs : s ∈ Icc (-3 : ℝ) (-1)) (x : X.data.M) :
      -1 ≤ metricScalarAt (S.base.metric s) x := by
    have hband : s ∈ Icc (splittingStart X.time δ 1) (splittingEnd X.time δ 1) := by
      simp only [splittingStart, splittingEnd, htime, one_pow, mul_one, zero_sub]
      constructor <;> linarith only [hs.1, hs.2, hinv, hδ.2]
    have hh := hstatic.scalar_lower s hband x
    simp only [inv_one, one_pow, mul_one] at hh
    exact (by linarith only [hδ.2] : (-1 : ℝ) ≤ -δ).trans hh
  have hfloor (x : X.data.M) : -D ≤ f x := by
    have hNv := X.entropy_lower_on_one_three_gen hn A htime hδ ha hJ hN hstatic
      (show -v ∈ Icc (1 : ℝ) 3 from ⟨by linarith only [hv3.2], by linarith only [hv3.1]⟩)
    simp only [neg_neg] at hNv
    exact kernelPotential_ge_neg_entropy_bound S X.data.isSolution hK hg hflow hcarrier
      hav hv0 le_rfl hn (-1) (hR v hv3) 3 (by norm_num)
      (by linarith only [hv3.1] : -(-1 : ℝ) * (0 - v) ≤ 3) p hNv x
  have hcut : Real.exp (-F / 4) / 2 ≤ Real.exp
      (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4) := by
    have he := Real.exp_le_exp.mpr (by linarith only [hpotential] :
      -F / 4 ≤ -kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4)
    exact (div_le_self (Real.exp_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans he
  have hNq := X.entropy_lower_on_potential_sublevel_gen hn A F htime
    ⟨hδ.1, by linarith only [hδ.2]⟩ ha hJ hN hstatic ht q hcut
  have hau : a ≤ t - 1 / 10 := by linarith only [ha4, ht.1]
  have hupper := kernel_le_on_interval_of_entropy_lower S X.data.isSolution hK hg hflow
    hcarrier hau hvt ht0.le hn
    (fun s hs => hR s ⟨by linarith only [hs.1, ht.1], by linarith only [hs.2, hvt, ht.2]⟩)
    (by norm_num : (0 : ℝ) ≤ 1)
    (by intro s hs; linarith only [hs.1] : ∀ s ∈ Icc (t - 1 / 10) v,
      -(-1 : ℝ) * (t - s) ≤ 1)
    hd le_rfl q hNq
  have hmicro (x : X.data.M) : K q t x v ≤ C / (t - v) ^ (nn / 2) := by
    have hh := hupper v ⟨by linarith only [hage], le_rfl⟩ x
    dsimp only [C, crDomMicroKernelBound]
    rw [mul_div_right_comm]
    exact hh
  let _ : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate hav hvt.le ht0.le q
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hav hv0.le le_rfl p
  have hhalfReal : (1 / 2 : ℝ) ≤ μ.real B := by
    have hh := ENNReal.toReal_mono (measure_ne_top μ B) hhalf
    norm_num at hh
    exact hh
  have hM : 0 ≤ M := by dsimp only [M, crDomPotentialMean]; positivity
  have hD : 0 ≤ D := le_max_left _ _
  have hmean : (∫ x, f x ∂μ) ≤ M := by
    have hh := integral_scaled_cross_potential_le_terminal S X.data.isSolution hflow hg hK
      hav hvt ht0 le_rfl q p
    change (0 - v) * (∫ x, f x ∂μ) ≤
      (0 - t) * kernelPotential S.base.metric K t 0 p q + nn / 2 * (t - v) at hh
    have hp : kernelPotential S.base.metric K t 0 p q ≤ |F| :=
      hpotential.trans (le_abs_self F)
    have hterminal : (0 - t) * kernelPotential S.base.metric K t 0 p q ≤ 2 * |F| := by
      exact (mul_le_mul_of_nonneg_left hp (by linarith only [ht.2])).trans
        (mul_le_mul_of_nonneg_right (by linarith only [ht.1] : 0 - t ≤ 2) (abs_nonneg F))
    have hnterm : nn / 2 * (t - v) ≤ nn := by
      have hh2 := mul_le_mul_of_nonneg_left (by linarith only [hage] : t - v ≤ 2)
        (by positivity : 0 ≤ nn / 2)
      linarith only [hh2]
    have hI : (0 - v) * (∫ x, f x ∂μ) ≤ M := by
      dsimp only [M, crDomPotentialMean]
      linarith only [hh, hterminal, hnterm]
    by_cases hnonpos : (∫ x, f x ∂μ) ≤ 0
    · exact hnonpos.trans hM
    · have hnonneg : 0 ≤ ∫ x, f x ∂μ := (lt_of_not_ge hnonpos).le
      have hfactor : (1 : ℝ) ≤ 0 - v := by linarith only [hv3.2]
      have hcompare := mul_le_mul_of_nonneg_right hfactor hnonneg
      have hcompare' : (∫ x, f x ∂μ) ≤ (0 - v) * (∫ x, f x ∂μ) := by
        simpa only [one_mul] using hcompare
      exact hcompare'.trans hI
  have hf : Continuous f :=
    (kernelPotential_contMDiff hK hav hv0 le_rfl p).continuous
  have hlow := crDom_half_mass_exp_integral_lower hf hD hM hfloor hmean hhalfReal
  have hC : 0 < C := crDomMicroKernelBound_pos hn A F
  have hk : Continuous (fun x => K q t x v) :=
    (hK.smooth.contMDiff_spatial hav hvt ht0.le).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hk0 : Continuous (fun x => K p 0 x v) :=
    (hK.smooth.contMDiff_spatial hav hv0 le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id)
  have he : Continuous (fun x => Real.exp (-f x)) := Real.continuous_exp.comp hf.neg
  have hrow : (∫ x in B, Real.exp (-f x) ∂μ) =
      ∫ x in B, K q t x v * Real.exp (-f x) ∂σ := by
    dsimp only [μ]
    rw [conjugateKernelMeasure_of_lt _ _ hvt, restrict_withDensity hB,
      integral_withDensity_eq_integral_toReal_smul hk.measurable.ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_ofReal (hK.positive v t hav hvt ht0.le q _).le, smul_eq_mul]
    rfl
  have hweighted : (∫ x in B, Real.exp (-f x) ∂μ) ≤
      (C / (t - v) ^ (nn / 2)) * ∫ x in B, Real.exp (-f x) ∂σ := by
    rw [hrow, ← integral_const_mul]
    apply integral_mono
      ((hk.mul he).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
      ((continuous_const.mul he).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    intro x
    exact mul_le_mul_of_nonneg_right (hmicro x) (Real.exp_nonneg _)
  have hP : 0 < 4 * Real.pi * (0 - v) := by
    have := Real.pi_pos
    have : 0 < 0 - v := by linarith only [hv0]
    positivity
  have hexpf (x : X.data.M) :
      Real.exp (-f x) = (4 * Real.pi * (0 - v)) ^ (nn / 2) * K p 0 x v := by
    have hKpos := hK.positive v 0 hav hv0 le_rfl p x
    have hlog : -f x = Real.log (K p 0 x v) + nn / 2 * Real.log (4 * Real.pi * (0 - v)) := by
      simp only [f, kernelPotential, nn]
      ring
    rw [hlog, Real.exp_add, Real.exp_log hKpos, Real.rpow_def_of_pos hP, mul_comm (nn / 2)]
    ring
  have hνB : ν.real B = ∫ x in B, K p 0 x v ∂σ := by
    have hint : Integrable (fun x => K p 0 x v) (σ.restrict B) :=
      (hk0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict
    have h0 (x : X.data.M) : 0 ≤ K p 0 x v := (hK.positive v 0 hav hv0 le_rfl p x).le
    rw [Measure.real]
    dsimp only [ν]
    rw [conjugateKernelMeasure_of_lt _ _ hv0, withDensity_apply _ hB,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall h0),
      ENNReal.toReal_ofReal (integral_nonneg h0)]
  have hvolume : (∫ x in B, Real.exp (-f x) ∂σ) =
      (4 * Real.pi * (0 - v)) ^ (nn / 2) * ν.real B := by
    simp_rw [hexpf]
    rw [integral_const_mul, hνB]
  have hV : (4 * Real.pi * (0 - v)) ^ (nn / 2) ≤ (12 * Real.pi) ^ (nn / 2) := by
    apply Real.rpow_le_rpow hP.le _ (by positivity)
    nlinarith only [Real.pi_pos, hv3.1]
  have hν : 0 ≤ ν.real B := ENNReal.toReal_nonneg
  have hT : 0 < (t - v) ^ (nn / 2) := Real.rpow_pos_of_pos hd _
  have hW : 0 < (12 * Real.pi) ^ (nn / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hfinal : L / 4 ≤ C / (t - v) ^ (nn / 2) * ((12 * Real.pi) ^ (nn / 2) * ν.real B) := by
    calc
      _ ≤ ∫ x in B, Real.exp (-f x) ∂μ := hlow
      _ ≤ C / (t - v) ^ (nn / 2) * ∫ x in B, Real.exp (-f x) ∂σ := hweighted
      _ = C / (t - v) ^ (nn / 2) * ((4 * Real.pi * (0 - v)) ^ (nn / 2) * ν.real B) := by
        rw [hvolume]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV hν)
        (div_nonneg hC.le hT.le)
  have h2 : L / 4 * (t - v) ^ (nn / 2) ≤ C * ((12 * Real.pi) ^ (nn / 2) * ν.real B) := by
    have hh := mul_le_mul_of_nonneg_right hfinal hT.le
    have hid : C / (t - v) ^ (nn / 2) * ((12 * Real.pi) ^ (nn / 2) * ν.real B) *
        (t - v) ^ (nn / 2) = C * ((12 * Real.pi) ^ (nn / 2) * ν.real B) := by
      field_simp
    rwa [hid] at hh
  have hreal : crDomMassConstant (Module.finrank ℝ E) A F * (t - v) ^ (nn / 2) ≤
      ν.real B := by
    change L / (4 * C * (12 * Real.pi) ^ (nn / 2)) * (t - v) ^ (nn / 2) ≤ ν.real B
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [h2]
  have hh := ENNReal.ofReal_le_ofReal hreal
  change ENNReal.ofReal (crDomMassConstant (Module.finrank ℝ E) A F *
    (t - v) ^ (nn / 2)) ≤ ENNReal.ofReal ((ν B).toReal) at hh
  rw [ENNReal.ofReal_toReal (measure_ne_top ν B)] at hh
  exact hh

end RicciFlow.Bamler.Structure
