/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.CrossPotentialTerminalBound
import RicciFlow.Bamler.Entropy.KernelPotentialLower
import RicciFlow.Bamler.Entropy.KernelUpperFromLowerData
import RicciFlow.Bamler.Structure.PotentialSublevelEntropy
import RicciFlow.Bamler.Structure.UnitPotentialVolumeEnergy
import RicciFlow.Analysis.Heat.Evolving.SetMass

/-! # Intermediate mass for the actual macro and micro conjugate measures

Both measures use the supplied original kernel and the SAME ordinary
Riemannian volume at the earlier time. Source entropy and literal staticity
produce the microscopic kernel upper bound and macroscopic potential floor.
The actual terminal cross-potential estimate controls its microscopic mean.
A measurable set of micro mass at least one half therefore has macro mass at
least a fixed positive constant times the square of the microscopic age.
No desired macro mass, kernel comparison or selected fiber is an input.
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

/-- Nonnegative macro-potential floor on the complete band of ages one to three. -/
def intermediateMassPotentialFloor (A : ℝ) : ℝ :=
  max 0 (A + 10 + Real.log (kernelBound 4 3) + 2 * Real.log (4 * Real.pi))

/-- The terminal potential cutoff controls the microscopic mean at a nearby time. -/
def intermediateMassPotentialMean (F : ℝ) : ℝ := 2 * |F| + 1

/-- The actual fixed-age sublevel entropy gives the microscopic kernel constant. -/
def intermediateMassMicroKernelBound (A F : ℝ) : ℝ :=
  kernelBound 4 1 * Real.exp (potentialSublevelEntropyBudget A F)

/-- A scalar threshold for the elementary exponential minorant. -/
def intermediateMassExponentialThreshold (A F : ℝ) : ℝ :=
  4 * (intermediateMassPotentialMean F + intermediateMassPotentialFloor A + 1)

/-- A positive constant depending only on dimension four, entropy and cutoff. -/
def intermediateConjugateMassConstant (A F : ℝ) : ℝ :=
  Real.exp (intermediateMassPotentialFloor A - intermediateMassExponentialThreshold A F) /
    (4 * intermediateMassMicroKernelBound A F * (12 * Real.pi) ^ 2)

theorem intermediateMassMicroKernelBound_pos (A F : ℝ) :
    0 < intermediateMassMicroKernelBound A F :=
  mul_pos (kernelBound_pos (by norm_num : 0 < 4) (by norm_num : (0 : ℝ) ≤ 1))
    (Real.exp_pos _)

theorem intermediateConjugateMassConstant_pos (A F : ℝ) :
    0 < intermediateConjugateMassConstant A F := by
  unfold intermediateConjugateMassConstant
  exact div_pos (Real.exp_pos _) (mul_pos
    (mul_pos (by norm_num) (intermediateMassMicroKernelBound_pos A F))
    (sq_pos_of_pos (by positivity)))

section Probability
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]

/-- A half-mass set retains a fixed exponential integral from an actual
nonnegative shifted potential and its global mean. -/
private theorem half_mass_exp_integral_lower {f : Y → ℝ} (hf : Continuous f)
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

/-- On the actual closed four-dimensional row, any measurable half-mass set
for a nearby microscopic pole has positive original macroscopic mass at the
SAME earlier time. The constant is fixed before the row, pole, age and set.
Only original unit staticity, entropy and admitted regular history are inputs. -/
theorem ClosedUnitRicciSource.intermediate_conjugate_mass_lower
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t v : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (hvt : v < t)
    (hage : t - v ≤ 1 / 10) (q : X.data.M)
    (hpotential : kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F)
    {B : Set X.data.M} (hB : MeasurableSet B)
    (hhalf : (1 / 2 : ℝ≥0∞) ≤
      conjugateKernelMeasure X.data.S.base.metric X.kernel t q v B) :
    ENNReal.ofReal (intermediateConjugateMassConstant A F * (t - v) ^ 2) ≤
      conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint v B := by
  let S := X.data.S
  let K := X.kernel
  let p := X.data.basepoint
  let a := X.kernelStart
  let f := kernelPotential S.base.metric K v 0 p
  let μ := conjugateKernelMeasure S.base.metric K t q v
  let ν := conjugateKernelMeasure S.base.metric K 0 p v
  let σ := sliceVolume S.base.metric v
  let D := intermediateMassPotentialFloor A
  let M := intermediateMassPotentialMean F
  let C := intermediateMassMicroKernelBound A F
  let Z := intermediateMassExponentialThreshold A F
  let L := Real.exp (D - Z)
  have hn : 0 < Module.finrank ℝ E := by omega
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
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
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    dsimp only [a]
    linarith only [hh, hinv]
  have hv3 : v ∈ Icc (-3 : ℝ) (-1) := by constructor <;> linarith only [ht.1, ht.2, hvt, hage]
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
  have hNu (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 3) :
      -(A + 10) ≤ pointedNashEntropy S.base.metric K (-r) 0 p := by
    have hh := pointedNashEntropy_two_scale S X.data.isSolution hK hg le_rfl hflow hcarrier
      hn (by norm_num : (0 : ℝ) < 1) hr.1 (by linarith only [ha4, hr.2] : r ≤ 0 - a) p
      (fun x => show (-1 : ℝ) ≤ S.scalar (0 - r) x by
        simpa only [SolutionOn.scalar, SolutionFamily.scalar, zero_sub] using
          hR (-r) ⟨by linarith only [hr.2], by linarith only [hr.1]⟩ x)
    simp only [SolutionOn.family, hdim, Nat.cast_ofNat, div_one, zero_sub] at hh
    have hq : r * (1 - 2 * (-1 : ℝ) / 4 * (r - 1)) ≤ 6 := by
      nlinarith only [hr.1, hr.2,
        mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2)]
    have hlog := (Real.log_le_log hh.1 hq).trans
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6))
    have hN1 : -A ≤ pointedNashEntropy S.base.metric K (-1) 0 p := by
      simpa only [ClosedUnitRicciSource.entropy, htime, zero_sub, S, K, p] using hN
    norm_num only [show (4 : ℝ) / 2 = 2 by norm_num] at hh hlog
    linarith only [hh.2.1, hlog, hN1]
  have hfloor (x : X.data.M) : -D ≤ f x := by
    have hNv := hNu (-v) ⟨by linarith only [hv3.2], by linarith only [hv3.1]⟩
    simp only [neg_neg] at hNv
    have hh := kernelPotential_ge_neg_entropy_bound S X.data.isSolution hK hg hflow hcarrier
      hav hv0 le_rfl hn (-1) (hR v hv3) 3 (by norm_num)
      (by linarith only [hv3.1] : -(-1 : ℝ) * (0 - v) ≤ 3) p hNv x
    simpa only [SolutionOn.family, hdim, Nat.cast_ofNat,
      show (4 : ℝ) / 2 = 2 by norm_num, D, intermediateMassPotentialFloor, f] using hh
  have hcut : Real.exp (-F / 4) / 2 ≤ Real.exp
      (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4) := by
    have he := Real.exp_le_exp.mpr (by linarith only [hpotential] :
      -F / 4 ≤ -kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4)
    exact (div_le_self (Real.exp_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans he
  have hNq := X.entropy_lower_on_potential_sublevel hdim A F htime hδ ha hJ hN hstatic ht q hcut
  have hau : a ≤ t - 1 / 10 := by linarith only [ha4, ht.1]
  have hupper := kernel_le_on_interval_of_entropy_lower S X.data.isSolution hK hg hflow hcarrier
    hau hvt ht0.le hn
    (fun s hs => hR s ⟨by linarith only [hs.1, ht.1], by linarith only [hs.2, hvt, ht.2]⟩)
    (by norm_num : (0 : ℝ) ≤ 1)
    (by intro s hs; linarith only [hs.1] : ∀ s ∈ Icc (t - 1 / 10) v,
      -(-1 : ℝ) * (t - s) ≤ 1)
    hd le_rfl q hNq
  have hmicro (x : X.data.M) : K q t x v ≤ C / (t - v) ^ 2 := by
    have hh := hupper v ⟨by linarith only [hage], le_rfl⟩ x
    simp only [hdim, Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num, Real.rpow_two] at hh
    dsimp only [C, intermediateMassMicroKernelBound]
    convert hh using 1; ring
  let _ : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate hav hvt.le ht0.le q
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hav hv0.le le_rfl p
  have hhalfReal : (1 / 2 : ℝ) ≤ μ.real B := by
    have hh := ENNReal.toReal_mono (measure_ne_top μ B) hhalf
    norm_num at hh
    exact hh
  have hM : 0 ≤ M := by dsimp only [M, intermediateMassPotentialMean]; positivity
  have hD : 0 ≤ D := le_max_left _ _
  have hmean : (∫ x, f x ∂μ) ≤ M := by
    have hh := integral_scaled_cross_potential_le_terminal S X.data.isSolution hflow hg hK
      hav hvt ht0 le_rfl q p
    simp only [hdim, Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num, zero_sub] at hh
    change (-v) * (∫ x, f x ∂μ) ≤
      (-t) * kernelPotential S.base.metric K t 0 p q + 2 * (t - v) at hh
    have hp : kernelPotential S.base.metric K t 0 p q ≤ |F| :=
      hpotential.trans (le_abs_self F)
    have hterminal : (-t) * kernelPotential S.base.metric K t 0 p q ≤ 2 * |F| := by
      exact (mul_le_mul_of_nonneg_left hp (by linarith only [ht.2])).trans
        (mul_le_mul_of_nonneg_right (by linarith only [ht.1] : -t ≤ 2) (abs_nonneg F))
    have hI : (-v) * (∫ x, f x ∂μ) ≤ M := by
      dsimp only [M, intermediateMassPotentialMean]
      linarith only [hh, hterminal, hage]
    by_cases hnonpos : (∫ x, f x ∂μ) ≤ 0
    · exact hnonpos.trans hM
    · have hnonneg : 0 ≤ ∫ x, f x ∂μ := (lt_of_not_ge hnonpos).le
      have hfactor : (1 : ℝ) ≤ -v := by linarith only [hv3.2]
      have hcompare := mul_le_mul_of_nonneg_right hfactor hnonneg
      have hcompare' : (∫ x, f x ∂μ) ≤ (-v) * (∫ x, f x ∂μ) := by
        simpa only [one_mul] using hcompare
      exact hcompare'.trans hI
  have hf : Continuous f :=
    (kernelPotential_contMDiff hK hav hv0 le_rfl p).continuous
  have hlow := half_mass_exp_integral_lower hf hD hM hfloor hmean hhalfReal
  have hC : 0 < C := intermediateMassMicroKernelBound_pos A F
  have hk : Continuous (fun x => K q t x v) :=
    (hK.smooth.contMDiff_spatial hav hvt ht0.le).continuous.comp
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
      (C / (t - v) ^ 2) * ∫ x in B, Real.exp (-f x) ∂σ := by
    rw [hrow, ← integral_const_mul]
    apply integral_mono
      ((hk.mul he).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
      ((continuous_const.mul he).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    intro x
    exact mul_le_mul_of_nonneg_right (hmicro x) (Real.exp_nonneg _)
  have hvolume : (∫ x in B, Real.exp (-f x) ∂σ) =
      (4 * Real.pi * (0 - v)) ^ 2 * ν.real B := by
    have hh := X.integral_potential_weight_eq_conjugate hdim hav
      (by rw [htime]; exact hv0) (B.indicator (fun _ => (1 : ℝ)))
    simp only [htime] at hh
    change (∫ x, B.indicator (fun _ => (1 : ℝ)) x * Real.exp (-f x) ∂σ) =
      (4 * Real.pi * (0 - v)) ^ 2 * ∫ x, B.indicator (fun _ => (1 : ℝ)) x ∂ν at hh
    have hfun : (fun x : X.data.M => B.indicator (fun _ => (1 : ℝ)) x * Real.exp (-f x)) =
        B.indicator (fun x => Real.exp (-f x)) := by
      funext x
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx, one_mul]
      · simp only [Set.indicator_of_notMem hx, zero_mul]
    rw [hfun, integral_indicator hB, integral_indicator hB, setIntegral_const,
      smul_eq_mul, mul_one] at hh
    exact hh
  have hV : (4 * Real.pi * (0 - v)) ^ 2 ≤ (12 * Real.pi) ^ 2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
    nlinarith only [Real.pi_pos, hv3.1]
  have hν : 0 ≤ ν.real B := ENNReal.toReal_nonneg
  have hfinal : L / 4 ≤ C / (t - v) ^ 2 * ((12 * Real.pi) ^ 2 * ν.real B) := by
    calc
      _ ≤ ∫ x in B, Real.exp (-f x) ∂μ := hlow
      _ ≤ C / (t - v) ^ 2 * ∫ x in B, Real.exp (-f x) ∂σ := hweighted
      _ = C / (t - v) ^ 2 * ((4 * Real.pi * (0 - v)) ^ 2 * ν.real B) := by rw [hvolume]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV hν)
        (div_nonneg hC.le (sq_nonneg _))
  have hscaled := mul_le_mul_of_nonneg_right hfinal (sq_nonneg (t - v))
  have hpoly : L * (t - v) ^ 2 / 4 ≤ C * (12 * Real.pi) ^ 2 * ν.real B := by
    convert hscaled using 1 <;> field_simp [hd.ne']
  have hreal : intermediateConjugateMassConstant A F * (t - v) ^ 2 ≤ ν.real B := by
    have hden : 0 < 4 * C * (12 * Real.pi) ^ 2 := by positivity
    have hh : L * (t - v) ^ 2 / (4 * C * (12 * Real.pi) ^ 2) ≤ ν.real B := by
      apply (div_le_iff₀ hden).mpr
      nlinarith only [hpoly]
    dsimp only [intermediateConjugateMassConstant]
    change (L / (4 * C * (12 * Real.pi) ^ 2)) * (t - v) ^ 2 ≤ ν.real B
    convert hh using 1; ring
  have hh := ENNReal.ofReal_le_ofReal hreal
  change ENNReal.ofReal (intermediateConjugateMassConstant A F * (t - v) ^ 2) ≤
    ENNReal.ofReal ((ν B).toReal) at hh
  rw [ENNReal.ofReal_toReal (measure_ne_top ν B)] at hh
  exact hh

end RicciFlow.Bamler.Structure
