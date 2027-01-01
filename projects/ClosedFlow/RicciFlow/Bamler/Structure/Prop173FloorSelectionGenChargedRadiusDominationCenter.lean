/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedRadiusDominationMass
import RicciFlow.Bamler.Structure.IntermediateTransportSliceMass

/-! # An intermediate transport center ball of positive macro mass, every dimension

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_splitting_x_pp` (e). The port of
`ClosedUnitRicciSource.exists_intermediate_transport_center_ball` from `finrank ℝ E = 4` to
`0 < finrank ℝ E = n`. An `H_n`-center ball at the intermediate time `v`, with
`t - v ≈ (β ρ)²` and `β = ζ / (100 (H_n + 1))`, carries half of the microscopic probability,
lies in the original P-star slice of radius `ζ ρ`, and has macro mass `≥ c' ρⁿ`
(`crDom_conjugate_mass_lower` with `(t - v)^{n/2} ≥ (β ρ / 2)ⁿ`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Variance RicciFlow.Bamler.Transport
open scoped Manifold ContDiff ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- `(x²)^{n/2} = xⁿ` for `x ≥ 0`. -/
theorem crDom_sq_rpow_half {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ 2) ^ ((n : ℝ) / 2) = x ^ n := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx, ← Real.rpow_natCast x n]
  congr 1
  push_cast
  ring

/-- A fixed small fraction of the outer transport radius, dimension `n`. -/
def crDomTimeScale (n : ℕ) (ζ : ℝ) : ℝ := ζ / (100 * (Hn n + 1))

theorem crDomTimeScale_pos (n : ℕ) {ζ : ℝ} (hζ : 0 < ζ) : 0 < crDomTimeScale n ζ := by
  have hH := Hn_pos n
  exact div_pos hζ (by positivity : 0 < 100 * (Hn n + 1))

private theorem crDomTimeScale_bounds (n : ℕ) {ζ : ℝ} (hζ : ζ ∈ Ioc (0 : ℝ) 1) :
    crDomTimeScale n ζ < ζ ∧ crDomTimeScale n ζ ≤ 1 / 100 ∧
      3 * Real.sqrt (Hn n) * crDomTimeScale n ζ < ζ := by
  have hH := Hn_pos n
  have hs : Real.sqrt (Hn n) ≤ Hn n + 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith only [hH, sq_nonneg (Hn n)]
  have hden : 0 < 100 * (Hn n + 1) := by positivity
  unfold crDomTimeScale
  refine ⟨?_, ?_, ?_⟩
  · apply (div_lt_iff₀ hden).mpr
    nlinarith only [hζ.1, mul_pos hζ.1 hH]
  · apply (div_le_iff₀ hden).mpr
    nlinarith only [hζ.2, hH]
  · have hroot := mul_le_mul_of_nonneg_right hs (div_nonneg hζ.1.le hden.le)
    have hcancel : (Hn n + 1) * (ζ / (100 * (Hn n + 1))) = ζ / 100 := by
      field_simp
    rw [hcancel] at hroot
    nlinarith only [hroot, hζ.1]

/-- The lower macro-mass coefficient of the P-star slice, dimension `n`. -/
def crDomTransportMassConstant (n : ℕ) (A F ζ : ℝ) : ℝ :=
  crDomMassConstant n A F * crDomTimeScale n ζ ^ n / 2 ^ n

theorem crDomTransportMassConstant_pos {n : ℕ} (hn : 0 < n) (A F : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    0 < crDomTransportMassConstant n A F ζ :=
  div_pos (mul_pos (crDomMassConstant_pos hn A F)
    (pow_pos (crDomTimeScale_pos n hζ) _)) (by positivity)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **An intermediate center ball, dimension `n`.** Port of
`exists_intermediate_transport_center_ball`: a measurable `H_n`-center ball at `v` carrying
half of the microscopic probability, inside the P-star slice of radius `ζ ρ`, of macro mass
`≥ crDomTransportMassConstant n A F ζ · ρⁿ`. -/
theorem ClosedUnitRicciSource.crDom_exists_transport_center_ball
    (hn : 0 < Module.finrank ℝ E) (A F : ℝ) {ζ : ℝ} (hζ : ζ ∈ Ioc (0 : ℝ) 1)
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t ρ v : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hages : t - v ∈ Icc ((crDomTimeScale (Module.finrank ℝ E) ζ * ρ) ^ 2 / 2)
      ((crDomTimeScale (Module.finrank ℝ E) ζ * ρ) ^ 2))
    (q : X.data.M)
    (hpotential : kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F) :
    ∃ z : X.data.M,
      IsHnCenter X.data.S.base.metric X.kernel q t v z ∧
      MeasurableSet (riemannianBallOf (X.data.S.base.metric v) z
        (Real.sqrt (4 * (Hn (Module.finrank ℝ E) * (t - v))))) ∧
      riemannianBallOf (X.data.S.base.metric v) z
          (Real.sqrt (4 * (Hn (Module.finrank ℝ E) * (t - v)))) ⊆
        {x | (x, v) ∈ kernelParabolicNeighborhood X.isKernel (q, t)
          ⟨ζ * ρ, mul_nonneg hζ.1.le hρ.1.le⟩ ⟨(ζ * ρ) ^ 2, sq_nonneg _⟩
          ⟨(ζ * ρ) ^ 2, sq_nonneg _⟩} ∧
      ENNReal.ofReal (crDomTransportMassConstant (Module.finrank ℝ E) A F ζ *
          ρ ^ Module.finrank ℝ E) ≤
        conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint v
          (riemannianBallOf (X.data.S.base.metric v) z
            (Real.sqrt (4 * (Hn (Module.finrank ℝ E) * (t - v))))) := by
  let S := X.data.S
  let K := X.kernel
  let a := X.kernelStart
  let d := Module.finrank ℝ E
  let β := crDomTimeScale d ζ
  have hβ : 0 < β := crDomTimeScale_pos d hζ.1
  obtain ⟨hβζ, hβsmall, hβroot⟩ := crDomTimeScale_bounds d hζ
  change β < ζ at hβζ
  change β ≤ 1 / 100 at hβsmall
  change 3 * Real.sqrt (Hn d) * β < ζ at hβroot
  have hβρ : 0 < β * ρ := mul_pos hβ hρ.1
  have hβρsmall : β * ρ ≤ 1 / 100 := (mul_le_of_le_one_right hβ.le hρ.2).trans hβsmall
  change t - v ∈ Icc ((β * ρ) ^ 2 / 2) ((β * ρ) ^ 2) at hages
  have hd : 0 < t - v := (by positivity : 0 < (β * ρ) ^ 2 / 2).trans_le hages.1
  have hvt : v < t := sub_pos.mp hd
  have hsmall : t - v ≤ 1 / 10 := by
    nlinarith only [hages.2, hβρsmall, hβρ, mul_nonneg hβρ.le (sub_nonneg.mpr hβρsmall)]
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : a ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    dsimp only [a]
    linarith only [hh, hinv]
  have hav : a ≤ v := by linarith only [ha4, ht.1, hsmall]
  have hat : a ≤ t := hav.trans hvt.le
  have htb : t ≤ X.time := by rw [htime]; linarith only [ht.2]
  have hvb : v ≤ X.time := hvt.le.trans htb
  have hflow : Ioo a X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hSR : ∀ r ∈ Ioo a X.time, ∀ (x : X.data.M) (w : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (S.base.metric r) x w w ≤
        deriv (fun s => (S.base.metric s).inner x w w) r := by
    intro r hr x w
    have hh := (metricDerivAt S X.data.isSolution ⟨r, hflow hr⟩ x w w).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨z, hz⟩ := X.isKernel.exists_isHnCenter hg hSR hav hvt.le htb q
  let B := riemannianBallOf (S.base.metric v) z (Real.sqrt (4 * (Hn d * (t - v))))
  have hB : MeasurableSet B := by
    let : PseudoMetricSpace X.data.M := (S.base.metric v).toPseudoMetricSpace
    let : MetricSpace X.data.M := MetricSpace.ofT0PseudoMetricSpace X.data.M
    have he : B = Metric.ball z (Real.sqrt (4 * (Hn d * (t - v)))) := by
      ext y
      change edist z y < ENNReal.ofReal _ ↔ dist y z < _
      rw [edist_lt_ofReal, dist_comm]
    rw [he]
    exact measurableSet_ball
  let _ := X.isKernel.isProbabilityMeasure_conjugate hav hvt.le htb q
  have hhalfReal : (1 / 2 : ℝ) ≤ (conjugateKernelMeasure S.base.metric K t q v).real B := by
    have hh := hz.one_sub_inv_le_ball X.isKernel hav hvt htb (by norm_num : (0 : ℝ) < 4)
    exact (by norm_num : (1 / 2 : ℝ) ≤ 1 - (4 : ℝ)⁻¹).trans hh
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ conjugateKernelMeasure S.base.metric K t q v B := by
    have hh := ENNReal.ofReal_le_ofReal hhalfReal
    change ENNReal.ofReal (1 / 2 : ℝ) ≤
      ENNReal.ofReal (((conjugateKernelMeasure S.base.metric K t q v) B).toReal) at hh
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using hh
  have hR : 0 < ζ * ρ := mul_pos hζ.1 hρ.1
  have hR1 : ζ * ρ ≤ 1 := (mul_le_of_le_one_right hζ.1.le hρ.2).trans hζ.2
  have hβR : β * ρ < ζ * ρ := mul_lt_mul_of_pos_right hβζ hρ.1
  have href : t - (ζ * ρ) ^ 2 ≤ v := by
    nlinarith only [hages.2, mul_pos (sub_pos.mpr hβR) (add_pos hR hβρ)]
  have haref : a ≤ t - (ζ * ρ) ^ 2 := by
    nlinarith only [ha4, ht.1,
      mul_nonneg (sub_nonneg.mpr hR1) (add_nonneg (by norm_num : (0 : ℝ) ≤ 1) hR.le)]
  have hroot : Real.sqrt (Hn d * (t - v)) ≤ Real.sqrt (Hn d) * (β * ρ) := by
    calc
      _ ≤ Real.sqrt (Hn d * (β * ρ) ^ 2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hages.2 (Hn_pos d).le)
      _ = _ := by rw [Real.sqrt_mul (Hn_pos d).le, Real.sqrt_sq hβρ.le]
  have hballroot' : Real.sqrt (4 * (Hn d * (t - v))) = 2 * Real.sqrt (Hn d * (t - v)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hsub : B ⊆ {x | (x, v) ∈ kernelParabolicNeighborhood X.isKernel (q, t)
      ⟨ζ * ρ, mul_nonneg hζ.1.le hρ.1.le⟩ ⟨(ζ * ρ) ^ 2, sq_nonneg _⟩
      ⟨(ζ * ρ) ^ 2, sq_nonneg _⟩} := by
    intro x hx
    let p : SlabPoint X.data.M a X.time := (q, ⟨t, hat, htb⟩)
    let w : Icc a X.time := ⟨v, hav, hvb⟩
    have hzx : (riemannianEDistOf (S.base.metric v) z x).toReal <
        2 * Real.sqrt (Hn d * (t - v)) := by
      let : PseudoMetricSpace X.data.M := (S.base.metric v).toPseudoMetricSpace
      change edist z x < ENNReal.ofReal _ at hx
      change dist z x < _
      rw [← hballroot']
      exact edist_lt_ofReal.mp hx
    have hcenter := distanceAt_le_center_dist_add X.isKernel p (x, w) hav hvt.le le_rfl
      hz (isHnCenter_self S.base.metric K x v)
    simp only [p, w, sub_self, mul_zero, Real.sqrt_zero, add_zero] at hcenter
    have hnow : distanceAt S.base.metric K X.isKernel p (x, w) hav hvt.le le_rfl < ζ * ρ := by
      have hscaled := mul_lt_mul_of_pos_right hβroot hρ.1
      nlinarith only [hcenter, hzx, hroot, hscaled]
    have hcontract := distanceAt_mono S.base.metric K X.isKernel hg hSR p (x, w)
      haref href hvt.le le_rfl
    refine ⟨haref, htb, href, hvb, ?_, ?_⟩
    · linarith only [hvt, sq_nonneg (ζ * ρ)]
    · exact hcontract.trans_lt hnow
  have hmass := X.crDom_conjugate_mass_lower hn A F htime hδ ha hJ hN hstatic
    ht hvt hsmall q hpotential hB hhalf
  have hβρ2 : 0 ≤ β * ρ / 2 := by positivity
  have hageLow : (β * ρ / 2) ^ 2 ≤ t - v := by nlinarith only [hages.1, sq_nonneg (β * ρ)]
  have hagePow : (β * ρ / 2) ^ d ≤ (t - v) ^ ((d : ℝ) / 2) := by
    rw [← crDom_sq_rpow_half hβρ2 d]
    exact Real.rpow_le_rpow (sq_nonneg _) hageLow (by positivity)
  have hcoeff : crDomTransportMassConstant d A F ζ * ρ ^ d ≤
      crDomMassConstant d A F * (t - v) ^ ((d : ℝ) / 2) := by
    have hh := mul_le_mul_of_nonneg_left hagePow (crDomMassConstant_pos hn A F).le
    dsimp only [crDomTransportMassConstant]
    change crDomMassConstant d A F * β ^ d / 2 ^ d * ρ ^ d ≤ _
    convert hh using 1
    rw [div_pow, mul_pow]
    ring
  exact ⟨z, hz, hB, hsub, (ENNReal.ofReal_le_ofReal hcoeff).trans hmass⟩

end RicciFlow.Bamler.Structure
