/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.IntermediateConjugateMass
import RicciFlow.Bamler.Transport.CenterEnclosure
import RicciFlow.Bamler.Variance.CenterBallConcentration
import RicciFlow.Analysis.Heat.Evolving.ParabolicNeighborhood

/-! # Actual intermediate transport-slice mass in dimension four

The constants precede the row and its microscopic scale. An actual H4-center
ball captures at least half of the microscopic probability. Backward transport
contraction places that ball in the original kernel's P-star slice. The
intermediate conjugate-mass theorem then supplies its original macroscopic
mass. This is the mass input of Bamler III, arXiv:2009.03243v2,
`Cl_splitting_x_pp`, part (e); no containment or mass comparison is assumed.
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

/-- A fixed, deliberately small fraction of the outer transport radius. -/
def intermediateTransportTimeScale (ζ : ℝ) : ℝ := ζ / (100 * (Hn 4 + 1))

theorem intermediateTransportTimeScale_pos {ζ : ℝ} (hζ : 0 < ζ) :
    0 < intermediateTransportTimeScale ζ := by
  have hH := Hn_pos 4
  exact div_pos hζ (by positivity : 0 < 100 * (Hn 4 + 1))

private theorem intermediateTransportTimeScale_bounds {ζ : ℝ}
    (hζ : ζ ∈ Ioc (0 : ℝ) 1) :
    intermediateTransportTimeScale ζ < ζ ∧
      intermediateTransportTimeScale ζ ≤ 1 / 100 ∧
      3 * Real.sqrt (Hn 4) * intermediateTransportTimeScale ζ < ζ := by
  have hH := Hn_pos 4
  have hs : Real.sqrt (Hn 4) ≤ Hn 4 + 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith only [hH, sq_nonneg (Hn 4)]
  have hden : 0 < 100 * (Hn 4 + 1) := by positivity
  unfold intermediateTransportTimeScale
  refine ⟨?_, ?_, ?_⟩
  · apply (div_lt_iff₀ hden).mpr
    nlinarith only [hζ.1, mul_pos hζ.1 hH]
  · apply (div_le_iff₀ hden).mpr
    nlinarith only [hζ.2, hH]
  · have hroot := mul_le_mul_of_nonneg_right hs
      (div_nonneg hζ.1.le hden.le)
    have hcancel : (Hn 4 + 1) * (ζ / (100 * (Hn 4 + 1))) = ζ / 100 := by
      field_simp
    rw [hcancel] at hroot
    nlinarith only [hroot, hζ.1]

/-- The four-dimensional lower mass coefficient for the actual P-star slice. -/
def intermediateTransportMassConstant (A F ζ : ℝ) : ℝ :=
  intermediateConjugateMassConstant A F * intermediateTransportTimeScale ζ ^ 4 / 4

theorem intermediateTransportMassConstant_pos (A F : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    0 < intermediateTransportMassConstant A F ζ :=
  div_pos (mul_pos (intermediateConjugateMassConstant_pos A F)
    (pow_pos (intermediateTransportTimeScale_pos hζ) _)) (by norm_num)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- A genuine measurable center ball in the original P-star slice, carrying
both half of the microscopic probability and a fixed positive macroscopic
mass. All geometry and both measures belong to the original closed row. -/
theorem ClosedUnitRicciSource.exists_intermediate_transport_center_ball
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) {ζ : ℝ} (hζ : ζ ∈ Ioc (0 : ℝ) 1)
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t ρ v : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hages : t - v ∈ Icc ((intermediateTransportTimeScale ζ * ρ) ^ 2 / 2)
      ((intermediateTransportTimeScale ζ * ρ) ^ 2))
    (q : X.data.M)
    (hpotential : kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F) :
    ∃ z : X.data.M,
      IsHnCenter X.data.S.base.metric X.kernel q t v z ∧
      MeasurableSet (riemannianBallOf (X.data.S.base.metric v) z
        (Real.sqrt (4 * (Hn 4 * (t - v))))) ∧
      (1 / 2 : ℝ≥0∞) ≤ conjugateKernelMeasure X.data.S.base.metric X.kernel t q v
        (riemannianBallOf (X.data.S.base.metric v) z (Real.sqrt (4 * (Hn 4 * (t - v))))) ∧
      riemannianBallOf (X.data.S.base.metric v) z (Real.sqrt (4 * (Hn 4 * (t - v)))) ⊆
        {x | (x, v) ∈ kernelParabolicNeighborhood X.isKernel (q, t)
          ⟨ζ * ρ, mul_nonneg hζ.1.le hρ.1.le⟩ ⟨(ζ * ρ) ^ 2, sq_nonneg _⟩
          ⟨(ζ * ρ) ^ 2, sq_nonneg _⟩} ∧
      ENNReal.ofReal (intermediateTransportMassConstant A F ζ * ρ ^ 4) ≤
        conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint v
          (riemannianBallOf (X.data.S.base.metric v) z (Real.sqrt (4 * (Hn 4 * (t - v))))) := by
  let S := X.data.S
  let K := X.kernel
  let a := X.kernelStart
  let β := intermediateTransportTimeScale ζ
  have hβ : 0 < β := intermediateTransportTimeScale_pos hζ.1
  obtain ⟨hβζ, hβsmall, hβroot⟩ := intermediateTransportTimeScale_bounds hζ
  change β < ζ at hβζ
  change β ≤ 1 / 100 at hβsmall
  change 3 * Real.sqrt (Hn 4) * β < ζ at hβroot
  have hβρ : 0 < β * ρ := mul_pos hβ hρ.1
  have hβρsmall : β * ρ ≤ 1 / 100 := by
    exact (mul_le_of_le_one_right hβ.le hρ.2).trans hβsmall
  change t - v ∈ Icc ((β * ρ) ^ 2 / 2) ((β * ρ) ^ 2) at hages
  have hd : 0 < t - v := (by positivity : 0 < (β * ρ) ^ 2 / 2).trans_le hages.1
  have hvt : v < t := sub_pos.mp hd
  have hsmall : t - v ≤ 1 / 10 := by
    nlinarith only [hages.2, hβρsmall, hβρ,
      mul_nonneg hβρ.le (sub_nonneg.mpr hβρsmall)]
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
  have hn : 0 < Module.finrank ℝ E := by omega
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨z, hz⟩ := X.isKernel.exists_isHnCenter hg hSR hav hvt.le htb q
  let B := riemannianBallOf (S.base.metric v) z (Real.sqrt (4 * (Hn 4 * (t - v))))
  have hB : MeasurableSet B := by
    let : PseudoMetricSpace X.data.M := (S.base.metric v).toPseudoMetricSpace
    let : MetricSpace X.data.M := MetricSpace.ofT0PseudoMetricSpace X.data.M
    have he : B = Metric.ball z (Real.sqrt (4 * (Hn 4 * (t - v)))) := by
      ext y
      change edist z y < ENNReal.ofReal _ ↔ dist y z < _
      rw [edist_lt_ofReal, dist_comm]
    rw [he]
    exact measurableSet_ball
  let _ := X.isKernel.isProbabilityMeasure_conjugate hav hvt.le htb q
  have hhalfReal : (1 / 2 : ℝ) ≤ (conjugateKernelMeasure S.base.metric K t q v).real B := by
    have hh := hz.one_sub_inv_le_ball X.isKernel hav hvt htb (by norm_num : (0 : ℝ) < 4)
    simp only [hdim] at hh
    exact (by norm_num : (1 / 2 : ℝ) ≤ 1 - (4 : ℝ)⁻¹).trans hh
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ conjugateKernelMeasure S.base.metric K t q v B := by
    have hh := ENNReal.ofReal_le_ofReal hhalfReal
    change ENNReal.ofReal (1 / 2 : ℝ) ≤
      ENNReal.ofReal (((conjugateKernelMeasure S.base.metric K t q v) B).toReal) at hh
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using hh
  have hR : 0 < ζ * ρ := mul_pos hζ.1 hρ.1
  have hR1 : ζ * ρ ≤ 1 := by
    exact (mul_le_of_le_one_right hζ.1.le hρ.2).trans hζ.2
  have hβR : β * ρ < ζ * ρ := mul_lt_mul_of_pos_right hβζ hρ.1
  have href : t - (ζ * ρ) ^ 2 ≤ v := by
    nlinarith only [hages.2, mul_pos (sub_pos.mpr hβR) (add_pos hR hβρ)]
  have haref : a ≤ t - (ζ * ρ) ^ 2 := by
    nlinarith only [ha4, ht.1,
      mul_nonneg (sub_nonneg.mpr hR1) (add_nonneg (by norm_num : (0 : ℝ) ≤ 1) hR.le)]
  have hroot : Real.sqrt (Hn 4 * (t - v)) ≤ Real.sqrt (Hn 4) * (β * ρ) := by
    calc
      _ ≤ Real.sqrt (Hn 4 * (β * ρ) ^ 2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hages.2 (Hn_pos 4).le)
      _ = _ := by rw [Real.sqrt_mul (Hn_pos 4).le, Real.sqrt_sq hβρ.le]
  have hballroot' : Real.sqrt (4 * (Hn 4 * (t - v))) =
      2 * Real.sqrt (Hn 4 * (t - v)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hsub : B ⊆ {x | (x, v) ∈ kernelParabolicNeighborhood X.isKernel (q, t)
      ⟨ζ * ρ, mul_nonneg hζ.1.le hρ.1.le⟩ ⟨(ζ * ρ) ^ 2, sq_nonneg _⟩
      ⟨(ζ * ρ) ^ 2, sq_nonneg _⟩} := by
    intro x hx
    let p : SlabPoint X.data.M a X.time := (q, ⟨t, hat, htb⟩)
    let u : Icc a X.time := ⟨v, hav, hvb⟩
    have hzx : (riemannianEDistOf (S.base.metric v) z x).toReal <
        2 * Real.sqrt (Hn 4 * (t - v)) := by
      let : PseudoMetricSpace X.data.M := (S.base.metric v).toPseudoMetricSpace
      change edist z x < ENNReal.ofReal _ at hx
      change dist z x < _
      rw [← hballroot']
      exact edist_lt_ofReal.mp hx
    have hcenter := distanceAt_le_center_dist_add X.isKernel p (x, u) hav hvt.le le_rfl
      hz (isHnCenter_self S.base.metric K x v)
    simp only [p, u, sub_self, mul_zero, Real.sqrt_zero, add_zero, hdim] at hcenter
    have hnow : distanceAt S.base.metric K X.isKernel p (x, u) hav hvt.le le_rfl < ζ * ρ := by
      have hscaled := mul_lt_mul_of_pos_right hβroot hρ.1
      nlinarith only [hcenter, hzx, hroot, hscaled]
    have hcontract := distanceAt_mono S.base.metric K X.isKernel hg hSR p (x, u)
      haref href hvt.le le_rfl
    refine ⟨haref, htb, href, hvb, ?_, ?_⟩
    · linarith only [hvt, sq_nonneg (ζ * ρ)]
    · exact hcontract.trans_lt hnow
  have hmass := X.intermediate_conjugate_mass_lower hdim A F htime hδ ha hJ hN hstatic
    ht hvt hsmall q hpotential hB hhalf
  have hageSquared : (β * ρ) ^ 4 / 4 ≤ (t - v) ^ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hages.1)
      (add_nonneg hd.le (by positivity : 0 ≤ (β * ρ) ^ 2 / 2))
    nlinarith only [hh]
  have hcoeff : intermediateTransportMassConstant A F ζ * ρ ^ 4 ≤
      intermediateConjugateMassConstant A F * (t - v) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hageSquared
      (intermediateConjugateMassConstant_pos A F).le
    dsimp only [intermediateTransportMassConstant]
    change intermediateConjugateMassConstant A F * β ^ 4 / 4 * ρ ^ 4 ≤ _
    convert hh using 1; ring
  have hmassBand := (ENNReal.ofReal_le_ofReal hcoeff).trans hmass
  exact ⟨z, hz, hB, hhalf, hsub, hmassBand⟩

/-- Uniform positive macroscopic mass on the actual original P-star slice.
The fixed time fraction and coefficient depend only on the outer fraction,
entropy budget and potential cutoff, and precede the row and its radius. -/
theorem ClosedUnitRicciSource.intermediate_transport_slice_mass_lower
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) {ζ : ℝ} (hζ : ζ ∈ Ioc (0 : ℝ) 1)
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t ρ v : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hages : t - v ∈ Icc ((intermediateTransportTimeScale ζ * ρ) ^ 2 / 2)
      ((intermediateTransportTimeScale ζ * ρ) ^ 2))
    (q : X.data.M)
    (hpotential : kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F) :
    ENNReal.ofReal (intermediateTransportMassConstant A F ζ * ρ ^ 4) ≤
      conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint
        v
        {x | (x, v) ∈
          kernelParabolicNeighborhood X.isKernel (q, t)
            ⟨ζ * ρ, mul_nonneg hζ.1.le hρ.1.le⟩ ⟨(ζ * ρ) ^ 2, sq_nonneg _⟩
            ⟨(ζ * ρ) ^ 2, sq_nonneg _⟩} := by
  obtain ⟨z, _, _, _, hsub, hmass⟩ := X.exists_intermediate_transport_center_ball
    hdim A F hζ htime hδ ha hJ hN hstatic ht hρ hages q hpotential
  exact hmass.trans (measure_mono hsub)

end RicciFlow.Bamler.Structure
