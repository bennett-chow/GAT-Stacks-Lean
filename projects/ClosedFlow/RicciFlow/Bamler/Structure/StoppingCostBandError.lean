/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalPositiveStoppingRadius
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingStoppingCostWindows

/-! # A passing stopping test controls the physical-scale band heat error

On the original closed row, a passing normalized stopping test at the
outer radius `R = sqrt(Tlarge) r` bounds the heat-evolution discrepancy of
BOTH actual unregularized prefix lengths on the `η`-band at scale `r`,
evolved from the earlier time `t - Tlarge r²`. The original metric, kernel,
coordinates and pole are retained throughout.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology Matrix
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- A passing normalized stopping test at `R = sqrt(Tlarge) r` controls
the `η`-band heat errors of both original unregularized prefix lengths at
scale `r`, evolved from `t - Tlarge r²`. -/
theorem original_row_stopping_cost_band_heat_error_le
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (y : Fin 2 → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (q : X.data.M)
    {η Tlarge σ r : ℝ} (hη : η ∈ Ioc (0 : ℝ) 1) (hT : 2 * η⁻¹ ≤ Tlarge)
    (hσ : 0 < σ) (hσT : σ * Tlarge ≤ η) (hr : 0 < r)
    (hR : Real.sqrt Tlarge * r ≤ 1 / 10) (hTr : Tlarge * r ^ 2 ≤ 2) :
    let g := X.data.S.base.metric
    let ν := fun v => conjugateKernelMeasure g X.kernel t q v
    let R := Real.sqrt Tlarge * r
    let U1 := regularizedGradientLength g (y 0) 0
    let U2 := regularizedOrderedTwoJacobian g y 0
    let M1 := fun r : ℝ => ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x, U1 v x ∂ν v
    let M2 := fun r : ℝ => ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x, U2 v x ∂ν v
    let s := t - Tlarge * r ^ 2
    let c := t - η⁻¹ * r ^ 2
    let d := t - η * r ^ 2
    let errorBand := fun U : ℝ → X.data.M → ℝ =>
      ∫ v in c..d, ∫ x, |U v x - kernelEvolution g X.kernel s (U s) v x| ∂ν v
    twoCoordinateStoppingCost g X.kernel y t q (t - R ^ 2) (t - σ * R ^ 2) ≤
        (σ / R ^ 2) * min (M1 R) (M2 R) →
      errorBand U1 ≤ (η⁻¹ - η) * r ^ 2 * (σ / R ^ 2) * M1 R ∧
      errorBand U2 ≤ (η⁻¹ - η) * r ^ 2 * (σ / R ^ 2) * M2 R ∧
      errorBand U1 ≤ (η⁻¹ - η) * r ^ 2 * ((σ / R ^ 2) * min (M1 R) (M2 R)) ∧
      errorBand U2 ≤ (η⁻¹ - η) * r ^ 2 * ((σ / R ^ 2) * min (M1 R) (M2 R)) := by
  intro g ν R U1 U2 M1 M2 s c d errorBand hpass
  have hδ512 : δ ≤ 1 / 512 := hδ.2
  let a := X.kernelStart
  let D := Icc (-4 : ℝ) (-1 / 2)
  have hK : IsEvolvingHeatKernel g a 0 X.kernel := by
    simpa only [g, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ512]
  have ha8 : a ≤ -8 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    change a ≤ _ at hh
    linarith only [hh, hinv]
  have hDtime : D ⊆ Icc a 0 := fun v hv =>
    ⟨by linarith only [ha8, hv.1], by linarith only [hv.2]⟩
  have hDsplit : D ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hv.1, hv.2, hinv, hδ512]
  have hys (i : Fin 2) := (hy.smooth i).mono (prod_mono hDsplit Subset.rfl)
  have hheat := fun (i : Fin 2) (v : ℝ) (hv : v ∈ D) (x : X.data.M) =>
    (hy.heat i v (hDsplit hv) x).mono hDsplit
  have hJD := hDtime.trans hJ'
  -- scale arithmetic
  have hη0 := hη.1
  have hηinv : 1 ≤ η⁻¹ := one_le_inv₀ hη0 |>.mpr hη.2
  have hηle : η ≤ η⁻¹ := hη.2.trans hηinv
  have hT0 : 0 ≤ Tlarge := by linarith only [hT, hηinv]
  have hR2 : R ^ 2 = Tlarge * r ^ 2 := by
    simp only [R, mul_pow, Real.sq_sqrt hT0]
  have hr2 : 0 < r ^ 2 := by positivity
  have hRsq : R ^ 2 ≤ 1 / 100 := by
    have h0 : 0 ≤ R := by positivity
    nlinarith only [hR, h0]
  have hTη : η < Tlarge := by linarith only [hT, hηinv, hηle]
  have hTηinv : η⁻¹ ≤ Tlarge := by linarith only [hT, hηinv]
  have hsd : s < d := by
    simp only [s, d]; nlinarith only [hTη, hr2]
  have hsc : s ≤ c := by
    simp only [s, c]; nlinarith only [hTηinv, hr2]
  have hcd : c ≤ d := by
    simp only [c, d]; nlinarith only [hηle, hr2]
  have hσR : σ * R ^ 2 ≤ η * r ^ 2 := by
    rw [hR2, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hσT hr2.le
  have hσR0 : 0 < σ * R ^ 2 := by
    rw [hR2]; exact mul_pos hσ (mul_pos (hη0.trans hTη) hr2)
  let e := t - σ * R ^ 2
  have hde : d ≤ e := by simp only [d, e]; linarith only [hσR]
  have het : e < t := by simp only [e]; linarith only [hσR0]
  have hs4 : -4 ≤ s := by simp only [s]; linarith only [ht.1, hTr]
  have he : e ≤ -1 / 2 := by simp only [e]; linarith only [ht.2, hσR0]
  have has : a ≤ s := by linarith only [ha8, hs4]
  have hsubE : Icc s e ⊆ D := Icc_subset_Icc hs4 he
  have hsubD : Icc s d ⊆ D := (Icc_subset_Icc le_rfl hde).trans hsubE
  have hband : D ⊆ Icc a 0 := hDtime
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have herr := X.data.isSolution.unregularized_prefix_semigroup_errors_le_stopping_cost
    y hJD hys hheat hK hg has hsd hsc hcd (hde.trans_lt het) ht0 hband hsubD q
  have hmono := X.data.isSolution.stopping_cost_mono_subwindow
    y hJD hys hheat hK hg has le_rfl hsd hde het ht0 hband hsubE q
  have hsR : s = t - R ^ 2 := by simp only [s, hR2]
  have hcost : twoCoordinateStoppingCost g X.kernel y t q s d ≤
      (σ / R ^ 2) * min (M1 R) (M2 R) := by
    have hh := hmono.trans (le_of_eq (by rw [hsR]))
    exact hh.trans hpass
  have hL : d - c = (η⁻¹ - η) * r ^ 2 := by simp only [c, d]; ring
  have hL0 : 0 ≤ d - c := sub_nonneg.mpr hcd
  have hmain : ∀ U, errorBand U ≤ (d - c) * twoCoordinateStoppingCost g X.kernel y t q s d →
      errorBand U ≤ (η⁻¹ - η) * r ^ 2 * ((σ / R ^ 2) * min (M1 R) (M2 R)) := by
    intro U hU
    rw [← hL]
    exact hU.trans (mul_le_mul_of_nonneg_left hcost hL0)
  have hk : 0 ≤ (η⁻¹ - η) * r ^ 2 * (σ / R ^ 2) := by
    rw [← hL]
    exact mul_nonneg hL0 (div_nonneg hσ.le (sq_nonneg R))
  have h1 := hmain U1 herr.1
  have h2 := hmain U2 herr.2
  refine ⟨?_, ?_, h1, h2⟩
  · rw [← mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hk)
  · rw [← mul_assoc] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hk)
end RicciFlow.Bamler.Structure
