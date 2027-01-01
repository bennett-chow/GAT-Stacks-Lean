/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedRadiusBoxTransfer
import RicciFlow.Bamler.Structure.PotentialSublevelEntropyGen
import RicciFlow.Bamler.Structure.StrongSplittingAffineReproduction

/-! # Own-scale coordinate control on the P-star ball, every dimension

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(own-scale case). The port of `centered_strong_coordinates_le_on_pstar_ball`
(`OriginalPstarCoordinateBox`) from `finrank ℝ E = 4`, `Fin 2` to `0 < finrank ℝ E`,
`Fin k`. The inputs are the dimension-free second-moment estimate and heat reproduction,
the dimension-`n` entropy on a potential sublevel
(`entropy_lower_on_potential_sublevel_gen`) pushed to small scales by entropy monotonicity,
and the dimension-`n` P-star L2 transfer (`integral_abs_le_pstar_box_l2_gen`).
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The dimension-`n` coordinate bound, fixed before the source, pole, radius and matrix. -/
def pstarCoordinateBoxConstantGen (n : ℕ) (A F : ℝ) : ℝ :=
  pstarBoxL2TransferConstantGen n (potentialSublevelEntropyBudgetGen n A F) *
    Real.sqrt (2 * pstarBoxLagGen n + 100)

theorem pstarCoordinateBoxConstantGen_nonneg (n : ℕ) (A F : ℝ) :
    0 ≤ pstarCoordinateBoxConstantGen n A F :=
  mul_nonneg (pstarBoxL2TransferConstantGen_pos _ _).le (Real.sqrt_nonneg _)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **Own-scale coordinate box, dimension `n`, `k` coordinates.** On the whole radius-five
P-star ball the strong transformed coordinates `B (y - y(q, t))` are bounded by `C R`. -/
theorem ClosedUnitRicciSource.centered_strong_coordinates_le_on_pstar_ball_gen
    (hn : 0 < Module.finrank ℝ E) (A F : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ η : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ) {k : ℕ}
    (y : Fin k → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (q : X.data.M)
    (hq : Real.exp (-F / 4) / 2 ≤ Real.exp
      (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4))
    {R : ℝ≥0} (hR : 0 < R)
    (hage : pstarBoxLagGen (Module.finrank ℝ E) * (R : ℝ) ^ 2 ≤ 1 / 10)
    (hη : 0 < η) (hηsmall : η ≤ 25 / (2 * pstarBoxLagGen (Module.finrank ℝ E)))
    (B : Matrix (Fin k) (Fin k) ℝ)
    (hadmit : X.kernelStart ≤ splittingStart t η (5 * (R : ℝ)))
    (hv : IsStrongSplittingMap X.data.S.base.metric X.kernel t η (5 * (R : ℝ)) q
      (fun i r z => ∑ j, B i j * (y j r z - y j t q)))
    {z : X.data.M × ℝ} (hz : z ∈ kernelParabolicBall X.isKernel (q, t) (5 * R))
    (i : Fin k) :
    |∑ j, B i j * (y j z.2 z.1 - y j t q)| ≤
      pstarCoordinateBoxConstantGen (Module.finrank ℝ E) A F * R := by
  let S := X.data.S
  let g := S.base.metric
  let a := X.kernelStart
  let L := pstarBoxLagGen (Module.finrank ℝ E)
  let s := t - L * (R : ℝ) ^ 2
  let ε := 25 / L
  let v := fun i r z => ∑ j, B i j * (y j r z - y j t q)
  let Y := potentialSublevelEntropyBudgetGen (Module.finrank ℝ E) A F
  have hL : 100 ≤ L := pstarBoxLagGen_ge _
  have hL0 : 0 < L := by linarith only [hL]
  have hRpos : 0 < (R : ℝ) := hR
  have hr : 0 < 5 * (R : ℝ) := by positivity
  have hR2 : 0 < (R : ℝ) ^ 2 := sq_pos_of_pos hRpos
  have hK : IsEvolvingHeatKernel g a 0 X.kernel := by
    simpa only [g, S, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha8 : a ≤ -8 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    change a ≤ _ at hh
    linarith only [hh, hinv]
  have hband (r : ℝ) (hr : r ∈ Icc (-3 : ℝ) (-1 / 2)) :
      r ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hr.1, hr.2, hinv, hδ.2]
  have hsband : s ∈ Icc (-3 : ℝ) (-1 / 2) := by
    dsimp only [s]
    constructor
    · linarith only [ht.1, hage]
    · have hm := mul_nonneg hL0.le hR2.le
      linarith only [ht.2, hm]
  have has : a ≤ s := by linarith only [ha8, hsband.1]
  have hscalar (x : X.data.M) : (-1 : ℝ) ≤ metricScalarAt (g s) x := by
    have hh := hstatic.scalar_lower s (by
      simpa only [htime] using hband s hsband) x
    simp only [one_pow, inv_one, mul_one] at hh
    exact (by linarith only [hδ.2] : (-1 : ℝ) ≤ -δ).trans hh
  -- Entropy at the reference time: the potential sublevel and scale monotonicity.
  have hNq' : -Y ≤ pointedNashEntropy g X.kernel s t q := by
    have hNu := ClosedUnitRicciSource.entropy_lower_on_potential_sublevel_gen
      hn A F X htime ⟨hδ.1, hδ.2.trans (by norm_num)⟩ ha hJ hN hstatic ht q hq
    have htT : t ≤ X.time := by rw [htime]; linarith only [ht.2]
    have hage0 : 0 < L * (R : ℝ) ^ 2 := mul_pos hL0 hR2
    have hmaxage : (1 / 10 : ℝ) ≤ t - X.kernelStart := by
      linarith only [ht.1, ha8]
    have hflow' : Ioo X.kernelStart t ⊆ X.domain.regular :=
      fun _ hs => hJ ⟨hs.1.le, hs.2.le.trans htT⟩
    have hcarrier' : Icc X.kernelStart t ⊆ X.domain.carrier :=
      fun _ hs => X.domain.regular_subset (hJ ⟨hs.1, hs.2.trans htT⟩)
    have hg' := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
    have hanti := pointedNashEntropy_antitoneOn_scale X.data.S X.data.isSolution X.isKernel
      hg' htT hflow' hcarrier' hn q
    exact hNu.trans (hanti ⟨hage0, hage.trans hmaxage⟩ ⟨by norm_num, hmaxage⟩ hage)
  have hε : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by norm_num) hL0, (div_lt_one hL0).mpr (by linarith only [hL])⟩
  have hηε : η ≤ ε / 2 := by
    dsimp only [ε]
    convert hηsmall using 1
    dsimp only [L]
    ring
  have hη1 : η ≤ 1 := hηε.trans (by linarith only [hε.2])
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have hμflow : Ioo (splittingStart t η (5 * (R : ℝ))) t ⊆ X.domain.regular :=
    fun r hr => hJ' ⟨hadmit.trans hr.1.le, hr.2.le.trans ht0⟩
  have hμcarrier : Icc (splittingStart t η (5 * (R : ℝ)))
      (splittingEnd t η (5 * (R : ℝ))) ⊆ X.domain.carrier := by
    intro r hr'
    apply hcarrier
    refine ⟨hadmit.trans hr'.1, hr'.2.trans ?_⟩
    have hh := (splitting_time_order (T := t) hη (by linarith only [hηε, hε.2] : η < 1) hr).2
    exact hh.le.trans ht0
  have hstart : splittingStart t ε (5 * (R : ℝ)) = s := by
    dsimp only [splittingStart, ε, s]
    field_simp [hL0.ne']
    ring
  have hstarget : s ∈ Icc (splittingStart t ε (5 * (R : ℝ)))
      (splittingEnd t ε (5 * (R : ℝ))) := by
    have hh := (splitting_time_order (T := t) hε.1 hε.2 hr).1
    rw [hstart] at hh
    exact ⟨hstart.le, hh.le⟩
  have hmoment := hv.second_moment_error_le_on_epsilon_band X.data.isSolution hK hg
    hadmit ht0 hμflow hμcarrier hη hε hηε hr hstarget i
  have hmoment' : (∫ x, v i s x ^ 2 ∂conjugateKernelMeasure g X.kernel t q s) ≤
      (2 * L + 100) * (R : ℝ) ^ 2 := by
    have hh := (abs_le.mp hmoment).2
    have hηmul := mul_le_mul_of_nonneg_right hη1
      (show 0 ≤ 100 * (R : ℝ) ^ 2 by positivity)
    change (∫ x, v i s x ^ 2 ∂conjugateKernelMeasure g X.kernel t q s) - 2 * (t - s) ≤ _ at hh
    dsimp only [s] at hh ⊢
    nlinarith only [hh, hηmul]
  have hztime := kernelParabolicNeighborhood_time_bounds X.isKernel hz
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow] at hztime
  have h25 : 25 * (R : ℝ) ^ 2 ≤ 1 / 10 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hL] : 25 ≤ L) hR2.le).trans hage
  have hzband : z.2 ∈ Icc (-3 : ℝ) (-1 / 2) := by
    constructor <;> nlinarith only [ht.1, ht.2, hztime.2.2.1, hztime.2.2.2.2, h25]
  have hsz : s < z.2 := by
    have hh := mul_pos (by linarith only [hL] : 0 < L - 25) hR2
    dsimp only [s]
    nlinarith only [hztime.2.2.1, hh]
  have hc (j : Fin k) : Continuous (y j s) :=
    continuousOn_univ.mp ((hy.smooth j).continuousOn.uncurry_left s (hband s hsband))
  have hvc : Continuous (v i s) := by
    dsimp only [v]
    fun_prop
  have htransfer := integral_abs_le_pstar_box_l2_gen hn Y X.data.S X.data.isSolution X.isKernel
    (X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ)
    (Ioo_subset_Icc_self.trans hJ) (hJ.trans X.domain.regular_subset)
    q hR has hage hscalar hNq' hz (v i s) hvc
  have hrepro := hy.centered_row_action_eq_integral hK
    (by simpa only [htime] using ha) (hband s hsband) (hband z.2 hzband)
    hsz (by linarith only [hzband.2] : z.2 ≤ 0) B (fun j => y j t q) i z.1
  have hC0 : 0 ≤ pstarBoxL2TransferConstantGen (Module.finrank ℝ E) Y :=
    (pstarBoxL2TransferConstantGen_pos _ _).le
  have hroot : Real.sqrt ((2 * L + 100) * (R : ℝ) ^ 2) =
      Real.sqrt (2 * L + 100) * R := by
    rw [Real.sqrt_mul (by linarith only [hL] : 0 ≤ 2 * L + 100), Real.sqrt_sq hRpos.le]
  calc
    _ = |∫ x, v i s x ∂conjugateKernelMeasure g X.kernel z.2 z.1 s| := congrArg abs hrepro
    _ ≤ ∫ x, |v i s x| ∂conjugateKernelMeasure g X.kernel z.2 z.1 s :=
      abs_integral_le_integral_abs
    _ ≤ pstarBoxL2TransferConstantGen (Module.finrank ℝ E) Y * Real.sqrt
        (∫ x, v i s x ^ 2 ∂conjugateKernelMeasure g X.kernel t q s) := htransfer
    _ ≤ pstarBoxL2TransferConstantGen (Module.finrank ℝ E) Y *
        Real.sqrt ((2 * L + 100) * (R : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmoment') hC0
    _ = pstarCoordinateBoxConstantGen (Module.finrank ℝ E) A F * R := by
      rw [hroot]
      dsimp only [pstarCoordinateBoxConstantGen, Y, L]
      ring

end RicciFlow.Bamler.Structure
