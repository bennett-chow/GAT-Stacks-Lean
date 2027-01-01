/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSplitGradBoundGenProof
import RicciFlow.Bamler.Structure.CentredLimitRowKernelTransferProof

/-! # Child (a1-P-R), ReachBoundGen, proved; (a1-P) in dimension `n`, closed

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7127–7129 (`Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`); Bamler II,
arXiv:2008.09298v2, Definition 6.10. Target: `CentredLimitSplitReachBoundStatementGen E n`
(`CentredLimitSplitPointwiseGenSplit.lean:154`). Job J235.

## Classification of the `n = 4` proof

At `n = 4` the target is `centredLimitSplitReachBound_of_transfer`
(`CentredLimitSplitReachBoundProof.lean:235`) over the transfer `centredLimitRowKernelTransfer`
(`CentredLimitRowKernelTransferProof.lean:37`).

* The transfer reads `h` only through the rows `h.limitRow Y hent`; it is restated here for an
  arbitrary family of limit rows `Z` (`centredLimitRowKernelTransferRows`, the same proof from
  the generic `limitToRowKernelWasserstein_le`).
* Reused unchanged (generic): `centredLimitPointsConverge_time_eq_rb`,
  `wassersteinOnePrimal_kernel_le_edist`, `limitToRowKernelWasserstein_le`.
* Ported (dictionary `h.limitRow ↦ h.pastLimitRow`, `limitRow_shiftStart ↦
  pastLimitRow_shiftStart`, `inv_ge ↦ pastInvGe`, `(zᵢ).time ↦ sᵢ`, `Fin 2 ↦ Fin (n - 2)`):
  the slab identity `slab_wasserstein_eq_rb` is the proved Gen
  `CentredSplitRowsGen.pastRowSlab_wassersteinOnePrimal_eq` (J205), and the `P*` coordinate
  bound `abs_centredCoord_le_pstarHalf` is the proved Gen `abs_centredCoord_le_winHEGen` (J194)
  at the backward window `W = 1/2`.

No open child. Corollaries: (a1-P) `centredLimitSplitPointwiseGen` unconditional, and the fiber
survival (a) over (a3) FiberTubeGen alone.

No binder is `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, all-`φ` or all-`Δ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The limit-to-row `W₁` transfer for any family of limit rows** (the proof of
`centredLimitRowKernelTransfer`, `CentredLimitRowKernelTransferProof.lean:37`, which reads the
rows only as limit rows). If row points `x j`, `x' j` (shifted time `s`) converge within `C`
along `κ` to `q`, `q'`, whose limit kernels are `W₁`-within `d` at every earlier time, then for
`u < s` and `ε > 0`, eventually the slab kernels at the shifted time `u` of the slab points over
`x j`, `x' j` are `W₁`-within `d + ε`. -/
theorem centredLimitRowKernelTransferRows [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (hlim : IsLimitRowSlabLimit Z φ R C) (κ : ℕ → ℕ) (s u : ℝ)
    (x x' : ∀ j, (Z (φ (κ j))).M) (q q' : R.flow.SpaceTime)
    (hx : CentredLimitPointsConverge C κ (fun _ => s) x q)
    (hx' : CentredLimitPointsConverge C κ (fun _ => s) x' q') (d : ℝ≥0∞)
    (hd : ∀ (τ : R.times) (h₁ : τ < q.time) (h₂ : τ < q'.time),
      wassersteinOnePrimal (R.flow.kernelProbability τ q.time h₁.le q.point)
        (R.flow.kernelProbability τ q'.time h₂.le q'.point) ≤ d)
    (hus : u < s) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (a a' : (Z (φ (κ j))).slabPair.flow.SpaceTime),
      (a.time : ℝ) = s → Subtype.val a.point = x j →
      (a'.time : ℝ) = s → Subtype.val a'.point = x' j →
      ∀ (v : (Z (φ (κ j))).slabPair.times) (h₁ : v ≤ a.time) (h₂ : v ≤ a'.time),
        (v : ℝ) = u →
        wassersteinOnePrimal ((Z (φ (κ j))).slabPair.flow.kernelProbability v a.time h₁ a.point)
          ((Z (φ (κ j))).slabPair.flow.kernelProbability v a'.time h₂ a'.point) ≤ d + ε := by
  have hqt := centredLimitPointsConverge_time_eq_rb hx
  have hqt' := centredLimitPointsConverge_time_eq_rb hx'
  obtain ⟨xs, hxs, hxc⟩ := hx
  obtain ⟨xs', hxs', hxc'⟩ := hx'
  have hsR : s ∈ R.times := hqt ▸ q.time.2
  have hs0 : s ≤ 0 := by
    rw [hlim.2.1] at hsR
    exact hsR
  have hmem : ∀ t : ℝ, t ≤ s → t ∈ R.times := fun t ht => by
    rw [hlim.2.1]
    exact mem_Iic.2 (ht.trans hs0)
  have hord : (limitRowFamily Z φ R (none.map κ)).times.OrdConnected := by
    rw [show (limitRowFamily Z φ R (none.map κ)).times = Iic 0 from hlim.2.1]
    exact ordConnected_Iic
  let s₀ : R.times := ⟨(2 * u + s) / 3, hmem _ (by linarith)⟩
  let r : R.times := ⟨(u + 2 * s) / 3, hmem _ (by linarith)⟩
  have hra : r < q.time := by
    change (u + 2 * s) / 3 < (q.time : ℝ)
    rw [hqt]
    linarith
  have hrb : r < q'.time := by
    change (u + 2 * s) / 3 < (q'.time : ℝ)
    rw [hqt']
    linarith
  have hsr : s₀ < r := by
    change (2 * u + s) / 3 < (u + 2 * s) / 3
    linarith
  have hev := limitToRowKernelWasserstein_le.{u, u} (C.reindex (Option.map κ))
    (fun t => hlim.2.2.2.2.2.1 t) (fun t => hlim.2.2.2.2.2.2.1 t) hord R.subset q q' xs xs'
    hxc hxc' s₀ r hra hrb hsr d ε hε (hd r hra hrb)
  filter_upwards [hev] with j hj
  intro a a' hat hap hat' hap' v h₁ h₂ hvu
  have key : ∀ b b' : (Z (φ (κ j))).slabPair.flow.SpaceTime,
      (b.time : ℝ) = b'.time → Subtype.val b.point = Subtype.val b'.point → b = b' := by
    rintro ⟨tb, pb⟩ ⟨tb', pb'⟩ ht hp
    obtain rfl : tb = tb' := Subtype.ext ht
    obtain rfl : pb = pb' := Subtype.ext hp
    rfl
  obtain rfl : a = xs j := key _ _ (hat.trans (hxs j).1.symm) (hap.trans (hxs j).2.symm)
  obtain rfl : a' = xs' j := key _ _ (hat'.trans (hxs' j).1.symm) (hap'.trans (hxs' j).2.symm)
  refine hj v ?_ h₁ h₂
  change (v : ℝ) ≤ (2 * u + s) / 3
  rw [hvu]
  linarith

/-- **(a1-P-R) ReachBoundGen, proved** (port of `centredLimitSplitReachBound_of_transfer`,
`CentredLimitSplitReachBoundProof.lean:235`). The limits `x` and `c₀(q₀, -1/2)` have time
`-1/2`, so their limit kernels are `W₁`-within their slice distance `d` at earlier times; the
transfer at the shifted time `-1` and the slab identity put `(r j, sⱼ)` in
`P*(pⱼ, sⱼ; d + 2, 1/2, 1/2)` of the supplied kernel; `abs_centredCoord_le_winHEGen` at `W = 1/2`
bounds the coordinates once `δ` is small. -/
theorem centredLimitSplitReachBoundGen {n : ℕ} :
    CentredLimitSplitReachBoundStatementGen.{u} E n := by
  intro _ _ _ A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ _ _ hconv x r hr
  generalize c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) = c at hconv
  have hct := centredLimitPointsConverge_time_eq_rb hconv
  have hxt := centredLimitPointsConverge_time_eq_rb hr
  obtain ⟨tc, pc⟩ := c
  obtain ⟨tx, px⟩ := x
  obtain rfl : tc = tx := Subtype.ext (hct.trans hxt.symm)
  have hev := centredLimitRowKernelTransferRows (h.pastLimitRow Y hent) φ R C hlim κ (-1 / 2)
    (-1) (fun j => p (φ (κ j))) r ⟨tc, pc⟩ ⟨tc, px⟩ hconv hr (edist pc px)
    (fun τ h₁ _ => R.flow.wassersteinOnePrimal_kernel_le_edist τ tc h₁.le pc px)
    (by norm_num) 1 one_pos
  obtain ⟨ps, hps, -⟩ := hconv
  obtain ⟨rs, hrs, -⟩ := hr
  have hd : edist pc px ≠ ⊤ := edist_ne_top _ _
  set Λ : ℝ≥0 := ⟨(edist pc px).toReal + 2, by positivity⟩ with hΛ
  have hΛr : (Λ : ℝ) = (edist pc px).toReal + 2 := rfl
  have hδφ : Tendsto (fun j => δ (φ (κ j))) atTop (𝓝 0) :=
    h.tol_tendsto.comp (hlim.1.comp hκ).tendsto_atTop
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  have e2 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hc : 0 < 1 / (2 * (4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2) *
      (((1 / 2 : ℝ≥0) : ℝ) + 1) + ((1 / 2 : ℝ≥0) : ℝ) + 2)) := by
    have : 0 ≤ pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ 4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2) *
        (((1 / 2 : ℝ≥0) : ℝ) + 1) := by positivity
    rw [e2] at h2 ⊢
    exact div_pos one_pos (by linarith)
  refine ⟨winHEConstant (Module.finrank ℝ E) A (1 / 2) * (1 + Λ), ?_⟩
  filter_upwards [hev, (tendsto_order.1 hδφ).2 _ hc] with j hn hdn a
  have hinv := (inv_lt_inv₀ hc (h.tol_pos (φ (κ j)))).2 hdn
  rw [one_div, inv_inv] at hinv
  have hks := h.kernel_start (φ (κ j))
  have htm := h.pole_after (φ (κ j))
  have hig := h.pastInvGe (φ (κ j))
  have hss : splittingStart (s (φ (κ j))) (δ (φ (κ j))) 1 =
      s (φ (κ j)) - (δ (φ (κ j)))⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hbase : (X (φ (κ j))).kernelStart ≤ s (φ (κ j)) - ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [e2]; linarith
  have hxb : s (φ (κ j)) ≤ (X (φ (κ j))).time := by linarith
  have hy : s (φ (κ j)) - ((1 / 2 : ℝ≥0) : ℝ) ≤ s (φ (κ j)) := by
    rw [e2]; linarith
  -- the slab time `-1`
  have hvS : (h.pastLimitRow Y hent (φ (κ j))).shiftStart ≤ -1 := by
    rw [h.pastLimitRow_shiftStart]; linarith
  let v : (h.pastLimitRow Y hent (φ (κ j))).slabPair.times :=
    ⟨-1, show (-1 : ℝ) ∈ Icc (h.pastLimitRow Y hent (φ (κ j))).shiftStart 0 from
      ⟨hvS, by norm_num⟩⟩
  have hvp : (v : ℝ) < (ps j).time := by
    change (-1 : ℝ) < ((ps j).time : ℝ)
    rw [(hps j).1]; norm_num
  have hvr : (v : ℝ) < (rs j).time := by
    change (-1 : ℝ) < ((rs j).time : ℝ)
    rw [(hrs j).1]; norm_num
  have hv₁ : v ≤ (ps j).time := Subtype.coe_le_coe.1 hvp.le
  have hv₂ : v ≤ (rs j).time := Subtype.coe_le_coe.1 hvr.le
  have hW := hn (ps j) (rs j) (hps j).1 (hps j).2 (hrs j).1 (hrs j).2 v hv₁ hv₂ rfl
  have hsv : s (φ (κ j)) - ((1 / 2 : ℝ≥0) : ℝ) = (h.pastLimitRow Y hent (φ (κ j))).T + v := by
    rw [e2]; change _ = s (φ (κ j)) + 1 / 2 + (-1 : ℝ); ring
  have hpt : s (φ (κ j)) = (h.pastLimitRow Y hent (φ (κ j))).T + (ps j).time := by
    change _ = s (φ (κ j)) + 1 / 2 + ((ps j).time : ℝ)
    rw [(hps j).1]; ring
  have hrt : s (φ (κ j)) = (h.pastLimitRow Y hent (φ (κ j))).T + (rs j).time := by
    change _ = s (φ (κ j)) + 1 / 2 + ((rs j).time : ℝ)
    rw [(hrs j).1]; ring
  rw [h.pastRowSlab_wassersteinOnePrimal_eq Y hent (φ (κ j)) v (ps j) (rs j) hvp hvr hv₁ hv₂
    (p (φ (κ j))) (r j) (hps j).2 (hrs j).2 _ _ _ hsv hpt hrt hbase hy hxb hy hxb] at hW
  have hmem : (r j, s (φ (κ j))) ∈ kernelParabolicNeighborhood (X (φ (κ j))).isKernel
      (p (φ (κ j)), s (φ (κ j))) Λ (1 / 2) (1 / 2) := by
    refine ⟨hbase, hxb, hy, hxb, le_add_of_nonneg_right (NNReal.coe_nonneg _), ?_⟩
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hd, ENNReal.one_ne_top⟩) hW
    rw [ENNReal.toReal_add hd ENNReal.one_ne_top, ENNReal.toReal_one] at hle
    rw [hΛr]
    exact lt_of_le_of_lt hle (by linarith)
  exact (X (φ (κ j))).abs_centredCoord_le_winHEGen (h.tol_pos _) (h.tol_le _) hinv.le
    (h.regular _) (h.kernel_start _) (h.pole_after _) (h.smooth _) (h.heat _)
    (h.entropy_lower _) (h.split _) a hmem

/-! ## Corollaries -/

/-- **(a1-P) in dimension `n`, unconditional.** -/
theorem centredLimitSplitPointwiseGen {n : ℕ} : CentredLimitSplitPointwiseStatementGen.{u} E n :=
  centredLimitSplitPointwiseGen_of_reachBound centredLimitSplitReachBoundGen

/-- **The fiber survival (a) in dimension `n` over (a3) FiberTubeGen alone.** -/
theorem centredLimitFiberSurvivalGen_of_tube {n : ℕ}
    (htube : CentredLimitFiberTubeSurvivalStatementGen.{u} E n) :
    CentredLimitFiberSurvivalStatementGen.{u} E n :=
  centredLimitFiberSurvivalGen_of_reachBound_tube centredLimitSplitReachBoundGen htube

end RicciFlow.Bamler.Structure
