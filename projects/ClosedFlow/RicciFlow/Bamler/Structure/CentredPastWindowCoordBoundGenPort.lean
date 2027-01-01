/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastWindowLocalLimitGenPort
import RicciFlow.Bamler.Structure.CentredWindowRowPoleKernelBoundGenProof
import RicciFlow.Bamler.Structure.CentredPastWindowCoordBoundProof
import RicciFlow.Bamler.Structure.LimitRowSplittingCoordBoundGenProof
import RicciFlow.Bamler.Structure.CurvatureDecayGenSweep2

/-! # (B′-Gen) the space-time local bound of the centred coordinates, in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(TeX lines 6454–6488, proof 6476–6489) and `Lem_conv_P_star` (line 7129); Bamler II,
arXiv:2008.09298v2, Definition 6.10. Job J294.

`centredPastWindowCoordBoundGen'` proves the frozen (B′-Gen)
`CentredPastWindowCoordBoundStatementGen'` (`CentredPastWindowTiedLimitGenPort.lean:99`) as the
port of the proved `n = 4` `centredPastWindowCoordBound_spacetime`
(`CentredPastWindowCoordBoundProof.lean:544`):

1. (Limit side, unchanged.) `U` is the past kernel ball of `ν_{o; t(x) - 1}` (`o` the time-`0`
   point) of radius `Λ₁ > d_{W₁}(ν_{o; t(x) - 1}, ν_{x; t(x) - 1})`, cut to times `< -1/2`.
2. (Rows.) The poles converge within `C` (`cwb_poleConverges`, bare `LimitRow`);
   `limitToRowKernelWasserstein_le` and the Gen slab identity
   `CentredSplitRowsGen.pastRowSlab_wassersteinOnePrimal_eq` (J205) bound the supplied-kernel
   `W₁` at row time `sᵢ + 1/2 + t(x) - 2` by `Λ₁ + 1/2`.
3. (Half-unit pole shift.) `centredPoleShiftGen_window_le` (J194): from `(pᵢ, sᵢ + 1/2)` to
   `(pᵢ, sᵢ)` costs `≤ C₀(n)` at the base time `sᵢ - W`.
4. (HE control at the splitting pole `(pᵢ, sᵢ)`.) `abs_centredCoord_le_winHEGen` (J194, β-Gen,
   `Fin (n - 2)` coordinates) on `P*(pᵢ, sᵢ; Λ, W, 1/2)`, `W = 3/2 - t(x)`,
   `Λ = |C₀| + Λ₁ + 2`.

Port dictionary: `h.limitRow ↦ h.pastLimitRow Y hent`, `(z i).time ↦ s i`,
`centredPoleCoords ↦ centredPoleCoordsGen`, `cwb_poleShift_le ↦ centredPoleShiftGen_window_le`,
`abs_centredCoord_le_cwbWindow ↦ abs_centredCoord_le_winHEGen`,
`centredRowSlab_wassersteinOnePrimal_eq ↦ pastRowSlab_wassersteinOnePrimal_eq`, fields
`pos, le, kernelStart, time, radius, entropy, tendsto ↦ tol_pos, tol_le, kernel_start,
pole_after, centre_radius, entropy_lower, tol_tendsto`. `n = 2`: `Fin 0`, the bound is vacuous
but the same proof runs.

Corollaries: (W-Gen) `centredPastWindowTiedLimitGen` (`CentredPastWindowTiedLimitStatementGen`)
unconditionally, and (α2a′-Gen) without the binder (W-Gen) over hComp + (a′-Gen) +
(b-lines-Gen), and over the leaves of `CurvatureDecayGenSweep2`.

No `hstar`, B1, `NashRowOriginalRadius*`, SC, FX, WC1, WC2, PW-*, K′, D, D-K, K1, all-`φ` or
all-`Δ` input.
-/

set_option autoImplicit false
noncomputable section

universe u uE

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open MeasureTheory.ProbabilityMeasure
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The space-time local bound of the centred coordinates, dimension `n`** (port of
`centredPastWindowCoordBound_spacetime`). Near a limit point `x` at a time `< -1/2` there are a
neighbourhood `U` and a bound `Cb` such that, along every subsequence `κ`, for row points `xsₘ`
converging within `C` to `x' ∈ U` at shifted times `tₘ → t(x')`, the normalized coordinates at
`(xsₘ, sᵢ + 1/2 + tₘ)` are eventually `≤ Cb`. -/
theorem centredPastWindowCoordBoundGen_spacetime {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)}
    [NeZero (Module.finrank ℝ E)] (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C) (x : R.flow.SpaceTime)
    (hx : (x.time : ℝ) < -1 / 2) :
    ∃ U ∈ 𝓝 x, ∃ Cb : ℝ, ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x' ∈ U, ∀ t : ℕ → ℝ,
      Tendsto t atTop (𝓝 (x'.time : ℝ)) → ∀ xs : ∀ m, (X (φ (κ m))).data.M,
      CentredLimitPointsConverge C κ t xs x' →
      ∀ᶠ m in atTop, ∀ j, |centredPoleCoordsGen B y s p (φ (κ m)) j
        (s (φ (κ m)) + 1 / 2 + t m) (xs m)| ≤ Cb := by
  have hR : R.times = Iic 0 := hlim.2.1
  have hconc := (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated
  obtain ⟨h0, -⟩ := hlim.2.2.2.2.1
  have hne : Nonempty (R.flow.Slice ⟨0, h0⟩) :=
    nonempty_of_isProbabilityMeasure (R.conjugate.probability ⟨0, h0⟩ : Measure _)
  let o : R.flow.SpaceTime := ⟨⟨0, h0⟩, Classical.choice hne⟩
  have ho : (o.time : ℝ) = 0 := rfl
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, (x.time : ℝ) = s₀ := ⟨_, rfl⟩
  have hmemR : ∀ t : ℝ, t ≤ 0 → t ∈ R.times := fun t ht => by rw [hR]; exact ht
  let rl : R.times := ⟨s₀ - 1, hmemR _ (by linarith)⟩
  let bl : R.times := ⟨s₀ - 2, hmemR _ (by linarith)⟩
  have hro : rl < o.time := by change s₀ - 1 < (0 : ℝ); linarith
  have hrx : rl < x.time := by change s₀ - 1 < (x.time : ℝ); linarith
  let μ := R.flow.kernelProbability rl o.time hro.le o.point
  have hfin : wassersteinOnePrimal μ (R.flow.kernelProbability rl x.time hrx.le x.point) ≠ ⊤ :=
    R.flow.kernelProbability_wassersteinOnePrimal_ne_top hconc rl o.time x.time hro.le hrx.le
      o.point x.point
  obtain ⟨Λ₁, hΛ₁⟩ : ∃ Λ₁ : ℝ≥0,
      wassersteinOnePrimal μ (R.flow.kernelProbability rl x.time hrx.le x.point) < Λ₁ := by
    refine ⟨(wassersteinOnePrimal μ
      (R.flow.kernelProbability rl x.time hrx.le x.point)).toNNReal + 1, ?_⟩
    calc wassersteinOnePrimal μ (R.flow.kernelProbability rl x.time hrx.le x.point)
        = (((wassersteinOnePrimal μ
          (R.flow.kernelProbability rl x.time hrx.le x.point)).toNNReal : ℝ≥0) : ℝ≥0∞) :=
          (ENNReal.coe_toNNReal hfin).symm
      _ < _ := by exact_mod_cast lt_add_one _
  let U : Set R.flow.SpaceTime :=
    R.flow.pastKernelBall rl μ Λ₁ ∩ {x' | (x'.time : ℝ) < -1 / 2}
  have hUo : IsOpen U := (R.flow.isOpen_pastKernelBall rl μ Λ₁).inter
    (isOpen_lt R.flow.continuous_time continuous_const)
  have hxU : x ∈ U := ⟨⟨hrx, hΛ₁⟩, hx⟩
  obtain ⟨C₀, hC₀⟩ := centredPoleShiftGen_window_le (E := E)
  obtain ⟨W, hWr⟩ : ∃ W : ℝ≥0, (W : ℝ) = 3 / 2 - s₀ := ⟨⟨3 / 2 - s₀, by linarith⟩, rfl⟩
  obtain ⟨Λ, hΛr⟩ : ∃ Λ : ℝ≥0, (Λ : ℝ) = |C₀| + Λ₁ + 2 := ⟨⟨|C₀| + Λ₁ + 2, by positivity⟩, rfl⟩
  refine ⟨U, hUo.mem_nhds hxU, winHEConstant (Module.finrank ℝ E) A W * (1 + Λ), ?_⟩
  intro κ hκ x' hx' sq hsq xs hxs
  obtain ⟨⟨hrx', hW'⟩, hx't⟩ := hx'
  have hx't' : (x'.time : ℝ) < -1 / 2 := hx't
  have hrx'r : s₀ - 1 < (x'.time : ℝ) := hrx'
  obtain ⟨ps, hps, hpsc⟩ := cwb_poleConverges hlim hκ o ho
  obtain ⟨xs', hxs', hxsc'⟩ := hxs
  have hord : (limitRowFamily (h.pastLimitRow Y hent) φ R (none.map κ)).times.OrdConnected := by
    rw [show (limitRowFamily (h.pastLimitRow Y hent) φ R (none.map κ)).times = Iic 0 from
      hlim.2.1]
    exact ordConnected_Iic
  have hev := limitToRowKernelWasserstein_le.{u, u} (C.reindex (Option.map κ))
    (fun t => hlim.2.2.2.2.2.1 t) (fun t => hlim.2.2.2.2.2.2.1 t) hord R.subset o x' ps xs'
    hpsc hxsc' bl rl hro hrx' (by change s₀ - 2 < s₀ - 1; linarith) (Λ₁ : ℝ≥0∞)
    (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal_pos.2 (by norm_num)) hW'.le
  have hsev : ∀ᶠ m in atTop, sq m ∈ Ioo (s₀ - 1) (-1 / 2) :=
    hsq (Ioo_mem_nhds hrx'r hx't')
  have hδφ : Tendsto (fun m => δ (φ (κ m))) atTop (𝓝 0) :=
    h.tol_tendsto.comp (hlim.1.comp hκ).tendsto_atTop
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  have hW0 : (0 : ℝ) ≤ (W : ℝ) := W.coe_nonneg
  have hq0 : 0 ≤ 4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2) *
      ((W : ℝ) + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg _)))
      (by linarith)
  have hc : 0 < 1 / (2 * (4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2) *
      ((W : ℝ) + 1) + W + 2)) :=
    div_pos one_pos (by linarith)
  filter_upwards [hev, hsev, (tendsto_order.1 hδφ).2 _ hc] with m hn hsn hdn j
  have hinv := (inv_lt_inv₀ hc (h.tol_pos (φ (κ m)))).2 hdn
  rw [one_div, inv_inv] at hinv
  have hks := h.kernel_start (φ (κ m))
  have hsa := h.pastStartAdd (φ (κ m))
  have htm := h.pole_after (φ (κ m))
  have hss : splittingStart (s (φ (κ m))) (δ (φ (κ m))) 1 =
      s (φ (κ m)) - (δ (φ (κ m)))⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hshift : (h.pastLimitRow Y hent (φ (κ m))).shiftStart ≤ s₀ - 2 := by
    rw [h.pastLimitRow_shiftStart Y hent (φ (κ m))]
    linarith
  let τv : (h.pastLimitRow Y hent (φ (κ m))).slabPair.times := ⟨s₀ - 2, ⟨hshift, by linarith⟩⟩
  have hp0 : ((ps m).time : ℝ) = 0 := (hps m).1
  have hxt : ((xs' m).time : ℝ) = sq m := (hxs' m).1
  have hτ₁ : (τv : ℝ) < (ps m).time := by
    rw [hp0]; change s₀ - 2 < (0 : ℝ); linarith
  have hτ₂ : (τv : ℝ) < (xs' m).time := by
    rw [hxt]; change s₀ - 2 < sq m; linarith [hsn.1]
  have hb := hn τv le_rfl hτ₁.le hτ₂.le
  have hbase : (X (φ (κ m))).kernelStart ≤ s (φ (κ m)) - (W : ℝ) := by
    rw [hWr]; linarith
  have hxb : s (φ (κ m)) ≤ (X (φ (κ m))).time := by linarith
  have hy : s (φ (κ m)) - (W : ℝ) ≤ s (φ (κ m)) + 1 / 2 + sq m := by
    rw [hWr]; linarith [hsn.1]
  have hyb : s (φ (κ m)) + 1 / 2 + sq m ≤ (X (φ (κ m))).time := by linarith [hsn.2]
  have hm1 : s (φ (κ m)) - (W : ℝ) ≤ s (φ (κ m)) + 1 / 2 := by linarith
  have hm2 : s (φ (κ m)) + 1 / 2 ≤ (X (φ (κ m))).time := by linarith
  have hm0 : s (φ (κ m)) - (W : ℝ) ≤ s (φ (κ m)) := by linarith
  have heq := CentredSplitRowsGen.pastRowSlab_wassersteinOnePrimal_eq h Y hent (φ (κ m)) τv
    (ps m) (xs' m) hτ₁ hτ₂ hτ₁.le hτ₂.le (p (φ (κ m))) (xs m) (hps m).2 (hxs' m).2
    (s (φ (κ m)) - (W : ℝ)) (s (φ (κ m)) + 1 / 2) (s (φ (κ m)) + 1 / 2 + sq m)
    (by change _ = s (φ (κ m)) + 1 / 2 + (s₀ - 2); rw [hWr]; ring)
    (by rw [hp0, add_zero]) (by rw [hxt]) hbase hm1 hm2 hy hyb
  have hfin2 : ((Λ₁ : ℝ≥0∞) + ENNReal.ofReal (1 / 2)).toReal = (Λ₁ : ℝ) + 1 / 2 := by
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (by norm_num)]
  have hrow : (riemannianWassersteinOne
      ((X (φ (κ m))).data.S.base.metric (s (φ (κ m)) - (W : ℝ)))
      (conjugateKernelProbability (X (φ (κ m))).data.S.base.metric (X (φ (κ m))).kernel
        (X (φ (κ m))).isKernel hbase hm1 hm2 (p (φ (κ m))))
      (conjugateKernelProbability (X (φ (κ m))).data.S.base.metric (X (φ (κ m))).kernel
        (X (φ (κ m))).isKernel hbase hy hyb (xs m))).toReal ≤ (Λ₁ : ℝ) + 1 / 2 := by
    rw [← heq, ← hfin2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩)
      hb
  have hpole := hC₀ (X (φ (κ m))) (p (φ (κ m))) (s (φ (κ m))) (δ (φ (κ m)))
    (h.tol_pos _) (h.tol_le _) (h.regular _) hks htm (h.centre_radius _)
    (s (φ (κ m)) - (W : ℝ)) (by rw [hss, hWr]; linarith) (by rw [hWr]; linarith) hbase hm0 hxb
    hm1 hm2
  have hmem : (xs m, s (φ (κ m)) + 1 / 2 + sq m) ∈
      kernelParabolicNeighborhood (X (φ (κ m))).isKernel (p (φ (κ m)), s (φ (κ m)))
        Λ W (1 / 2) := by
    refine ⟨hbase, hxb, hy, hyb, ?_, ?_⟩
    · change s (φ (κ m)) + 1 / 2 + sq m ≤ s (φ (κ m)) + ((1 / 2 : ℝ≥0) : ℝ)
      have e2 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      rw [e2]; linarith [hsn.2]
    · refine (riemannianWassersteinOne_toReal_triangle _ _
        (conjugateKernelProbability (X (φ (κ m))).data.S.base.metric (X (φ (κ m))).kernel
          (X (φ (κ m))).isKernel hbase hm1 hm2 (p (φ (κ m)))) _).trans_lt ?_
      refine (add_le_add hpole hrow).trans_lt ?_
      rw [hΛr]
      linarith [le_abs_self C₀]
  have hδΛ : 2 * (4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2) *
      ((W : ℝ) + 1) + W + 2) ≤ (δ (φ (κ m)))⁻¹ := hinv.le
  exact (X (φ (κ m))).abs_centredCoord_le_winHEGen (h.tol_pos _) (h.tol_le _) hδΛ
    (h.regular _) hks htm (h.smooth _) (h.heat _) (h.entropy_lower _) (h.split _) j hmem

variable (E) in
/-- **Child (B′-Gen), proved: `CentredPastWindowCoordBoundStatementGen'`**, by
`centredPastWindowCoordBoundGen_spacetime`. -/
theorem centredPastWindowCoordBoundGen' (n : ℕ) :
    CentredPastWindowCoordBoundStatementGen'.{u} E n := by
  intro _ _ _ A X y s p B δ D h Y hent φ R C hlim x _ hx
  exact centredPastWindowCoordBoundGen_spacetime A X y s p B δ D h Y hent φ R C hlim x hx

/-- **(W-Gen), proved: `CentredPastWindowTiedLimitStatementGen`**, by
`centredPastWindowTiedLimitGen'_of_coordBound` and (B′-Gen). -/
theorem centredPastWindowTiedLimitGen {n : ℕ} :
    CentredPastWindowTiedLimitStatementGen.{u} E n :=
  centredPastWindowTiedLimitGen'_of_coordBound (centredPastWindowCoordBoundGen' E n)

/-- **(α2a′-Gen) over hComp-Gen, (a′-Gen) and (b-lines-Gen)**, (W-Gen) being proved. -/
theorem centredLimitWindowGradientLinesGen'_of_compBaseChangeLines {n : ℕ}
    (hComp : Thm1550CompletenessStatement.{u} E n 2 (n - 2))
    (ha' : CentredPastBaseChangeTransportStatementGen'.{u} E n)
    (hlines : LimitRowTiedLinesOfTieStatementGen.{u} E n (n - 2)) :
    CentredLimitWindowGradientLinesStatementGen'.{u} E n :=
  centredLimitWindowGradientLinesGen'_of_comp_lines centredPastWindowTiedLimitGen hComp ha'
    hlines

/-- **(α2a′-Gen) over its open leaves without (W-Gen)**:
`centredLimitWindowGradientLinesGen'_of_leaves` with (W-Gen) proved. -/
theorem centredLimitWindowGradientLinesGen'_of_leavesNoWindow {n : ℕ}
    (ha' : CentredPastBaseChangeTransportStatementGen'.{u} E n)
    (hLc : LimitRowThm1550SubseqCompactnessStatement.{u} E (n - 2))
    (hH1 : UnitGradientHessianDimOneStatement.{u})
    (hLt : Thm1550TimeInvariantStatement.{u} E (n - 2))
    (hvol : RegularSliceVolumeDensityStatement.{u})
    (hkd : Thm1550LineKernelDerivLocalBoundStatement.{u})
    (hgz : Thm1550SliceGreenZeroStatement.{u})
    (hpc : Thm1550SlicePairingContinuousStatement.{u}) :
    CentredLimitWindowGradientLinesStatementGen'.{u} E n :=
  centredLimitWindowGradientLinesGen'_of_leaves centredPastWindowTiedLimitGen ha' hLc hH1 hLt
    hvol hkd hgz hpc

end RicciFlow.Bamler.Structure
