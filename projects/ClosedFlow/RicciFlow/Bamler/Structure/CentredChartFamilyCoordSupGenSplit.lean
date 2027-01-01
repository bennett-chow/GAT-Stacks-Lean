/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpaceTimeChartFamilyGenSplit
import RicciFlow.Bamler.Structure.CentredWindowChartPStarRadiusChildren

/-! # The coordinate sup bound in dimension `n`, on every past window, over one row child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_splitting_map_HE_control_beyond`
(line 6454, proof l.6476–6489), used at line 7129 (`Lem_conv_P_star`); the `P*` neighbourhoods of
`subsec_parabo_nbhd` (line 1769); Bamler I, arXiv:2008.07093, Proposition 9.5; Bamler II,
arXiv:2008.09298v2, Theorem 9.31(c). Job J194.

## One statement for both consumers

The chart-family child `CentredChartFamilyCoordSupStatementGen`
(`CentredLimitSpaceTimeChartFamilyGenSplit.lean:156`, J184) is the window `a = -1` case of the
window-`a` statement `CentredWindowChartCoordSupStatementGen` stated here, the dimension-`n` form
of `CentredWindowChartCoordSupStatement` (`CentredPastWindowLocalLimitChildren.lean:67`), which the
window tied-limit tree (W-Gen, J186: (L), (H)) reads. `centredChartFamilyCoordSupGen_of_window`
derives the first from the second (instantiate `a = -1`).

## Classification of the `n = 4` tree (`centredWindowChartCoordSup`,
`CentredWindowRowKernelShiftAnyWindowProof.lean:128`)

* `centredWindowChartCoordSup_of_pstarRadius` (`CentredWindowChartCoordSupProof.lean:113`,
  25 lines, `CentredPastRows`): **ported** (`centredWindowChartCoordSupGen_of_rowBound`).
* (β) `ClosedUnitRicciSource.abs_centredCoord_le_winHE` (`CentredWindowHEControl.lean:55`,
  330 lines, `Fin 2`): **ported and proved** (`abs_centredCoord_le_winHEGen`, `Fin 2 ↦ Fin d`;
  the dimension enters only through `Module.finrank ℝ E`).
* (α) `centredWindowChartPStarRadius_of_rowBound`
  (`CentredWindowChartPStarRadiusChildren.lean:203`, 80 lines, `CentredPastRows`): **ported**
  (`centredWindowChartPStarRadiusGen_of_rowBound`); its limit-side pieces
  `centredWindowLimitPole_time_floor` and
  `kernelProbability_wassersteinOnePrimal_bounded_of_isCompact`
  (any metric flow) are **reused unchanged**.
* (α3w) `centredPoleShift_window_le` / `centredPoleHalfShift_wasserstein_le`
  (`CentredChartFamilyPStarRadiusProof.lean:83`, `finrank E = 4`): **ported and proved** with no
  dimension hypothesis (`centredPoleShiftGen_window_le`; Ricci bound `16 n² / 9` on the ball).
* (α2w) `centredWindowRowPoleKernelBound_of_anyWindow`
  (`CentredWindowRowPoleKernelBoundProof.lean:165`) over `centredWindowRowPolePointKernelBound`
  (:75), `centredWindowRowKernelLocalShift` (`CentredWindowRowKernelShiftProof.lean:146`),
  `centredRowSlab_wassersteinOnePrimal_eq` (`CentredRowPolePointKernelBoundProof.lean:172`), all
  on `CentredPastRows`: **open Gen child** `CentredWindowRowPoleKernelBoundStatementGen`. Its
  generic inputs `limitRowMapLocalDistanceAnyWindow`, `limitRowMapLocalDistance`,
  `centredRowPoleConverges`, `limitToRowKernelWasserstein_le` (bare `LimitRow`) are reusable.

Port dictionary: `h.limitRow ↦ h.pastLimitRow Y hent`, `(z i).time ↦ s i`, `Fin 2 ↦ Fin (n - 2)`,
`h.{pos, le, tendsto, kernelStart, time, radius, entropy} ↦
h.{tol_pos, tol_le, tol_tendsto, kernel_start, pole_after, centre_radius, entropy_lower}`.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, all-`φ` or all-`Δ` binder.
-/

set_option autoImplicit false
noncomputable section

universe u uE

section RowGen

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **(β-Gen), proved: `Lem_splitting_map_HE_control_beyond` on one row, backward window `W`,
`d` coordinates.** The proof of `ClosedUnitRicciSource.abs_centredCoord_le_winHE`
(`CentredWindowHEControl.lean:55`) with `Fin 2 ↦ Fin d`: on `P*(p, T; Λ, W, 1/2)`, if
`δ⁻¹ ≥ 2 (4 κ (1 + Λ)² (W + 1) + W + 2)`, then `|B(y - y(p, T))| ≤ C(A, W) (1 + Λ)`. -/
theorem ClosedUnitRicciSource.abs_centredCoord_le_winHEGen {d : ℕ}
    [NeZero (Module.finrank ℝ E)]
    (X : ClosedUnitRicciSource.{u} E) {A δ T : ℝ} {p : X.data.M}
    {y : Fin d → ℝ → X.data.M → ℝ} {B : Matrix (Fin d) (Fin d) ℝ} {Λ W : ℝ≥0}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (hδΛ : 2 * (4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2) * ((W : ℝ) + 1) +
      W + 2) ≤ δ⁻¹)
    (hreg : Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular)
    (hks : X.kernelStart ≤ splittingStart T δ 1) (htime : T + 100 ≤ X.time)
    (hsm : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y j))
      (Icc (splittingStart T δ 1) (T + 1) ×ˢ univ))
    (hheat : ∀ j, ∀ s ∈ Icc (splittingStart T δ 1) (T + 1), ∀ x,
      HasDerivWithinAt (fun s => y j s x)
        (sliceLaplacian X.data.S.base.metric s (y j s) x)
        (Icc (splittingStart T δ 1) (T + 1)) s)
    (hN : -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart T δ 1) T p)
    (hY : IsStrongSplittingMap X.data.S.base.metric X.kernel T δ 1 p
      (splittingLinearAction B (poleShiftedCoordinates y T p)))
    (j : Fin d) {w : X.data.M × ℝ}
    (hw : w ∈ kernelParabolicNeighborhood X.isKernel (p, T) Λ W (1 / 2)) :
    |splittingLinearAction B (poleShiftedCoordinates y T p) j w.2 w.1| ≤
      winHEConstant (Module.finrank ℝ E) A W * (1 + Λ) := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have : Nonempty X.data.M := ⟨p⟩
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  have hW0 : (0 : ℝ) ≤ W := W.coe_nonneg
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = 1 + (Λ : ℝ) := ⟨_, rfl⟩
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ,
      τ = 4 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2) * ((W : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hm_def]
  rw [← hm_def, ← hτ_def] at hδΛ
  have hm1 : 1 ≤ m := by rw [hm_def]; linarith [Λ.coe_nonneg]
  have hm0 : 0 < m := by linarith
  have hmsq : 1 ≤ m ^ 2 := one_le_pow₀ hm1
  have hκm : m ^ 2 ≤ pstarLinKappa (Module.finrank ℝ E) * m ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg m) (by linarith)
  have hq : 16 ≤ 4 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2) := by
    have h := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ pstarLinKappa _) hmsq
    linarith
  have hτq : 4 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2) ≤ τ := by
    rw [hτ_def]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hτW : (W : ℝ) + 1 ≤ τ := by
    rw [hτ_def]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hτm : m ^ 2 ≤ τ := by linarith [sq_nonneg m]
  have hτ4 : 4 ≤ τ := by linarith
  have hδinv : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hκne : pstarLinKappa (Module.finrank ℝ E) ≠ 0 := (lt_of_lt_of_le (by norm_num) hκ4).ne'
  -- the slab
  have hae : splittingStart T δ 1 = T - δ⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hab : splittingStart T δ 1 < T + 100 := by rw [hae]; linarith
  have hK : IsEvolvingHeatKernel X.data.S.base.metric (splittingStart T δ 1) (T + 100)
      X.kernel := X.isKernel_restrict hks hab htime hreg
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric (splittingStart T δ 1) (T + 100) :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular :=
    Ioo_subset_Icc_self.trans hreg
  have hcar : Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.carrier :=
    hreg.trans X.domain.regular_subset
  -- the neighbourhood
  obtain ⟨hbase, hxb, hy1, hyb, hu1, hW⟩ := hw
  have e8 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hrT : T - (W : ℝ) ≤ T := by linarith
  have ht₁r : T - (W : ℝ) ≤ w.2 := hy1
  have ht₁T : w.2 ≤ T + 1 / 2 := by
    have h : w.2 ≤ T + ((1 / 2 : ℝ≥0) : ℝ) := hu1
    rwa [e8] at h
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = T - W - τ := ⟨_, rfl⟩
  have hsr : s < T - (W : ℝ) := by linarith
  have hrs : T - (W : ℝ) - s = τ := by linarith
  have has : splittingStart T δ 1 ≤ s := by rw [hae]; linarith
  have hsT : s < T := by linarith
  have hTb : T ≤ T + 100 := by linarith
  have ht₁b : w.2 ≤ T + 100 := by linarith
  have hst₁ : s < w.2 := by linarith
  have hsa : τ ≤ s - splittingStart T δ 1 := by rw [hae]; linarith
  -- scalar curvature at `s`
  have hR : ∀ z, pstarLinR (Module.finrank ℝ E) / τ ≤
      metricScalarAt (X.data.S.base.metric s) z := by
    intro z
    have hlt := scalar_lower_bound_from_earlier_slice X.data.S X.data.isSolution
      (by linarith : splittingStart T δ 1 < s)
      (fun t ht => hcar ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => hflow ⟨ht.1, by linarith [ht.2]⟩) z
    have hτpos : 0 < τ := by linarith
    have hdiv : ((Module.finrank ℝ E : ℝ) / 2) / (s - splittingStart T δ 1) ≤
        ((Module.finrank ℝ E : ℝ) / 2) / τ :=
      div_le_div_of_nonneg_left (by positivity) hτpos hsa
    have e1 : -(Module.finrank ℝ E : ℝ) / (2 * (s - splittingStart T δ 1)) =
        -(((Module.finrank ℝ E : ℝ) / 2) / (s - splittingStart T δ 1)) := by
      rw [div_div, neg_div]
    have e2 : pstarLinR (Module.finrank ℝ E) / τ = -(((Module.finrank ℝ E : ℝ) / 2) / τ) := by
      unfold pstarLinR; ring
    have hsc : X.data.S.scalar s z = metricScalarAt (X.data.S.base.metric s) z := rfl
    rw [e1, hsc] at hlt
    rw [e2]
    linarith
  -- Nash entropy at `s`
  have hNs : -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel s T p := by
    have hanti := pointedNashEntropy_antitoneOn_scale X.data.S X.data.isSolution hK hg hTb
      (fun t ht => hflow ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => hcar ⟨ht.1, by linarith [ht.2]⟩) hn p
    have h := hanti ⟨by linarith, by linarith⟩ ⟨by rw [hae]; linarith, le_rfl⟩
      (by linarith : T - s ≤ T - splittingStart T δ 1)
    have h' : pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart T δ 1) T p ≤
        pointedNashEntropy X.data.S.base.metric X.kernel s T p := by
      simp only [sub_sub_cancel] at h
      exact h
    linarith
  -- `Prop_inheriting_bounds`
  have hΛτ : (Λ : ℝ) ≤ ((1 : ℝ≥0) : ℝ) * Real.sqrt (T - (W : ℝ) - s) := by
    rw [hrs, NNReal.coe_one, one_mul]
    have h1 : m ≤ Real.sqrt τ := by
      rw [← Real.sqrt_sq hm0.le]
      exact Real.sqrt_le_sqrt hτm
    linarith
  have hgap : 1 / (4 * pstarLinKappa (Module.finrank ℝ E)) * τ = m ^ 2 * ((W : ℝ) + 1) := by
    rw [hτ_def, div_mul_eq_mul_div, one_mul,
      div_eq_iff (mul_ne_zero four_ne_zero hκne)]
    ring
  have hmW : 1 * ((W : ℝ) + 1) ≤ m ^ 2 * ((W : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hmsq (by linarith)
  have hcomp := weighted_kernel_measure_comparison_bound (α₀ := 1 / 4) (α₁ := 0)
    (by norm_num) (by norm_num) (pstarLinR (Module.finrank ℝ E)) A 1 1
    (pstarLinL1 (Module.finrank ℝ E)) (pstarLin_small _) X.data.S X.data.isSolution hK hg
    hflow hcar has hsr hrT ht₁r hTb ht₁b p w.1
    (by rw [hrs]; exact hR)
    (by rw [hrs, NNReal.coe_one, one_mul]; linarith)
    (by
      rw [hrs]
      change w.2 - (T - (W : ℝ)) ≤ 1 / (4 * pstarLinKappa _) * τ
      rw [hgap]
      linarith)
    (hW.le.trans hΛτ) (Or.inl hNs)
  -- probability measures
  have h1prob : IsProbabilityMeasure
      (conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s) :=
    hK.isProbabilityMeasure_conjugate has hst₁.le ht₁b w.1
  have h0prob : IsProbabilityMeasure
      (conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) :=
    hK.isProbabilityMeasure_conjugate has hsT.le hTb p
  -- continuity of the slices
  have hsmem : s ∈ Icc (splittingStart T δ 1) (T + 1) := ⟨has, by linarith⟩
  have hc (k : Fin d) : Continuous (y k s) :=
    continuousOn_univ.mp ((hsm k).continuousOn.uncurry_left s hsmem)
  have hu : Continuous (splittingLinearAction B (poleShiftedCoordinates y T p) j s) := by
    change Continuous (fun z => ∑ k, B j k * (y k s z - y k T p))
    exact continuous_finsetSum _ fun k _ => continuous_const.mul ((hc k).sub continuous_const)
  have hf : Continuous (kernelPotential X.data.S.base.metric X.kernel s T p) :=
    (kernelPotential_contMDiff hK has hsT hTb p).continuous
  -- the reproduction formula
  have hrep : splittingLinearAction B (poleShiftedCoordinates y T p) j w.2 w.1 =
      ∫ z, splittingLinearAction B (poleShiftedCoordinates y T p) j s z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s := by
    have hsub : Icc s w.2 ⊆ Icc (splittingStart T δ 1) (T + 1) :=
      Icc_subset_Icc has (by linarith)
    have hi (k : Fin d) : Integrable (y k s)
        (conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s) :=
      (hc k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm (k : Fin d) : (∫ z, y k s z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s) = y k w.2 w.1 := by
      have hh := hK.eq_kernelEvolution_of_heat_solution_on_subinterval has hst₁ ht₁b
        (isHeatSolution_of_contMDiffOn X.data.S.base.metric s w.2 (y k)
          ((hsm k).mono (prod_mono hsub Subset.rfl))
          (fun t ht x => (hheat k t (hsub ht) x).mono hsub)) w.2 ⟨hst₁.le, le_rfl⟩ w.1
      rw [hK.kernelEvolution_eq_integral has hst₁.le ht₁b w.1 (y k s)] at hh
      exact hh.symm
    change (∑ k, B j k * (y k w.2 w.1 - y k T p)) =
      ∫ z, (∑ k, B j k * (y k s z - y k T p))
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s
    symm
    rw [integral_finsetSum Finset.univ
      (f := fun k z => B j k * (y k s z - y k T p))
      (fun k _ => ((hi k).sub (integrable_const (y k T p))).const_mul (B j k))]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, integral_sub (hi k) (integrable_const (y k T p)), hm k]
    simp only [integral_const, probReal_univ, one_smul]
  -- the second moment at tolerance `2δ`
  have hs2 : splittingStart T (2 * δ) 1 = T - δ⁻¹ / 2 := by
    unfold splittingStart; rw [mul_inv]; ring
  have he2 : splittingEnd T (2 * δ) 1 = T - 2 * δ := by
    unfold splittingEnd; ring
  have hmom := (hY.mono hδ (by linarith : δ ≤ 2 * δ)).second_moment_bounds X.data.isSolution
    hK hg (by rw [hs2, hae]; linarith) hTb
    (fun t ht => hflow ⟨by rw [hae]; rw [hs2] at ht; linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => hcar ⟨by rw [hae]; rw [hs2] at ht; linarith [ht.1],
      by rw [he2] at ht; linarith [ht.2]⟩)
    ⟨by linarith, by linarith⟩ one_pos
    (⟨by rw [hs2]; linarith, by rw [he2]; linarith⟩ :
      s ∈ Ioo (splittingStart T (2 * δ) 1) (splittingEnd T (2 * δ) 1)) j
  obtain ⟨-, hF⟩ := hmom
  have hF4 : (∫ z, splittingLinearAction B (poleShiftedCoordinates y T p) j s z ^ 2
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) ≤ 4 * (T - s) := by
    have hq : 2 * δ * 1 ^ 2 / (s - splittingStart T (2 * δ) 1) ≤ 1 := by
      rw [div_le_one (by rw [hs2]; linarith), hs2]
      simp only [one_pow, mul_one]
      linarith
    refine hF.trans ?_
    linarith [mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ 2 * (T - s))]
  -- `Prop_int_ealphaf`
  have hE : (∫ z, Real.exp (1 / 2 * kernelPotential X.data.S.base.metric X.kernel s T p z)
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) ≤
        Real.exp (Module.finrank ℝ E) := by
    refine (integral_exp_kernelPotential_le X.data.S X.data.isSolution
      (fun t ht => hflow ⟨ht.1, by linarith [ht.2]⟩) hg hK has hsT hTb p
      (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2)) hR).trans ?_
    apply Real.exp_le_exp.mpr
    have hq : (T - s) / τ ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have e : (T - s) * (pstarLinR (Module.finrank ℝ E) / τ) =
        -((Module.finrank ℝ E : ℝ) / 2) * ((T - s) / τ) := by unfold pstarLinR; ring
    rw [e]
    have hn0 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left hq hn0]
  -- the measure comparison without the trivial weight
  set u := splittingLinearAction B (poleShiftedCoordinates y T p) j s with hu_def
  set f := kernelPotential X.data.S.base.metric X.kernel s T p with hf_def
  set Cw := pstarLinCw (Module.finrank ℝ E) A with hCw_def
  have hCw : 0 < Cw := weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _
  have hcomp' : conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s ≤
      ENNReal.ofReal Cw • (conjugateKernelMeasure X.data.S.base.metric X.kernel T p s).withDensity
        (fun z => ENNReal.ofReal (Real.exp (1 / 4 * f z))) := by
    have h1 : (conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s).withDensity
        (fun z => ENNReal.ofReal (Real.exp (0 *
          kernelPotential X.data.S.base.metric X.kernel s w.2 w.1 z))) =
        conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s := by
      simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one]
      exact withDensity_one
    rw [← h1]
    exact hcomp
  -- the pointwise Young inequality
  have hm0' : m ≠ 0 := hm0.ne'
  let G : X.data.M → ℝ := fun z => 1 / (2 * m) * u z ^ 2 + m / 2 * Real.exp (1 / 2 * f z)
  have hG0 : ∀ z, 0 ≤ G z := fun z => by positivity
  have hpt : ∀ z, ENNReal.ofReal (Real.exp (1 / 4 * f z)) * ENNReal.ofReal |u z| ≤
      ENNReal.ofReal (G z) := by
    intro z
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have hsq : Real.exp (1 / 2 * f z) = Real.exp (1 / 4 * f z) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have key : G z - Real.exp (1 / 4 * f z) * |u z| =
        (|u z| - m * Real.exp (1 / 4 * f z)) ^ 2 / (2 * m) := by
      simp only [G]
      rw [hsq, ← sq_abs (u z)]
      field_simp
      ring
    have hnn : 0 ≤ (|u z| - m * Real.exp (1 / 4 * f z)) ^ 2 / (2 * m) := by positivity
    linarith
  have huint : Integrable u (conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s) :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGc : Continuous G := by
    simp only [G]
    fun_prop
  have hGint : Integrable G (conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) :=
    hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : ∫⁻ z, ENNReal.ofReal |u z|
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s ≤
      ENNReal.ofReal Cw * ∫⁻ z, ENNReal.ofReal (G z)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s := by
    have hwm : Measurable fun z => ENNReal.ofReal (Real.exp (1 / 4 * f z)) :=
      (Real.continuous_exp.comp (continuous_const.mul hf)).measurable.ennreal_ofReal
    have hum : Measurable fun z => ENNReal.ofReal |u z| :=
      hu.abs.measurable.ennreal_ofReal
    calc _ ≤ ∫⁻ z, ENNReal.ofReal |u z| ∂(ENNReal.ofReal Cw •
          (conjugateKernelMeasure X.data.S.base.metric X.kernel T p s).withDensity
            (fun z => ENNReal.ofReal (Real.exp (1 / 4 * f z)))) :=
          lintegral_mono' hcomp' le_rfl
      _ = ENNReal.ofReal Cw * ∫⁻ z, ENNReal.ofReal |u z| ∂(conjugateKernelMeasure
          X.data.S.base.metric X.kernel T p s).withDensity
            (fun z => ENNReal.ofReal (Real.exp (1 / 4 * f z))) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = ENNReal.ofReal Cw * ∫⁻ z, ENNReal.ofReal (Real.exp (1 / 4 * f z)) *
          ENNReal.ofReal |u z| ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s := by
          rw [lintegral_withDensity_eq_lintegral_mul _ hwm hum]
          rfl
      _ ≤ _ := by gcongr with z; exact hpt z
  have hA2 : (∫ z, |u z| ∂conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s) ≤
      Cw * ∫ z, G z ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s := by
    rw [← ofReal_integral_eq_lintegral_ofReal huint.abs
        (Eventually.of_forall fun z => abs_nonneg (u z)),
      ← ofReal_integral_eq_lintegral_ofReal hGint (Eventually.of_forall hG0),
      ← ENNReal.ofReal_mul hCw.le] at hL
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hCw.le (integral_nonneg hG0))).mp hL
  have hA3 : (∫ z, G z ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) =
      1 / (2 * m) * (∫ z, u z ^ 2 ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s)
        + m / 2 * ∫ z, Real.exp (1 / 2 * f z)
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s := by
    have h2 : Integrable (fun z => u z ^ 2)
        (conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) :=
      (hu.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h3 : Integrable (fun z => Real.exp (1 / 2 * f z))
        (conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) :=
      (Real.continuous_exp.comp (continuous_const.mul hf)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [G]
    rw [integral_add (h2.const_mul _) (h3.const_mul _), integral_const_mul, integral_const_mul]
  -- the final estimate
  have hTs : T - s = (W : ℝ) + τ := by linarith
  have hB : 1 / (2 * m) * (4 * (T - s)) ≤
      2 * ((W : ℝ) + 4 * pstarLinKappa (Module.finrank ℝ E) * ((W : ℝ) + 1)) * m := by
    have e : 1 / (2 * m) * (4 * (T - s)) = 2 * (T - s) / m := by field_simp; ring
    rw [e, div_le_iff₀ hm0, hTs, hτ_def]
    have e2 : 2 * ((W : ℝ) + 4 * pstarLinKappa (Module.finrank ℝ E) * ((W : ℝ) + 1)) * m * m =
        2 * ((W : ℝ) + 4 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2) * ((W : ℝ) + 1)) +
          2 * (W : ℝ) * (m ^ 2 - 1) := by
      ring
    rw [e2]
    have h0 : 0 ≤ (W : ℝ) * (m ^ 2 - 1) := mul_nonneg hW0 (sub_nonneg.2 hmsq)
    linarith
  have hfin : 1 / (2 * m) * (∫ z, u z ^ 2 ∂conjugateKernelMeasure X.data.S.base.metric
      X.kernel T p s) + m / 2 * (∫ z, Real.exp (1 / 2 * f z)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) ≤
      (4 * ((W : ℝ) + 4 * pstarLinKappa (Module.finrank ℝ E) * ((W : ℝ) + 1)) +
        Real.exp (Module.finrank ℝ E)) / 2 * m := by
    have h1 := mul_le_mul_of_nonneg_left hF4 (by positivity : (0 : ℝ) ≤ 1 / (2 * m))
    have h2 := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ m / 2)
    have e3 : (4 * ((W : ℝ) + 4 * pstarLinKappa (Module.finrank ℝ E) * ((W : ℝ) + 1)) +
        Real.exp (Module.finrank ℝ E)) / 2 * m =
          2 * ((W : ℝ) + 4 * pstarLinKappa (Module.finrank ℝ E) * ((W : ℝ) + 1)) * m +
            m / 2 * Real.exp (Module.finrank ℝ E) := by ring
    rw [e3]
    linarith [h1, h2, hB]
  calc |splittingLinearAction B (poleShiftedCoordinates y T p) j w.2 w.1|
      ≤ ∫ z, |u z| ∂conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s := by
        rw [hrep]; exact abs_integral_le_integral_abs
    _ ≤ Cw * ∫ z, G z ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s := hA2
    _ ≤ Cw * ((4 * ((W : ℝ) + 4 * pstarLinKappa (Module.finrank ℝ E) * ((W : ℝ) + 1)) +
        Real.exp (Module.finrank ℝ E)) / 2 * m) := by
        rw [hA3]; exact mul_le_mul_of_nonneg_left hfin hCw.le
    _ = winHEConstant (Module.finrank ℝ E) A W * m := by
        rw [hCw_def]; unfold winHEConstant; ring

/-- **(α3-Gen), proved: the pole kernel moves boundedly over half a unit of time, any
dimension.** `centredPoleHalfShift_wasserstein_le` (`CentredChartFamilyPStarRadiusProof.lean:83`)
without `finrank E = 4`: two-sided `r_Rm(p, T) ≥ 1` gives `|Ric| ≤ 16 n² / 9` on
`B_T(p, 3/4) × [T, T + 1/2]` (`n = finrank E`), and the uniform worldline estimate (Bamler I,
Proposition 9.5) with the backward `W₁` contraction bounds
`d_{W₁}^{T - 1/2}(ν_{p, T}, ν_{p, T + 1/2})` by a constant depending on `n` only. -/
theorem centredPoleHalfShiftGen_wasserstein_le [NeZero (Module.finrank ℝ E)] :
    ∃ C₀ : ℝ, ∀ (X : ClosedUnitRicciSource.{u} E) (p : X.data.M) (T δ : ℝ), 0 < δ →
      δ ≤ 1 / 100 → Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular →
      X.kernelStart ≤ splittingStart T δ 1 → T + 100 ≤ X.time →
      ENNReal.ofReal 1 ≤ curvatureRadius X.data.S p T →
      ∀ (s t : ℝ), s = T - 1 / 2 → t = T + 1 / 2 →
      ∀ (has : X.kernelStart ≤ s) (h₁ : s ≤ T) (h₂ : T ≤ X.time) (h₃ : s ≤ t)
        (h₄ : t ≤ X.time),
      (riemannianWassersteinOne (X.data.S.base.metric s)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has h₁ h₂ p)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has h₃ h₄
          p)).toReal ≤ C₀ := by
  refine ⟨Transport.localWorldlineUniformConstant (Module.finrank ℝ E) (3 / 4)
    (16 * (Module.finrank ℝ E : ℝ) ^ 2 / 9) (1 / 2) * 1, ?_⟩
  intro X p T δ hδ hδ1 hreg hks htime hcurv s t hs ht has h₁ h₂ h₃ h₄
  subst hs ht
  have hδinv : 100 ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith
  have hae : splittingStart T δ 1 = T - δ⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hab : splittingStart T δ 1 < T + 100 := by rw [hae]; linarith
  have hK : IsEvolvingHeatKernel X.data.S.base.metric (splittingStart T δ 1) (T + 100)
      X.kernel := X.isKernel_restrict hks hab htime hreg
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric (splittingStart T δ 1) (T + 100) :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular :=
    Ioo_subset_Icc_self.trans hreg
  have hcar : Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.carrier :=
    hreg.trans X.domain.regular_subset
  have has' : splittingStart T δ 1 ≤ T - 1 / 2 := by rw [hae]; linarith
  have haT : splittingStart T δ 1 ≤ T := by rw [hae]; linarith
  have hSR : ∀ q ∈ Ioo (T - 1 / 2) T, ∀ (x : X.data.M) (ξ : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (X.data.S.base.metric q) x ξ ξ ≤
        deriv (fun u => (X.data.S.base.metric u).inner x ξ ξ) q := by
    intro q hq x ξ
    have hqreg : q ∈ X.domain.regular := hreg ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hh := (metricDerivAt X.data.S X.data.isSolution ⟨q, hqreg⟩ x ξ ξ).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hmono := hK.wassersteinOne_two_poles_toReal_mono hg has' (by linarith : T - 1 / 2 ≤ T)
    le_rfl (by linarith : T ≤ T + 100) (by linarith : T ≤ T + 1 / 2)
    (by linarith : T + 1 / 2 ≤ T + 100) hSR p p
  rw [conjugateKernelProbability_self] at hmono
  have hRic : ∀ t ∈ Icc T (T + 1 / 2), ∀ y : X.data.M,
      riemannianEDistOf (X.data.S.base.metric T) p y < ENNReal.ofReal (3 / 4 * 1) →
        Real.sqrt (normSq0S (X.data.S.base.metric t) y 2 (X.data.S.ricciAt t y)) ≤
          16 * (Module.finrank ℝ E : ℝ) ^ 2 / 9 / 1 ^ 2 := by
    intro t ht y hy
    have hRm := RicciFlow.Bamler.Regularity.riemann_norm_le_of_curvatureRadius_lower_bound
      X.data.S one_pos hcurv (show (3 / 4 : ℝ) ∈ Ioo 0 1 by norm_num)
      (hcar ⟨haT.trans ht.1, by linarith [ht.2]⟩) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (y := y) (by rw [mul_one] at hy; exact hy)
    have hRc := RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
      X.data.S.base.metric X.domain t y
    rw [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq] at hRc
    calc Real.sqrt (normSq0S (X.data.S.base.metric t) y 2 (X.data.S.ricciAt t y))
        ≤ (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (normSq0S (X.data.S.base.metric t) y 4
          (metricRm04At (X.data.S.base.metric t) y)) := hRc
      _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (3 / 4 : ℝ)⁻¹ ^ 2 := by gcongr
      _ = 16 * (Module.finrank ℝ E : ℝ) ^ 2 / 9 / 1 ^ 2 := by ring
  have hW := Transport.kernel_worldline_moment_le_uniform X.data.S X.data.isSolution
    (a₀ := splittingStart T δ 1) (b₀ := T + 100) (a := T) (b := T + 1 / 2) (t₀ := T) one_pos
    (by norm_num : (0 : ℝ) < 3 / 4)
    (by positivity : (0 : ℝ) ≤ 16 * (Module.finrank ℝ E : ℝ) ^ 2 / 9)
    (by norm_num : (0 : ℝ) < 1 / 2) hcar hflow hg haT (by linarith)
    ⟨le_rfl, by linarith⟩ (by norm_num) p hRic X.kernel hK (T + 1 / 2)
    ⟨by linarith, le_rfl⟩
  rw [riemannianWassersteinOne_comm] at hW
  exact hmono.trans hW

/-- **(α3w-Gen), proved: the pole shift at an earlier base time, any dimension.** As
`centredPoleShift_window_le` (`CentredWindowChartPStarRadiusChildren.lean:73`): the backward `W₁`
contraction from `T - 1/2` down to `s ∈ [T - δ⁻¹, T - 1/2]`, then
`centredPoleHalfShiftGen_wasserstein_le`. -/
theorem centredPoleShiftGen_window_le [NeZero (Module.finrank ℝ E)] :
    ∃ C₀ : ℝ, ∀ (X : ClosedUnitRicciSource.{u} E) (p : X.data.M) (T δ : ℝ), 0 < δ →
      δ ≤ 1 / 100 → Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular →
      X.kernelStart ≤ splittingStart T δ 1 → T + 100 ≤ X.time →
      ENNReal.ofReal 1 ≤ curvatureRadius X.data.S p T →
      ∀ s : ℝ, splittingStart T δ 1 ≤ s → s ≤ T - 1 / 2 →
      ∀ (has : X.kernelStart ≤ s) (h₁ : s ≤ T) (h₂ : T ≤ X.time) (h₃ : s ≤ T + 1 / 2)
        (h₄ : T + 1 / 2 ≤ X.time),
      (riemannianWassersteinOne (X.data.S.base.metric s)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has h₁ h₂ p)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has h₃ h₄
          p)).toReal ≤ C₀ := by
  obtain ⟨C₀, hC₀⟩ := centredPoleHalfShiftGen_wasserstein_le (E := E)
  refine ⟨C₀, ?_⟩
  intro X p T δ hδ hδ1 hreg hks htime hcurv s hss hsT has h₁ h₂ h₃ h₄
  have hδinv : 100 ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith
  have hae : splittingStart T δ 1 = T - δ⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hab : splittingStart T δ 1 < T + 100 := by rw [hae]; linarith
  have hK : IsEvolvingHeatKernel X.data.S.base.metric (splittingStart T δ 1) (T + 100)
      X.kernel := X.isKernel_restrict hks hab htime hreg
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric (splittingStart T δ 1) (T + 100) :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hSR : ∀ q ∈ Ioo s (T - 1 / 2), ∀ (x : X.data.M) (ξ : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (X.data.S.base.metric q) x ξ ξ ≤
        deriv (fun u => (X.data.S.base.metric u).inner x ξ ξ) q := by
    intro q hq x ξ
    have hqreg : q ∈ X.domain.regular := hreg ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hh := (metricDerivAt X.data.S X.data.isSolution ⟨q, hqreg⟩ x ξ ξ).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hmono := hK.wassersteinOne_two_poles_toReal_mono hg hss hsT
    (by linarith : T - 1 / 2 ≤ T) (by linarith : T ≤ T + 100)
    (by linarith : T - 1 / 2 ≤ T + 1 / 2) (by linarith : T + 1 / 2 ≤ T + 100) hSR p p
  exact hmono.trans (hC₀ X p T δ hδ hδ1 hreg hks htime hcurv (T - 1 / 2) (T + 1 / 2) rfl rfl
    (hks.trans (hss.trans hsT)) (by linarith) h₂ (by linarith) h₄)

end RicciFlow.Bamler.Structure

end RowGen

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The statements -/

/-- **The coordinate sup bound in dimension `n` on the past window `(a, 0)`** (port of
`CentredWindowChartCoordSupStatement`, `CentredPastWindowLocalLimitChildren.lean:67`; Bamler III
`Lem_splitting_map_HE_control_beyond`, lines 6454–6488, used at line 7129). For the rows
`pastLimitRow` (pointed at `(pᵢ, sᵢ + 1/2)`), a window `a < 0` and glued maps `Dg` of Theorem 9.31
along the whole sequence on `(a, 0)`, on every compact `S ⊆ ℛ*` the normalized coordinates
`Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))_j(Tᵢ + t(x), Dg.map i x)` are eventually bounded uniformly in `i`.
The case `a = -1` is `CentredChartFamilyCoordSupStatementGen`
(`centredChartFamilyCoordSupGen_of_window`).

*`n = 4` proof.* `centredWindowChartCoordSup`
(`CentredWindowRowKernelShiftAnyWindowProof.lean:128`).
*Paper check.* `n = 2`: `Fin 0`, no `j`, vacuous. `n = 3`: one coordinate, the same HE control.
Not vacuous: flat static rows, identity maps, linear `y`. `Cb` depends on `j`, `S`, `a` and the
data, not on `i` or `x`; whole sequence, through `Dg.point_tendsto`. -/
def CentredWindowChartCoordSupStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C → ∀ (a : ℝ) (M : ℕ), a < 0 →
    Setting (limitRowWindow (h.pastLimitRow Y hent) φ R M a)
      (limitRowWindowCorrespondence (h.pastLimitRow Y hent) φ R C M a) (∅ ∩ Ioo a 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M a o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M a o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.pastLimitRow Y hent) φ R M a))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.pastLimitRow Y hent) φ R C M a hI hIn hcompat id)
      (j : Fin (n - 2)) (S : Set R.flow.SpaceTime), IsCompact S →
    S ⊆ limitRowStar (h.pastLimitRow Y hent) φ R C M a hI hIn hcompat →
    ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ S,
      |centredPoleCoordsGen B y s p (φ i) j
        ((h.pastLimitRow Y hent (φ i)).T + (x.time : ℝ)) (Dg.map i x)| ≤ Cb

/-- **Open child (α2w-Gen): the limit-side kernel bound passes to the rows, window `(a, 0)`,
dimension `n`** (port of `CentredWindowRowPoleKernelBoundStatement`,
`CentredWindowChartPStarRadiusChildren.lean:159`; Bamler II Definition 6.10, Theorem 9.31(c)).
If `r ∈ (a, t(S))` and `d_{W₁}^{r}(ν_{o; r}, ν_{x; r}) ≤ Λ₁` on `S` (`o` at time `0`), then
eventually, for all `x ∈ S`, the supplied kernels of `X_{φ i}` satisfy
`d_{W₁}^{sᵢ - 1/2 + a}(ν_{pᵢ, sᵢ + 1/2}, ν_{Dg.map i x, Tᵢ + t(x)}) ≤ Λ₁ + 1`.

*`n = 4` proof.* `centredWindowRowPoleKernelBound_of_anyWindow limitRowMapLocalDistanceAnyWindow`
(`CentredWindowRowPoleKernelBoundProof.lean:165`, 45 lines) over (α2a)
`centredWindowRowPolePointKernelBound` (:75, 90 lines), (α2b) `centredWindowRowKernelLocalShift`
(`CentredWindowRowKernelShiftProof.lean:146`, 110 lines, with `rowTwoPoint_wasserstein_le_ls`,
`CentredRowKernelLocalShiftProof.lean:119`), the slab identity
`centredRowSlab_wassersteinOnePrimal_eq` (`CentredRowPolePointKernelBoundProof.lean:172`, 75 lines),
and `centredWindowRowMapLocalDistance` (:114, 30 lines): all on `CentredPastRows`, about 400
lines in all. Reused unchanged (bare `LimitRow`): `limitRowMapLocalDistanceAnyWindow`,
`limitRowMapLocalDistance`, `centredRowPoleConverges`, `limitToRowKernelWasserstein_le`,
`LimitRow.exists_wassersteinOne_drift_le`. Port: `h.limitRow_shiftStart ↦
pastLimitRow_shiftStart`, `limitRow_tolerance_tendsto ↦ pastLimitRow_tolerance_tendsto`,
`h.inv_ge ↦ h.pastInvGe`, `(z i).time ↦ s i`.
*Paper check.* Dimension-free (only `W₁` of kernels and the glued maps). `n = 2, 3`: same proof.
Not vacuous (flat static rows, identity maps); the slack `+ 1` absorbs the approximation. -/
def CentredWindowRowPoleKernelBoundStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C → ∀ (a : ℝ) (M : ℕ), a < 0 →
    Setting (limitRowWindow (h.pastLimitRow Y hent) φ R M a)
      (limitRowWindowCorrespondence (h.pastLimitRow Y hent) φ R C M a) (∅ ∩ Ioo a 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M a o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M a o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.pastLimitRow Y hent) φ R M a))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.pastLimitRow Y hent) φ R C M a hI hIn hcompat id)
      (S : Set R.flow.SpaceTime), IsCompact S →
    S ⊆ limitRowStar (h.pastLimitRow Y hent) φ R C M a hI hIn hcompat →
    ∀ (r : R.times) (Λ₁ : ℝ≥0), a < (r : ℝ) → (∀ x ∈ S, r < x.time) →
    (∀ o : R.flow.SpaceTime, (o.time : ℝ) = 0 → ∀ x ∈ S,
      ∀ (h₁ : r ≤ o.time) (h₂ : r ≤ x.time),
        wassersteinOnePrimal (R.flow.kernelProbability r o.time h₁ o.point)
          (R.flow.kernelProbability r x.time h₂ x.point) ≤ (Λ₁ : ℝ≥0∞)) →
    ∀ᶠ i in atTop, ∀ x ∈ S, ∀ (σ t : ℝ), σ = s (φ i) - 1 / 2 + a →
      t = (h.pastLimitRow Y hent (φ i)).T + (x.time : ℝ) →
      ∀ (has : (X (φ i)).kernelStart ≤ σ) (h₁ : σ ≤ s (φ i) + 1 / 2)
        (h₂ : s (φ i) + 1 / 2 ≤ (X (φ i)).time) (h₃ : σ ≤ t) (h₄ : t ≤ (X (φ i)).time),
      (riemannianWassersteinOne ((X (φ i)).data.S.base.metric σ)
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₁ h₂ (p (φ i)))
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₃ h₄ (Dg.map i x))).toReal ≤ (Λ₁ : ℝ) + 1

/-! ## The closers -/

/-- **(α-Gen) the uniform `P*`-radius on the window `(a, 0)`, over (α2w-Gen)** (port of
`centredWindowChartPStarRadius_of_rowBound`, `CentredWindowChartPStarRadiusChildren.lean:203`).
(α1w) the time floor `r ∈ (a, t(S))` and `Λ₁` (any metric flow); (α2w-Gen) the row bound and
(α3w-Gen) `centredPoleShiftGen_window_le` at the base time `sᵢ - 1/2 + a`, in the slab once
`δ_{φ i}⁻¹ ≥ 1/2 - a`; `Λ = |C₀| + Λ₁ + 2`. -/
theorem centredWindowChartPStarRadiusGen_of_rowBound {n : ℕ}
    (h2 : CentredWindowRowPoleKernelBoundStatementGen.{u} E n) [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n) {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {s : ℕ → ℝ} {p : ∀ i, (X i).data.M}
    {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {δ D : ℕ → ℝ}
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C) {a : ℝ} {M : ℕ} (ha : a < 0)
    (hSet : Setting (limitRowWindow (h.pastLimitRow Y hent) φ R M a)
      (limitRowWindowCorrespondence (h.pastLimitRow Y hent) φ R C M a) (∅ ∩ Ioo a 0)
      (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow (h.pastLimitRow Y hent) φ R M a)}
    (Dg : LimitRowSpacetimeMapsAlong'' (h.pastLimitRow Y hent) φ R C M a hI hIn hcompat id)
    (S : Set R.flow.SpaceTime) (hSc : IsCompact S)
    (hSsub : S ⊆ limitRowStar (h.pastLimitRow Y hent) φ R C M a hI hIn hcompat) :
    ∃ Λ : ℝ≥0, ∀ᶠ i in atTop, ∀ x ∈ S,
      ((Dg.map i x : (X (φ i)).data.M), (h.pastLimitRow Y hent (φ i)).T + (x.time : ℝ)) ∈
        kernelParabolicNeighborhood (X (φ i)).isKernel (p (φ i), s (φ i)) Λ
          (Real.toNNReal (1 / 2 - a)) (1 / 2) := by
  -- (α1w) the limit side
  have hR : R.times = Iic 0 := hlim.2.1
  have hconc := (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated
  obtain ⟨h0, hsub⟩ := hlim.2.2.2.2.1
  have hSt : ∀ x ∈ S, a < (x.time : ℝ) ∧ (x.time : ℝ) < 0 := by
    intro x hx
    obtain ⟨hsw, -⟩ := hSsub hx
    exact hsw
  obtain ⟨r, hr1, hr0, hrS⟩ := centredWindowLimitPole_time_floor R.flow ha S hSc hSt
  let r' : R.times := ⟨r, by rw [hR]; exact hr0.le⟩
  let t0 : R.times := ⟨0, h0⟩
  obtain ⟨pt⟩ := R.nonempty_slice t0
  have hrt0 : r' ≤ t0 := Subtype.coe_le_coe.1 hr0.le
  obtain ⟨Λ₁, hΛ⟩ := kernelProbability_wassersteinOnePrimal_bounded_of_isCompact R.flow hconc r'
    t0 hrt0 pt S hSc (fun x hx => Subtype.coe_lt_coe.1 (hrS x hx))
  have hΛ₁ : ∀ o : R.flow.SpaceTime, (o.time : ℝ) = 0 → ∀ x ∈ S,
      ∀ (h₁ : r' ≤ o.time) (h₂ : r' ≤ x.time),
        wassersteinOnePrimal (R.flow.kernelProbability r' o.time h₁ o.point)
          (R.flow.kernelProbability r' x.time h₂ x.point) ≤ (Λ₁ : ℝ≥0∞) := by
    rintro ⟨⟨t, ht⟩, q⟩ hot x hx h₁ h₂
    change t = 0 at hot
    subst hot
    have hq : q = pt := @Subsingleton.elim _ hsub q pt
    subst hq
    exact hΛ x hx h₂
  -- (α2w-Gen) the rows, (α3w-Gen) the pole shift
  have hev := h2 hdim hn A X y s p B δ D h Y hent φ R C hlim a M ha hSet hI hIn hcompat
    Dg S hSc hSsub r' Λ₁ hr1 (fun x hx => Subtype.coe_lt_coe.1 (hrS x hx)) hΛ₁
  obtain ⟨C₀, hC₀⟩ := centredPoleShiftGen_window_le (E := E)
  have hδφ : Tendsto (fun i => δ (φ i)) atTop (𝓝 0) := h.tol_tendsto.comp hlim.1.tendsto_atTop
  have hc : 0 < (1 / 2 - a)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨⟨|C₀| + (Λ₁ : ℝ) + 2, by positivity⟩, ?_⟩
  filter_upwards [hev, (tendsto_order.1 hδφ).2 _ hc] with i hi hd x hx
  have hinv : 1 / 2 - a < (δ (φ i))⁻¹ := by
    have := (inv_lt_inv₀ hc (h.tol_pos (φ i))).2 hd
    rwa [inv_inv] at this
  obtain ⟨hsw, -⟩ := hSsub hx
  have hT : (h.pastLimitRow Y hent (φ i)).T = s (φ i) + 1 / 2 := rfl
  have eW : ((Real.toNNReal (1 / 2 - a) : ℝ≥0) : ℝ) = 1 / 2 - a :=
    Real.coe_toNNReal _ (by linarith)
  have e2 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hks := h.kernel_start (φ i)
  have htm := h.pole_after (φ i)
  have hae : splittingStart (s (φ i)) (δ (φ i)) 1 = s (φ i) - (δ (φ i))⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hss : splittingStart (s (φ i)) (δ (φ i)) 1 ≤
      s (φ i) - ((Real.toNNReal (1 / 2 - a) : ℝ≥0) : ℝ) := by
    rw [hae, eW]; linarith
  have hbase : (X (φ i)).kernelStart ≤
      s (φ i) - ((Real.toNNReal (1 / 2 - a) : ℝ≥0) : ℝ) := hks.trans hss
  have hxb : s (φ i) ≤ (X (φ i)).time := by linarith
  have hy : s (φ i) - ((Real.toNNReal (1 / 2 - a) : ℝ≥0) : ℝ) ≤
      (h.pastLimitRow Y hent (φ i)).T + (x.time : ℝ) := by
    rw [eW, hT]; linarith [hsw.1]
  have hyb : (h.pastLimitRow Y hent (φ i)).T + (x.time : ℝ) ≤ (X (φ i)).time := by
    rw [hT]; linarith [hsw.2]
  have hu : (h.pastLimitRow Y hent (φ i)).T + (x.time : ℝ) ≤
      s (φ i) + ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [e2, hT]; linarith [hsw.2]
  refine ⟨hbase, hxb, hy, hyb, hu, ?_⟩
  have hm1 : s (φ i) - ((Real.toNNReal (1 / 2 - a) : ℝ≥0) : ℝ) ≤ s (φ i) + 1 / 2 := by
    rw [eW]; linarith
  have hm2 : s (φ i) + 1 / 2 ≤ (X (φ i)).time := by linarith
  refine (riemannianWassersteinOne_toReal_triangle _ _
    (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
      (X (φ i)).isKernel hbase hm1 hm2 (p (φ i))) _).trans_lt ?_
  refine (add_le_add
    (hC₀ (X (φ i)) (p (φ i)) (s (φ i)) (δ (φ i)) (h.tol_pos _) (h.tol_le _) (h.regular _) hks
      htm (h.centre_radius _) _ hss (by rw [eW]; linarith) hbase _ hxb hm1 hm2)
    (hi x hx _ _ (by rw [eW]; ring) rfl hbase hm1 hm2 hy hyb)).trans_lt ?_
  change C₀ + ((Λ₁ : ℝ) + 1) < |C₀| + (Λ₁ : ℝ) + 2
  linarith [le_abs_self C₀]

/-- **The window-`a` coordinate sup bound in dimension `n`, over (α2w-Gen)** (port of
`centredWindowChartCoordSup_of_pstarRadius`, `CentredWindowChartCoordSupProof.lean:113`): `Λ`
from (α-Gen); eventually `δ_{φ i} < (2 (4 κ (1 + Λ)² (W + 1) + W + 2))⁻¹`, `W = 1/2 - a`; the
proved (β-Gen) `abs_centredCoord_le_winHEGen` on the row `X (φ i)` gives `C(A, W) (1 + Λ)`. -/
theorem centredWindowChartCoordSupGen_of_rowBound {n : ℕ}
    (h2 : CentredWindowRowPoleKernelBoundStatementGen.{u} E n) :
    CentredWindowChartCoordSupStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim a M ha hSet hI hIn hcompat Dg j S hSc
    hSsub
  obtain ⟨Λ, hΛ⟩ := centredWindowChartPStarRadiusGen_of_rowBound h2 hdim hn h Y hent hlim ha
    hSet Dg S hSc hSsub
  set W : ℝ≥0 := Real.toNNReal (1 / 2 - a) with hW
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  have hc : 0 < 1 / (2 * (4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2) *
      ((W : ℝ) + 1) + W + 2)) := by
    have : 0 ≤ pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ 4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2) *
        ((W : ℝ) + 1) := by positivity
    exact div_pos one_pos (by linarith [W.coe_nonneg])
  have hδφ : Tendsto (fun i => δ (φ i)) atTop (𝓝 0) := h.tol_tendsto.comp hlim.1.tendsto_atTop
  refine ⟨winHEConstant (Module.finrank ℝ E) A W * (1 + Λ), ?_⟩
  filter_upwards [hΛ, (tendsto_order.1 hδφ).2 _ hc] with i hi hd x hx
  have hinv := (inv_lt_inv₀ hc (h.tol_pos (φ i))).2 hd
  rw [one_div, inv_inv] at hinv
  exact (X (φ i)).abs_centredCoord_le_winHEGen (h.tol_pos _) (h.tol_le _) hinv.le
    (h.regular _) (h.kernel_start _) (h.pole_after _) (h.smooth _) (h.heat _)
    (h.entropy_lower _) (h.split _) j (hi x hx)

/-- **The chart-family coordinate sup bound (J184 child (a2-i)) is the window `a = -1` case.** -/
theorem centredChartFamilyCoordSupGen_of_window {n : ℕ}
    (hw : CentredWindowChartCoordSupStatementGen.{u} E n) :
    CentredChartFamilyCoordSupStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim M hSet hI hIn hcompat Dg j S hSc hSsub
  exact hw hdim hn A X y s p B δ D h Y hent φ R C hlim (-1) M (by norm_num) hSet hI hIn
    hcompat Dg j S hSc hSsub

/-- **`CentredChartFamilyCoordSupStatementGen` over the single open child (α2w-Gen).** -/
theorem centredChartFamilyCoordSupGen_of_rowBound {n : ℕ}
    (h2 : CentredWindowRowPoleKernelBoundStatementGen.{u} E n) :
    CentredChartFamilyCoordSupStatementGen.{u} E n :=
  centredChartFamilyCoordSupGen_of_window (centredWindowChartCoordSupGen_of_rowBound h2)

end RicciFlow.Bamler.Structure
