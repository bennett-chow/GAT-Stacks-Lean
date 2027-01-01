/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastWindowTiedLimitChildren
import RicciFlow.Bamler.Structure.CentredChartFamilyPStarRadiusProof
import RicciFlow.Bamler.Structure.CentredRowPolePointKernelBoundProof
import RicciFlow.Bamler.Structure.CentredLimitPoleKernelBoundProof

/-! # Child (B) of the window tied limit: the local bound of the centred coordinates

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(TeX line 6454, proof lines 6476–6489) and `Lem_conv_P_star` (line 7129); Bamler II,
arXiv:2008.09298v2, Definition 6.10.

`centredPastWindowCoordBound` proves the frozen `CentredPastWindowCoordBoundStatement`
(`CentredPastWindowTiedLimitChildren.lean`). It is the fixed-time case of the space-time bound
`centredPastWindowCoordBound_spacetime`: near a limit point `x` at time `t(x) < -1/2`, the
normalized coordinates at `(xsₙ, Tᵢ + sₙ)` are eventually bounded along every subsequence,
for row points `xsₙ` converging within `C` to a point `x'` of a neighbourhood `U` of `x` at
shifted times `sₙ → t(x')`.

*Route.*
1. (Limit side.) `U` is the past kernel ball of `ν_{o; t(x) - 1}` (`o` the point of the time-`0`
   slice) of radius `Λ₁ > d_{W₁}(ν_{o; t(x) - 1}, ν_{x; t(x) - 1})`, cut to times `< -1/2`
   (`isOpen_pastKernelBall`).
2. (Rows.) The poles converge within `C` along every subsequence (`cwb_poleConverges`); the
   generic `limitToRowKernelWasserstein_le` and `centredRowSlab_wassersteinOnePrimal_eq` bound the
   supplied-kernel `W₁` at row time `Tᵢ + t(x) - 2` by `Λ₁ + 1/2`.
3. (Pole shift.) `cwb_poleShift_le`: from `(pᵢ, zᵢ + 1/2)` to `(pᵢ, zᵢ)` costs `≤ C₀`
   (`centredPoleHalfShift_wasserstein_le` and the backward `W₁` contraction).
4. (HE control.) `ClosedUnitRicciSource.abs_centredCoord_le_cwbWindow`:
   `abs_centredCoord_le_pstarHalf` with the backward window `1/2` replaced by any `W`.

No binder is `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, a Nash transfer,
`prop161_frontier`, `NoncollapsedRFLimit*`, `Box210NullEvery`, `hBoot`, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*`, `CurvatureDecay` or `Thm1550Compactness/TimeInvariant/Product`.
-/

set_option autoImplicit false
noncomputable section

universe u uE

section RowWindow

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- The constant `C(A, W)` of `Lem_splitting_map_HE_control_beyond` on the window `[-W, 1/2]`. -/
def cwbWindowConstant (n : ℕ) (A : ℝ) (W : ℝ≥0) : ℝ :=
  pstarLinCw n A *
    ((4 * ((W : ℝ) + 4 * pstarLinKappa n * ((W : ℝ) + 1)) + Real.exp n) / 2)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **`Lem_splitting_map_HE_control_beyond` on one row, backward window `W`.** As
`ClosedUnitRicciSource.abs_centredCoord_le_pstarHalf`, with `P*(p, T; Λ, W, 1/2)` and the
comparison time `τ = 4 κ (1 + Λ)² (W + 1)`: if `δ⁻¹ ≥ 2 (τ + W + 2)`, then
`|B(y - y(p, T))| ≤ C(A, W) (1 + Λ)` there. -/
theorem ClosedUnitRicciSource.abs_centredCoord_le_cwbWindow [NeZero (Module.finrank ℝ E)]
    (X : ClosedUnitRicciSource.{u} E) {A δ T : ℝ} {p : X.data.M}
    {y : Fin 2 → ℝ → X.data.M → ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ} {Λ W : ℝ≥0}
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
    (j : Fin 2) {w : X.data.M × ℝ}
    (hw : w ∈ kernelParabolicNeighborhood X.isKernel (p, T) Λ W (1 / 2)) :
    |splittingLinearAction B (poleShiftedCoordinates y T p) j w.2 w.1| ≤
      cwbWindowConstant (Module.finrank ℝ E) A W * (1 + Λ) := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have : Nonempty X.data.M := ⟨p⟩
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  have hW0 : (0 : ℝ) ≤ (W : ℝ) := W.coe_nonneg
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
  have hκW : 4 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2) ≤ τ := by
    rw [hτ_def]
    exact le_mul_of_one_le_right (by linarith [sq_nonneg m]) (by linarith)
  have hτm : m ^ 2 ≤ τ := by linarith [sq_nonneg m]
  have hτ4 : 4 ≤ τ := by
    have h := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ pstarLinKappa _) hmsq
    linarith
  have hτW : 4 * ((W : ℝ) + 1) ≤ τ := by
    have h1 : 1 ≤ pstarLinKappa (Module.finrank ℝ E) * m ^ 2 := by linarith
    rw [hτ_def]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤ (W : ℝ) + 1)]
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
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = T - (W : ℝ) - τ := ⟨_, rfl⟩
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
  have hcomp := weighted_kernel_measure_comparison_bound (α₀ := 1 / 4) (α₁ := 0)
    (by norm_num) (by norm_num) (pstarLinR (Module.finrank ℝ E)) A 1 1
    (pstarLinL1 (Module.finrank ℝ E)) (pstarLin_small _) X.data.S X.data.isSolution hK hg
    hflow hcar has hsr hrT ht₁r hTb ht₁b p w.1
    (by rw [hrs]; exact hR)
    (by rw [hrs, NNReal.coe_one, one_mul]; linarith)
    (by
      rw [hrs]
      change w.2 - (T - (W : ℝ)) ≤ 1 / (4 * pstarLinKappa _) * τ
      rw [hτ_def, show 4 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2) * ((W : ℝ) + 1) =
          (4 * pstarLinKappa (Module.finrank ℝ E)) * (m ^ 2 * ((W : ℝ) + 1)) by ring,
        ← mul_assoc, one_div_mul_cancel (mul_ne_zero four_ne_zero hκne), one_mul]
      nlinarith [mul_le_mul_of_nonneg_right hmsq (by linarith : (0 : ℝ) ≤ (W : ℝ) + 1)])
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
  have hc (k : Fin 2) : Continuous (y k s) :=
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
    have hi (k : Fin 2) : Integrable (y k s)
        (conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s) :=
      (hc k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm (k : Fin 2) : (∫ z, y k s z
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
        2 * ((W : ℝ) * m ^ 2) +
          2 * (4 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2) * ((W : ℝ) + 1)) := by
      ring
    rw [e2]
    have h3 : (W : ℝ) ≤ (W : ℝ) * m ^ 2 := le_mul_of_one_le_right hW0 hmsq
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
    _ = cwbWindowConstant (Module.finrank ℝ E) A W * m := by
        rw [hCw_def]; unfold cwbWindowConstant; ring

/-- **The pole kernel moves boundedly over half a unit of time, at any earlier base time.**
`centredPoleHalfShift_wasserstein_le` (base time `T - 1/2`) with the backward `W₁` contraction
from `T - 1/2` down to `β ∈ [T - δ⁻¹, T - 1/2]`. -/
theorem cwb_poleShift_le [NeZero (Module.finrank ℝ E)] (hdim : Module.finrank ℝ E = 4) :
    ∃ C₀ : ℝ, ∀ (X : ClosedUnitRicciSource.{u} E) (p : X.data.M) (T δ : ℝ), 0 < δ →
      δ ≤ 1 / 100 → Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular →
      X.kernelStart ≤ splittingStart T δ 1 → T + 100 ≤ X.time →
      ENNReal.ofReal 1 ≤ curvatureRadius X.data.S p T →
      ∀ β : ℝ, splittingStart T δ 1 ≤ β → β ≤ T - 1 / 2 →
      ∀ (has : X.kernelStart ≤ β) (h₁ : β ≤ T) (h₂ : T ≤ X.time) (h₃ : β ≤ T + 1 / 2)
        (h₄ : T + 1 / 2 ≤ X.time),
      (riemannianWassersteinOne (X.data.S.base.metric β)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has h₁ h₂ p)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has h₃ h₄
          p)).toReal ≤ C₀ := by
  obtain ⟨C₀, hC₀⟩ := centredPoleHalfShift_wasserstein_le (E := E) hdim
  refine ⟨C₀, ?_⟩
  intro X p T δ hδ hδ1 hreg hks htime hcurv β hβ hβT has h₁ h₂ h₃ h₄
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
  have hSR : ∀ q ∈ Ioo β (T - 1 / 2), ∀ (x : X.data.M) (ξ : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (X.data.S.base.metric q) x ξ ξ ≤
        deriv (fun u => (X.data.S.base.metric u).inner x ξ ξ) q := by
    intro q hq x ξ
    have hqreg : q ∈ X.domain.regular := hreg ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hh := (metricDerivAt X.data.S X.data.isSolution ⟨q, hqreg⟩ x ξ ξ).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hmono := hK.wassersteinOne_two_poles_toReal_mono hg hβ hβT
    (by linarith : T - 1 / 2 ≤ T) (by linarith : T ≤ T + 100)
    (by linarith : T - 1 / 2 ≤ T + 1 / 2) (by linarith : T + 1 / 2 ≤ T + 100) hSR p p
  have hks' : X.kernelStart ≤ T - 1 / 2 := by linarith
  refine hmono.trans ?_
  exact hC₀ X p T δ hδ hδ1 hreg hks htime hcurv (T - 1 / 2) (T + 1 / 2) rfl rfl hks'
    (by linarith) h₂ (by linarith) h₄

end RicciFlow.Bamler.Structure

end RowWindow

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

/-- **The slab poles converge within `C` along every subsequence** (`centredRowPoleConverges`,
reindexed along `κ`): pair convergence along `κ` (`ConvergesWithinOnCompacts.comp_strictMono`)
and singleton terminal slices. -/
theorem cwb_poleConverges [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    (o : R.flow.SpaceTime) (ho : (o.time : ℝ) = 0) :
    CentredLimitPointsConverge C κ (fun _ => 0) (fun n => (Z (φ (κ n))).p) o := by
  obtain ⟨⟨t0, ht0⟩, po⟩ := o
  change t0 = 0 at ho
  subst ho
  have hmem : ∀ n, (show (Z (φ (κ n))).slabFlow.Slice ⟨0, (Z (φ (κ n))).isGreatest_slab.1⟩ from
      (Z (φ (κ n))).p) ∈ (((Z (φ (κ n))).slabConjugate.probability
        ⟨0, (Z (φ (κ n))).isGreatest_slab.1⟩ :
        Measure ((Z (φ (κ n))).slabFlow.Slice ⟨0, (Z (φ (κ n))).isGreatest_slab.1⟩))).support := by
    intro n
    have hd : (((Z (φ (κ n))).slabConjugate.probability ⟨0, (Z (φ (κ n))).isGreatest_slab.1⟩ :
        Measure ((Z (φ (κ n))).slabFlow.Slice ⟨0, (Z (φ (κ n))).isGreatest_slab.1⟩))) =
        Measure.dirac (show (Z (φ (κ n))).slabFlow.Slice
          ⟨0, (Z (φ (κ n))).isGreatest_slab.1⟩ from (Z (φ (κ n))).p) :=
      MetricFlow.conjugateHeatKernelOfGreatest_probability_self _ _ _
    rw [hd, Measure.mem_support_iff_forall]
    intro U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact one_pos
  let xs : ∀ n, (limitRowFamily Z φ R (some (κ n))).flow.SpaceTime := fun n =>
    ⟨⟨0, (Z (φ (κ n))).isGreatest_slab.1⟩, Subtype.mk (Z (φ (κ n))).p (hmem n)⟩
  refine ⟨xs, fun n => ⟨rfl, rfl⟩, ?_⟩
  have hT : ∀ o : Option ℕ, IsGreatest (limitRowFamily Z φ R (o.map κ)).times 0 := by
    intro o
    cases o with
    | none =>
      change IsGreatest R.times 0
      rw [hZ.2.1]
      exact isGreatest_Iic
    | some n => exact (Z (φ (κ n))).isGreatest_slab
  have hsub : ∀ o : Option ℕ, Subsingleton
      ((limitRowFamily Z φ R (o.map κ)).flow.Slice ⟨0, (hT o).1⟩) := by
    intro o
    cases o with
    | none =>
      obtain ⟨_, hs⟩ := hZ.2.2.2.2.1
      exact hs
    | some n =>
      obtain ⟨_, hs⟩ :=
        MetricFlowPair.hasSingletonSlice_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
          (F := (Z (φ (κ n))).slabFlow) (Z (φ (κ n))).isGreatest_slab
          (show (Z (φ (κ n))).slabFlow.Slice ⟨0, (Z (φ (κ n))).isGreatest_slab.1⟩ from
            (Z (φ (κ n))).p)
      exact hs
  have hconv : ConvergesWithinOnCompacts (fun o => limitRowFamily Z φ R (o.map κ))
      (C.reindex (Option.map κ)) ∅ := hZ.2.2.2.2.2.2.2.comp_strictMono hκ
  let x : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map κ)).flow.Slice ⟨0, (hT o).1⟩ := fun o =>
    match o with
    | none => po
    | some n => (xs n).point
  have h1 := MetricFlowPair.ConvergesWithinOnCompacts.pointConvergesWithin_of_singleton_terminal
    hconv hT hsub x
  refine (pointConvergesWithin_congr
    (X := fun o : Option ℕ => (⟨⟨0, (hT o).1⟩, x o⟩ :
      (limitRowFamily Z φ R (o.map κ)).flow.SpaceTime))
    (Y := extend (P := fun o => limitRowFamily Z φ R (o.map κ)) ⟨⟨0, ht0⟩, po⟩ xs)
    ?_ ∅).1 h1
  funext o
  cases o <;> rfl

/-- **The space-time local bound of the centred coordinates** (Bamler III
`Lem_splitting_map_HE_control_beyond` with `Lem_conv_P_star`). Near a limit point `x` at a time
`< -1/2` there are a neighbourhood `U` and a bound `Cb` such that, along every subsequence `κ`,
for row points `xsₙ` converging within `C` to `x' ∈ U` at shifted times `sₙ → t(x')`, the
normalized coordinates at `(xsₙ, Tᵢ + sₙ)` are eventually `≤ Cb`. -/
theorem centredPastWindowCoordBound_spacetime [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (hlim : IsLimitRowSlabLimit (h.limitRow Y hent) φ R C) (x : R.flow.SpaceTime)
    (hx : (x.time : ℝ) < -1 / 2) :
    ∃ U ∈ 𝓝 x, ∃ Cb : ℝ, ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x' ∈ U, ∀ s : ℕ → ℝ,
      Tendsto s atTop (𝓝 (x'.time : ℝ)) → ∀ xs : ∀ n, (X (φ (κ n))).data.M,
      CentredLimitPointsConverge C κ s xs x' →
      ∀ᶠ n in atTop, ∀ j, |centredPoleCoords B y (fun i => (z i).time) p (φ (κ n)) j
        ((z (φ (κ n))).time + 1 / 2 + s n) (xs n)| ≤ Cb := by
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
  obtain ⟨C₀, hC₀⟩ := cwb_poleShift_le (E := E) hdim
  obtain ⟨W, hWr⟩ : ∃ W : ℝ≥0, (W : ℝ) = 3 / 2 - s₀ := ⟨⟨3 / 2 - s₀, by linarith⟩, rfl⟩
  obtain ⟨Λ, hΛr⟩ : ∃ Λ : ℝ≥0, (Λ : ℝ) = |C₀| + Λ₁ + 2 := ⟨⟨|C₀| + Λ₁ + 2, by positivity⟩, rfl⟩
  refine ⟨U, hUo.mem_nhds hxU, cwbWindowConstant (Module.finrank ℝ E) A W * (1 + Λ), ?_⟩
  intro κ hκ x' hx' sq hsq xs hxs
  obtain ⟨⟨hrx', hW'⟩, hx't⟩ := hx'
  have hx't' : (x'.time : ℝ) < -1 / 2 := hx't
  have hrx'r : s₀ - 1 < (x'.time : ℝ) := hrx'
  obtain ⟨ps, hps, hpsc⟩ := cwb_poleConverges hlim hκ o ho
  obtain ⟨xs', hxs', hxsc'⟩ := hxs
  have hord : (limitRowFamily (h.limitRow Y hent) φ R (none.map κ)).times.OrdConnected := by
    rw [show (limitRowFamily (h.limitRow Y hent) φ R (none.map κ)).times = Iic 0 from
      hlim.2.1]
    exact ordConnected_Iic
  have hev := limitToRowKernelWasserstein_le.{u, u} (C.reindex (Option.map κ))
    (fun t => hlim.2.2.2.2.2.1 t) (fun t => hlim.2.2.2.2.2.2.1 t) hord R.subset o x' ps xs'
    hpsc hxsc' bl rl hro hrx' (by change s₀ - 2 < s₀ - 1; linarith) (Λ₁ : ℝ≥0∞)
    (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal_pos.2 (by norm_num)) hW'.le
  have hsev : ∀ᶠ n in atTop, sq n ∈ Ioo (s₀ - 1) (-1 / 2) :=
    hsq (Ioo_mem_nhds hrx'r hx't')
  have hδφ : Tendsto (fun n => δ (φ (κ n))) atTop (𝓝 0) :=
    h.tendsto.comp (hlim.1.comp hκ).tendsto_atTop
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  have hW0 : (0 : ℝ) ≤ (W : ℝ) := W.coe_nonneg
  have hq0 : 0 ≤ 4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2) *
      ((W : ℝ) + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg _)))
      (by linarith)
  have hc : 0 < 1 / (2 * (4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2) *
      ((W : ℝ) + 1) + W + 2)) :=
    div_pos one_pos (by linarith)
  filter_upwards [hev, hsev, (tendsto_order.1 hδφ).2 _ hc] with n hn hsn hdn j
  have hinv := (inv_lt_inv₀ hc (h.pos (φ (κ n)))).2 hdn
  rw [one_div, inv_inv] at hinv
  have hks := h.kernelStart (φ (κ n))
  have hsa := h.start_add (φ (κ n))
  have htm := h.time (φ (κ n))
  have hss : splittingStart (z (φ (κ n))).time (δ (φ (κ n))) 1 =
      (z (φ (κ n))).time - (δ (φ (κ n)))⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hshift : (h.limitRow Y hent (φ (κ n))).shiftStart ≤ s₀ - 2 := by
    rw [h.limitRow_shiftStart Y hent (φ (κ n))]
    linarith
  let τv : (h.limitRow Y hent (φ (κ n))).slabPair.times := ⟨s₀ - 2, ⟨hshift, by linarith⟩⟩
  have hp0 : ((ps n).time : ℝ) = 0 := (hps n).1
  have hxt : ((xs' n).time : ℝ) = sq n := (hxs' n).1
  have hτ₁ : (τv : ℝ) < (ps n).time := by
    rw [hp0]; change s₀ - 2 < (0 : ℝ); linarith
  have hτ₂ : (τv : ℝ) < (xs' n).time := by
    rw [hxt]; change s₀ - 2 < sq n; linarith [hsn.1]
  have hb := hn τv le_rfl hτ₁.le hτ₂.le
  have hbase : (X (φ (κ n))).kernelStart ≤ (z (φ (κ n))).time - (W : ℝ) := by
    rw [hWr]; linarith
  have hxb : (z (φ (κ n))).time ≤ (X (φ (κ n))).time := by linarith
  have hy : (z (φ (κ n))).time - (W : ℝ) ≤ (z (φ (κ n))).time + 1 / 2 + sq n := by
    rw [hWr]; linarith [hsn.1]
  have hyb : (z (φ (κ n))).time + 1 / 2 + sq n ≤ (X (φ (κ n))).time := by linarith [hsn.2]
  have hm1 : (z (φ (κ n))).time - (W : ℝ) ≤ (z (φ (κ n))).time + 1 / 2 := by linarith
  have hm2 : (z (φ (κ n))).time + 1 / 2 ≤ (X (φ (κ n))).time := by linarith
  have hm0 : (z (φ (κ n))).time - (W : ℝ) ≤ (z (φ (κ n))).time := by linarith
  have heq := CentredPastRows.centredRowSlab_wassersteinOnePrimal_eq h Y hent (φ (κ n)) τv
    (ps n) (xs' n) hτ₁ hτ₂ hτ₁.le hτ₂.le (p (φ (κ n))) (xs n) (hps n).2 (hxs' n).2
    ((z (φ (κ n))).time - (W : ℝ)) ((z (φ (κ n))).time + 1 / 2)
    ((z (φ (κ n))).time + 1 / 2 + sq n)
    (by change _ = (z (φ (κ n))).time + 1 / 2 + (s₀ - 2); rw [hWr]; ring)
    (by rw [hp0, add_zero]) (by rw [hxt]) hbase hm1 hm2 hy hyb
  have hfin2 : ((Λ₁ : ℝ≥0∞) + ENNReal.ofReal (1 / 2)).toReal = (Λ₁ : ℝ) + 1 / 2 := by
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (by norm_num)]
  have hrow : (riemannianWassersteinOne
      ((X (φ (κ n))).data.S.base.metric ((z (φ (κ n))).time - (W : ℝ)))
      (conjugateKernelProbability (X (φ (κ n))).data.S.base.metric (X (φ (κ n))).kernel
        (X (φ (κ n))).isKernel hbase hm1 hm2 (p (φ (κ n))))
      (conjugateKernelProbability (X (φ (κ n))).data.S.base.metric (X (φ (κ n))).kernel
        (X (φ (κ n))).isKernel hbase hy hyb (xs n))).toReal ≤ (Λ₁ : ℝ) + 1 / 2 := by
    rw [← heq, ← hfin2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩)
      hb
  have hpole := hC₀ (X (φ (κ n))) (p (φ (κ n))) (z (φ (κ n))).time (δ (φ (κ n)))
    (h.pos _) (h.le _) (h.regular _) hks htm (h.radius _) ((z (φ (κ n))).time - (W : ℝ))
    (by rw [hss, hWr]; linarith) (by rw [hWr]; linarith) hbase hm0 hxb hm1 hm2
  have hmem : (xs n, (z (φ (κ n))).time + 1 / 2 + sq n) ∈
      kernelParabolicNeighborhood (X (φ (κ n))).isKernel (p (φ (κ n)), (z (φ (κ n))).time)
        Λ W (1 / 2) := by
    refine ⟨hbase, hxb, hy, hyb, ?_, ?_⟩
    · change (z (φ (κ n))).time + 1 / 2 + sq n ≤
        (z (φ (κ n))).time + ((1 / 2 : ℝ≥0) : ℝ)
      have e2 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      rw [e2]; linarith [hsn.2]
    · refine (riemannianWassersteinOne_toReal_triangle _ _
        (conjugateKernelProbability (X (φ (κ n))).data.S.base.metric (X (φ (κ n))).kernel
          (X (φ (κ n))).isKernel hbase hm1 hm2 (p (φ (κ n)))) _).trans_lt ?_
      refine (add_le_add hpole hrow).trans_lt ?_
      rw [hΛr]
      linarith [le_abs_self C₀]
  have hδΛ : 2 * (4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2) *
      ((W : ℝ) + 1) + W + 2) ≤ (δ (φ (κ n)))⁻¹ := hinv.le
  exact (X (φ (κ n))).abs_centredCoord_le_cwbWindow (h.pos _) (h.le _) hδΛ (h.regular _) hks
    htm (h.smooth _) (h.heat _) (h.entropy _) (h.split _) j hmem

variable (E) in
/-- **Child (B), proved: `CentredPastWindowCoordBoundStatement`**, the fixed-time case
`sₙ = t(x')` of `centredPastWindowCoordBound_spacetime`. -/
theorem centredPastWindowCoordBound : CentredPastWindowCoordBoundStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim x _ hx
  obtain ⟨U, hU, Cb, hb⟩ := centredPastWindowCoordBound_spacetime hdim A X e y w T₀ L z p B δ D
    h Y hent φ R C hlim x hx
  exact ⟨U, hU, Cb, fun κ hκ x' hx' xs hxs => hb κ hκ x' hx' (fun _ => x'.time)
    tendsto_const_nhds xs hxs⟩

end RicciFlow.Bamler.Structure
