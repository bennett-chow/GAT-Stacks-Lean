/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartFamilyJetBoundChildren
import RicciFlow.Bamler.Structure.CentredPolePStarLinearBoundProof

/-! # Child (a2-i), the `C⁰` bound of the chart coordinates, over the `P*`-radius child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_splitting_map_HE_control_beyond`
(line 6454, proof l.6476–6489), used in the proof of `Lem_improve_rrm_10` (line 7129); the
`P*`-parabolic neighbourhoods of `subsec_parabo_nbhd` (line 1769).

`centredChartFamilyCoordSup_of_pstarRadius` proves the frozen
`CentredChartFamilyCoordSupStatement` (`CentredChartFamilyJetBoundChildren.lean`) over:

* (α) `CentredChartFamilyPStarRadiusStatement` (**open**): along the whole sequence, the row
  points `(Dg.map i x, Tᵢ + t(x))`, `x` in a compact subset of `ℛ*`, eventually lie in one
  `P*(pᵢ, zᵢ; Λ, -1/2, 1/2)` of the supplied kernel;
* (β) `ClosedUnitRicciSource.abs_centredCoord_le_pstarHalf` (**proved here**, row level, no
  limit): `Lem_splitting_map_HE_control_beyond` on `P*(p, T; Λ, -1/2, 1/2)`, the bound
  `|B(y - y(p, T))| ≤ C(A) (1 + Λ)` once `δ⁻¹ ≥ 2 (4 κ (1 + Λ)² + 2)`. It is the proved
  `ClosedUnitRicciSource.abs_centredCoord_le_pstarLinear` (window `±1/8`,
  `CentredPolePStarLinearBoundProof.lean`) with the window widened to `±1/2` (the row times
  `zᵢ + 1/2 + t`, `t ∈ (-1, 0)`, fill `(zᵢ - 1/2, zᵢ + 1/2)`) and the comparison time
  `τ = 4 κ (1 + Λ)²` instead of `κ (1 + Λ)²`, so that the later gap `1 ≤ L₁ τ = (1 + Λ)²`.

The assembly uses `StrictMono φ` (`IsLimitRowSlabLimit`) for `δ_{φ i} → 0`, and the row fields
`CentredPastRows.{pos, le, regular, kernelStart, time, smooth, heat, entropy, split}`.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity, `prop161_frontier`,
`cor162_canonical_frontier`, all-`φ` or all-`Δ` binder, 15.80 Gen file, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section

universe u uE

section RowHalf

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- The constant `C(A)` of `Lem_splitting_map_HE_control_beyond` on the `±1/2` window. -/
def pstarHalfConstant (n : ℕ) (A : ℝ) : ℝ :=
  pstarLinCw n A * ((4 * (1 / 2 + 4 * pstarLinKappa n) + Real.exp n) / 2)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **Child (β), proved: `Lem_splitting_map_HE_control_beyond` on one row, window `±1/2`.**
Bamler III, `RF-30-arxiv-2.tex` line 6454 (proof l.6476–6489), with `Prop_inheriting_bounds`
(l.2586), `Prop_int_ealphaf` (l.2192) and `Prop_properties_splitting_map` (l.3824). One closed
Ricci flow `X`, heat solutions `y` on `[T - δ⁻¹, T + 1]`, `-A ≤ 𝒩_{p,T}(δ⁻¹)`, and
`B(y - y(p, T))` a strong `(2, δ, 1)`-splitting map at `(p, T)`. If
`δ⁻¹ ≥ 2 (4 κ (1 + Λ)² + 2)`, then `|B(y - y(p, T))| ≤ C(A) (1 + Λ)` on
`P*(p, T; Λ, -1/2, 1/2)`.

*Route.* As `abs_centredCoord_le_pstarLinear`: `s = T - 1/2 - τ`, `τ = 4 κ (1 + Λ)²`; the
reproduction formula, the weighted comparison `dν_{w; s} ≤ C_w e^{f₀/4} dν_{p,T; s}` (later gap
`t₁ - (T - 1/2) ≤ 1 ≤ L₁ τ`), Young, the second moment `∫ Y² ≤ 4 (T - s)` and `∫ e^{f₀/2} ≤ eⁿ`.
Size: about 320 lines (this proof).

*Refute note.* Not vacuous: flat `ℝ² × T²`, linear `y`, `B = 1` (`|Y| ≤ d ≤ Λ + O(1)`). The
neighbourhood is the clipped one of the supplied kernel; `W₁` is finite on a compact row. The
constant does not depend on `Λ` except through the factor `1 + Λ`. -/
theorem ClosedUnitRicciSource.abs_centredCoord_le_pstarHalf [NeZero (Module.finrank ℝ E)]
    (X : ClosedUnitRicciSource.{u} E) {A δ T : ℝ} {p : X.data.M}
    {y : Fin 2 → ℝ → X.data.M → ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ} {Λ : ℝ≥0}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (hδΛ : 2 * (4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2) + 2) ≤ δ⁻¹)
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
    (hw : w ∈ kernelParabolicNeighborhood X.isKernel (p, T) Λ (1 / 2) (1 / 2)) :
    |splittingLinearAction B (poleShiftedCoordinates y T p) j w.2 w.1| ≤
      pstarHalfConstant (Module.finrank ℝ E) A * (1 + Λ) := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have : Nonempty X.data.M := ⟨p⟩
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = 1 + (Λ : ℝ) := ⟨_, rfl⟩
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ, τ = 4 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2) := ⟨_, rfl⟩
  rw [← hm_def]
  rw [← hm_def, ← hτ_def] at hδΛ
  have hm1 : 1 ≤ m := by rw [hm_def]; linarith [Λ.coe_nonneg]
  have hm0 : 0 < m := by linarith
  have hmsq : 1 ≤ m ^ 2 := one_le_pow₀ hm1
  have hκm : m ^ 2 ≤ pstarLinKappa (Module.finrank ℝ E) * m ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg m) (by linarith)
  have hτm : m ^ 2 ≤ τ := by
    rw [hτ_def]; linarith [sq_nonneg m]
  have hτ4 : 4 ≤ τ := by
    have h := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ pstarLinKappa _) hmsq
    rw [hτ_def]; linarith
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
  have hrT : T - ((1 / 2 : ℝ≥0) : ℝ) ≤ T := by rw [e8]; linarith
  have ht₁r : T - ((1 / 2 : ℝ≥0) : ℝ) ≤ w.2 := hy1
  have ht₁T : w.2 ≤ T + 1 / 2 := by
    have h : w.2 ≤ T + ((1 / 2 : ℝ≥0) : ℝ) := hu1
    rwa [e8] at h
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = T - 1 / 2 - τ := ⟨_, rfl⟩
  have hsr : s < T - ((1 / 2 : ℝ≥0) : ℝ) := by rw [e8]; linarith
  have hrs : T - ((1 / 2 : ℝ≥0) : ℝ) - s = τ := by rw [e8]; linarith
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
  have hΛτ : (Λ : ℝ) ≤ ((1 : ℝ≥0) : ℝ) * Real.sqrt (T - ((1 / 2 : ℝ≥0) : ℝ) - s) := by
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
    (by rw [hrs, NNReal.coe_one, one_mul, e8]; linarith)
    (by
      rw [hrs]
      change w.2 - (T - ((1 / 2 : ℝ≥0) : ℝ)) ≤ 1 / (4 * pstarLinKappa _) * τ
      rw [e8, hτ_def, show 1 / (4 * pstarLinKappa (Module.finrank ℝ E)) *
        (4 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2)) = m ^ 2 by
          rw [show 4 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2) =
            (4 * pstarLinKappa (Module.finrank ℝ E)) * m ^ 2 by ring, ← mul_assoc,
            one_div_mul_cancel (mul_ne_zero four_ne_zero hκne), one_mul]]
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
  have hTs : T - s = 1 / 2 + τ := by linarith
  have hB : 1 / (2 * m) * (4 * (T - s)) ≤
      2 * (1 / 2 + 4 * pstarLinKappa (Module.finrank ℝ E)) * m := by
    have e : 1 / (2 * m) * (4 * (T - s)) = 2 * (T - s) / m := by field_simp; ring
    rw [e, div_le_iff₀ hm0, hTs, hτ_def]
    have e2 : 2 * (1 / 2 + 4 * pstarLinKappa (Module.finrank ℝ E)) * m * m =
        2 * (1 / 2 + 4 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2)) + (m ^ 2 - 1) := by
      ring
    rw [e2]
    linarith only [hmsq]
  have hfin : 1 / (2 * m) * (∫ z, u z ^ 2 ∂conjugateKernelMeasure X.data.S.base.metric
      X.kernel T p s) + m / 2 * (∫ z, Real.exp (1 / 2 * f z)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) ≤
      (4 * (1 / 2 + 4 * pstarLinKappa (Module.finrank ℝ E)) + Real.exp (Module.finrank ℝ E)) / 2 *
        m := by
    have h1 := mul_le_mul_of_nonneg_left hF4 (by positivity : (0 : ℝ) ≤ 1 / (2 * m))
    have h2 := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ m / 2)
    have e3 : (4 * (1 / 2 + 4 * pstarLinKappa (Module.finrank ℝ E)) +
        Real.exp (Module.finrank ℝ E)) / 2 * m =
          2 * (1 / 2 + 4 * pstarLinKappa (Module.finrank ℝ E)) * m +
            m / 2 * Real.exp (Module.finrank ℝ E) := by ring
    rw [e3]
    linarith [h1, h2, hB]
  calc |splittingLinearAction B (poleShiftedCoordinates y T p) j w.2 w.1|
      ≤ ∫ z, |u z| ∂conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s := by
        rw [hrep]; exact abs_integral_le_integral_abs
    _ ≤ Cw * ∫ z, G z ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s := hA2
    _ ≤ Cw * ((4 * (1 / 2 + 4 * pstarLinKappa (Module.finrank ℝ E)) +
        Real.exp (Module.finrank ℝ E)) / 2 * m) := by
        rw [hA3]; exact mul_le_mul_of_nonneg_left hfin hCw.le
    _ = pstarHalfConstant (Module.finrank ℝ E) A * m := by
        rw [hCw_def]; unfold pstarHalfConstant; ring


end RicciFlow.Bamler.Structure

end RowHalf

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (α): a uniform `P*`-radius for compacta of `ℛ*` along the whole sequence.**
Bamler III, `RF-30-arxiv-2.tex` line 7129 ("locally uniformly bounded on `P*`-parabolic
neighborhoods … due to `Lem_conv_P_star`"), with the `P*` neighbourhoods of line 1769 and
Bamler I (`HK_entropy_estimates`, `HKCorPnbhdinPstar`). In the setting of
`CentredChartFamilyCoordSupStatement`, for a compact `S ⊆ ℛ*` there is one `Λ` with
`(Dg.map i x, Tᵢ + t(x)) ∈ P*(pᵢ, zᵢ; Λ, -1/2, 1/2)` (supplied kernel of `X_{φ i}`, base time
`zᵢ - 1/2`) for all `x ∈ S`, eventually. Here `Tᵢ = zᵢ + 1/2`, so the row time lies in
`(zᵢ - 1/2, zᵢ + 1/2)`.

*Route.* `t(x) ∈ (-1, 0)` gives the time clause. For the distance clause, at the base time
`zᵢ - 1/2` (limit time `-1`): `d_{W₁}(ν_{pᵢ, zᵢ}, ν_{pᵢ, zᵢ + 1/2}) ≤ C(n)` (variance bound
`Var(ν_{x,t;s}) ≤ H_n (t - s)` and `d_{W₁} ≤ √Var` for two kernels at the same point), and
`d_{W₁}(ν_{pᵢ, zᵢ + 1/2}, ν_{Dg.map i x, Tᵢ + t(x)})` at limit time `-1` converges, along the
whole sequence and uniformly on `S`, to the limit distance between the conjugate heat flows
of the base point and of `x` (Theorem 9.31(c), `Dg.point_tendsto`, convergence within `C`),
which is a continuous, hence bounded, function on the compact `S`. Size: beyond 400 lines
(the `W₁` convergence of kernels under `C` and the uniformity on `S`); next split: (α1) the
limit-side bound on `S`, (α2) the convergence of `W₁` distances within `C`, (α3) the variance
step at the pole.

*Refute note.* Not vacuous (flat static rows, identity maps). Junk: `W₁` is read through
`toReal`, finite on compact rows; before `S ⊆ Dg.domain i` the point `Dg.map i x` is
arbitrary, but only an eventual statement is made. Whole sequence, through `Dg.point_tendsto`.
`Λ` depends on `S` and the data, not on `i` or `x`. The base time `zᵢ - 1/2 ≥ zᵢ - δᵢ⁻¹`
lies in the kernel slab (`CentredPastRows.kernelStart`). -/
def CentredChartFamilyPStarRadiusStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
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
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C → ∀ M : ℕ,
    Setting (limitRowWindow (h.limitRow Y hent) φ R M (-1))
      (limitRowWindowCorrespondence (h.limitRow Y hent) φ R C M (-1)) (∅ ∩ Ioo (-1) 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.limitRow Y hent) φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.limitRow Y hent) φ R C M (-1) hI hIn hcompat id)
      (S : Set R.flow.SpaceTime), IsCompact S →
    S ⊆ limitRowStar (h.limitRow Y hent) φ R C M (-1) hI hIn hcompat →
    ∃ Λ : ℝ≥0, ∀ᶠ i in atTop, ∀ x ∈ S,
      ((Dg.map i x : (X (φ i)).data.M), (h.limitRow Y hent (φ i)).T + (x.time : ℝ)) ∈
        kernelParabolicNeighborhood (X (φ i)).isKernel (p (φ i), (z (φ i)).time) Λ
          (1 / 2) (1 / 2)

/-- **`CentredChartFamilyCoordSupStatement` (a2-i) over (α) and the proved (β).** Take `Λ`
from (α); eventually `δ_{φ i} < (2 (4 κ (1 + Λ)² + 2))⁻¹` (`StrictMono φ`, `δ → 0`), and (β)
on the row `X (φ i)` gives `Cb = C(A) (1 + Λ)`. -/
theorem centredChartFamilyCoordSup_of_pstarRadius
    (hrad : CentredChartFamilyPStarRadiusStatement.{u} E) :
    CentredChartFamilyCoordSupStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hSet hI hIn hcompat Dg j S hSc
    hSsub
  obtain ⟨Λ, hΛ⟩ := hrad hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hSet hI hIn
    hcompat Dg S hSc hSsub
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  have hc : 0 < 1 / (2 * (4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2) + 2)) := by
    have : 0 ≤ pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    exact div_pos one_pos (by linarith)
  have hδφ : Tendsto (fun i => δ (φ i)) atTop (𝓝 0) := h.tendsto.comp hlim.1.tendsto_atTop
  refine ⟨pstarHalfConstant (Module.finrank ℝ E) A * (1 + Λ), ?_⟩
  filter_upwards [hΛ, (tendsto_order.1 hδφ).2 _ hc] with i hi hd x hx
  have hinv := (inv_lt_inv₀ hc (h.pos (φ i))).2 hd
  rw [one_div, inv_inv] at hinv
  exact (X (φ i)).abs_centredCoord_le_pstarHalf (h.pos _) (h.le _) hinv.le (h.regular _)
    (h.kernelStart _) (h.time _) (h.smooth _) (h.heat _) (h.entropy _) (h.split _) j (hi x hx)

end RicciFlow.Bamler.Structure
