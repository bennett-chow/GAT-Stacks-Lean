/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPolePastLaplacianBoundGenSplit
import RicciFlow.Bamler.Structure.PoleInteriorHessianEstimateProof
import RicciFlow.Bamler.Structure.CentredChartFamilyCoordSupChildren
import RicciFlow.Bamler.Structure.CentredFlatCorePStarProof
import RicciFlow.Bamler.Structure.CentredPolePastLaplacianBoundProof
import RicciFlow.Bamler.Structure.CentredFlatCoreJetBoundsProof

/-! # (L1) The pole cylinder sup bound in dimension `n`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_splitting_map_HE_control_beyond`
(TeX line 6454, proof l.6476–6489) and the step "`|y⃗ᵢ| ≤ C` on `P(xᵢ, 0; 1)`" (TeX line 6512,
via HK `HKCorPnbhdinPstar` / `Cor_P_sub_Pvar`(a)). Job J126.

`centredPoleCylinderSupBoundGen` proves `CentredPoleCylinderSupBoundStatementGen`
(`CentredPolePastLaplacianBoundGenSplit.lean`, (L1)) for every `n`:

* `ClosedUnitRicciSource.abs_centredCoord_le_pstarHalfGen`: the proved `±1/2`-window row bound
  `abs_centredCoord_le_pstarHalf` (`CentredChartFamilyCoordSupChildren.lean`) for `d`
  coordinates; the proof is copied with `Fin 2 ↦ Fin d` (as `HLimGenPolePStarLinearBound.lean`
  did for the `±1/8` window), the dimension entering only through `Module.finrank ℝ E`.
* `mem_kernelParabolicNeighborhood_half_of_local_ricci`: the `σ ≤ 0` branch of
  `mem_kernelParabolicNeighborhood_of_local_ricci` (`CentredFlatCorePStarProof.lean`) on the
  window `P*(p, T; A, 1/2, 1/2)`, base time `T - 1/2`: the `W₁` triangle, monotonicity of `W₁`
  under the conjugate heat flow and the terminal worldline moment bound.
* `ClosedUnitRicciSource.mem_pstarHalf_of_curvatureRadius`: `r_Rm(p, T) ≥ 1` gives
  `|Ric| ≤ 4 n² / (3/2)²` on `B(p, T, 3/4) × [T - 9/16, T + 9/16]`, so the cylinder
  `{d_T(p, x) < 1/2} × [T - 1/4, T]` lies in one `P*(p, T; Λ*, 1/2, 1/2)`, `Λ*` depending on
  `n` only.

Corollaries: `centredPolePastLaplacianBoundGen` (L1 + L2 `poleInteriorHessianEstimate` + L3) and
node (5) `centredPastLinearCoordinatesGen_of_charts` over A1-Gen only.

*`n = 4` note.* `CentredPolePastLaplacianBoundStatement` is proved at `n = 4` by
`centredPolePastLaplacianBound_of_interior caloricLaplacianInteriorBound`
(`CentredPolePastLaplacianBoundProof.lean`, `CaloricLaplacianInteriorBoundProof.lean`).

No chart, `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer or all-`Δ` input is used; the
`WorkingAssumptionStatement` and fiber floor premises are binders of the frozen statement only.
-/

set_option autoImplicit false
noncomputable section

universe u uE

/-! ## The `±1/2` row bound for `d` coordinates -/

section RowHalfGen

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **`Lem_splitting_map_HE_control_beyond` on one row, window `±1/2`, `d` coordinates.**
The proof of `ClosedUnitRicciSource.abs_centredCoord_le_pstarHalf` with `Fin 2 ↦ Fin d`: if
`δ⁻¹ ≥ 2 (4 κ (1 + Λ)² + 2)`, then `|B(y - y(p, T))| ≤ C(A) (1 + Λ)` on
`P*(p, T; Λ, 1/2, 1/2)`, with `C(A) = pstarHalfConstant (finrank E) A`. -/
theorem ClosedUnitRicciSource.abs_centredCoord_le_pstarHalfGen {d : ℕ}
    [NeZero (Module.finrank ℝ E)]
    (X : ClosedUnitRicciSource.{u} E) {A δ T : ℝ} {p : X.data.M}
    {y : Fin d → ℝ → X.data.M → ℝ} {B : Matrix (Fin d) (Fin d) ℝ} {Λ : ℝ≥0}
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
    (j : Fin d) {w : X.data.M × ℝ}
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

end RowHalfGen

set_option maxSynthPendingDepth 3

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure

/-! ## The past half-window transport bound -/

/-- The constant of the terminal worldline moment bound over a backward time `1/2`, with a
Ricci bound `Λ` on balls of radius `R`. -/
def pstarHalfWindowConstant (n : ℕ) (R Λ : ℝ) : ℝ :=
  localKernelLocationConstant n (R / Real.sqrt (1 / 2)) (Λ * (1 / 2)) * Real.sqrt (1 / 2)

theorem pstarHalfWindowConstant_nonneg (n : ℕ) {R : ℝ} (hR : 0 < R) (Λ : ℝ) :
    0 ≤ pstarHalfWindowConstant n R Λ :=
  mul_nonneg (localKernelLocationConstant_pos n (by positivity)).le (Real.sqrt_nonneg _)

section GenericHalf

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Transport of past points into `P*(p, T; A, 1/2, 1/2)` under a local Ricci bound.** On a
Ricci flow with a kernel on `[a, b] ⊇ [T - 1, T + 1]` (regular there), if `d_T(p, x) ≤ d` and
`|Ric| ≤ Λ` on the time-`T` ball `B(x, T, R)` over `[T - 1/2, T]`, then for `σ ∈ [-1/2, 0]`
the point `(x, T + σ)` lies in `P*(p, T; A, 1/2, 1/2)` whenever `d + C(R, Λ) < A`. The
`σ ≤ 0` branch of `mem_kernelParabolicNeighborhood_of_local_ricci` with base time `T - 1/2`. -/
theorem mem_kernelParabolicNeighborhood_half_of_local_ricci {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    {T : ℝ} (ha : a ≤ T - 1) (hb : T + 1 ≤ b) (hreg : Icc (T - 1) (T + 1) ⊆ D.regular)
    {p x : M} {σ d R Λ : ℝ} {A : ℝ≥0} (hR : 0 < R) (hΛ : 0 ≤ Λ) (hd0 : 0 ≤ d)
    (hσ : σ ∈ Icc (-1 / 2 : ℝ) 0)
    (hd : riemannianEDistOf (S.base.metric T) p x ≤ ENNReal.ofReal d)
    (hRic : ∀ s ∈ Icc (T - 1 / 2) T, ∀ y,
      riemannianEDistOf (S.base.metric T) x y < ENNReal.ofReal R →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ Λ)
    (hA : d + pstarHalfWindowConstant (Module.finrank ℝ E) R Λ < A) :
    (x, T + σ) ∈ kernelParabolicNeighborhood hK (p, T) A (1 / 2) (1 / 2) := by
  let g := S.base.metric
  have e2 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hgT := hS.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hK' : IsEvolvingHeatKernel g (T - 1 / 2) (T + 1) K :=
    hK.restrict_of_collar hgT ha (by linarith) (by linarith) hb
  have hreg2 : Icc (T - 1 / 2) (T + 1) ⊆ D.regular :=
    fun s hs => hreg ⟨by linarith [hs.1], hs.2⟩
  have hg' : MetricFamilyLocallySmoothOn g (T - 1 / 2) (T + 1) :=
    hS.smoothMetric.locallySmoothOn_of_subset_regular hreg2
  have hcar : Icc (T - 1 / 2) (T + 1) ⊆ D.carrier := hreg2.trans D.regular_subset
  have hreg' : Ioo (T - 1 / 2) (T + 1) ⊆ D.regular := Ioo_subset_Icc_self.trans hreg2
  have hSR : ∀ r ∈ Ioo (T - 1 / 2) (T + 1), ∀ (z : M) (v : TangentSpace I z),
      -2 * ricciTensor (g r) z v v ≤ deriv (fun u => (g u).inner z v v) r := by
    intro r hr z v
    have hh := (metricDerivAt S hS ⟨r, hreg' hr⟩ z v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hSRle {s τ : ℝ} (hs : T - 1 / 2 ≤ s) (hτ : τ ≤ T + 1) : ∀ r ∈ Ioo s τ, ∀ (z : M)
      (v : TangentSpace I z), -2 * ricciTensor (g r) z v v ≤
        deriv (fun u => (g u).inner z v v) r :=
    fun r hr => hSR r ⟨hs.trans_lt hr.1, hr.2.trans_le hτ⟩
  set s₀ : ℝ := T - ((1 / 2 : ℝ≥0) : ℝ) with hs₀
  have hs₀' : s₀ = T - 1 / 2 := by rw [hs₀, e2]
  set C := pstarHalfWindowConstant (Module.finrank ℝ E) R Λ with hCdef
  have hCpos : 0 < localKernelLocationConstant (Module.finrank ℝ E) (R / Real.sqrt (1 / 2))
      (Λ * (1 / 2)) := localKernelLocationConstant_pos _ (by positivity)
  have has0 : T - 1 / 2 ≤ s₀ := by linarith
  have hs0T : s₀ ≤ T := by linarith
  have hTb : T ≤ T + 1 := by linarith
  have hs0σ : s₀ ≤ T + σ := by linarith [hσ.1]
  have hσb : T + σ ≤ T + 1 := by linarith [hσ.2]
  have hσT : T + σ ≤ T := by linarith [hσ.2]
  have htri := riemannianWassersteinOne_toReal_triangle (g s₀)
    (conjugateKernelProbability g K hK' has0 hs0T hTb p)
    (conjugateKernelProbability g K hK' has0 hs0T hTb x)
    (conjugateKernelProbability g K hK' has0 hs0σ hσb x)
  have hP1 := hK'.wassersteinOne_two_poles_toReal_mono hg' has0 hs0T le_rfl hTb le_rfl hTb
    (hSRle has0 hTb) p x
  rw [conjugateKernelProbability_self, conjugateKernelProbability_self,
    riemannianWassersteinOne_dirac_dirac] at hP1
  have hP1' := hP1.trans (ENNReal.toReal_le_of_le_ofReal hd0 hd)
  have hP2 : (riemannianWassersteinOne (g s₀)
      (conjugateKernelProbability g K hK' has0 hs0T hTb x)
      (conjugateKernelProbability g K hK' has0 hs0σ hσb x)).toReal ≤ C := by
    have hm := hK'.wassersteinOne_two_poles_toReal_mono hg' has0 hs0σ hσT hTb le_rfl hσb
      (hSRle has0 hσb) x x
    rw [conjugateKernelProbability_self] at hm
    have hmom := kernel_terminal_worldline_moment_le S hS (a₀ := T - 1 / 2) (b₀ := T + 1)
      (θ := s₀) (b := T) (R := R) (Λ := Λ) (by linarith) hR hΛ hcar hreg' hg' has0 hTb x
      (fun s hs y hy => hRic s ⟨by linarith [hs.1], hs.2⟩ y hy) K hK' (T + σ) ⟨hs0σ, hσT⟩
    rw [show T - s₀ = 1 / 2 by linarith] at hmom
    refine hm.trans (hmom.trans ?_)
    rw [hCdef, pstarHalfWindowConstant]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hσ.1])) hCpos.le
  have key := htri.trans (add_le_add hP1' hP2)
  have hbase : a ≤ s₀ := by linarith
  refine ⟨hbase, by dsimp only; linarith, by dsimp only; linarith,
    by dsimp only; linarith, by dsimp only; rw [e2]; linarith [hσ.2], ?_⟩
  exact key.trans_lt hA

end GenericHalf

/-! ## The pole cylinder lies in one `P*`-neighbourhood -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The Ricci bound `4 n² / (3/2)²` on the curvature-radius cylinder of radius `3/4`. -/
def poleCylRicci (n : ℕ) : ℝ := 4 * (n : ℝ) ^ 2 / (3 / 2) ^ 2

theorem poleCylRicci_nonneg (n : ℕ) : 0 ≤ poleCylRicci n := by
  unfold poleCylRicci
  positivity

/-- The `P*` radius `1/2 + C(1/4, 4 n² / (3/2)²) + 1` of the pole cylinder. -/
def poleCylPStarRadius (n : ℕ) : ℝ≥0 :=
  (1 / 2 + pstarHalfWindowConstant n (1 / 4) (poleCylRicci n) + 1).toNNReal

/-- **The pole cylinder in `P*` under `r_Rm(p, T) ≥ 1`.** On a source regular on
`[T - 1, T + 1]` with its kernel covering it, every `(x, t)` with `d_T(p, x) < 1/2` and
`t ∈ [T - 1/4, T]` lies in `P*(p, T; Λ*, 1/2, 1/2)`, `Λ* = poleCylPStarRadius n`. -/
theorem ClosedUnitRicciSource.mem_pstarHalf_of_curvatureRadius [NeZero (Module.finrank ℝ E)]
    (X : ClosedUnitRicciSource.{u} E) {T : ℝ}
    (hreg : Icc (T - 1) (T + 1) ⊆ X.domain.regular)
    (ha : X.kernelStart ≤ T - 1) (hb : T + 1 ≤ X.time) {p x : X.data.M}
    (hrad : ENNReal.ofReal 1 ≤ curvatureRadius X.data.S p T)
    (hx : riemannianEDistOf (X.data.S.base.metric T) p x < ENNReal.ofReal (1 / 2))
    {t : ℝ} (ht : t ∈ Icc (T - 1 / 4) T) :
    (x, t) ∈ kernelParabolicNeighborhood X.isKernel (p, T)
      (poleCylPStarRadius (Module.finrank ℝ E)) (1 / 2) (1 / 2) := by
  have hcar : Icc (T - 1) (T + 1) ⊆ X.domain.carrier := hreg.trans X.domain.regular_subset
  have hrad' : IsCurvatureRadius X.data.S p T ((3 : ℝ) / 2 / 2) :=
    isCurvatureRadius_of_lt X.data.S (by norm_num)
      (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)) hrad)
  have hsq : ((3 : ℝ) / 2 / 2) ^ 2 = 9 / 16 := by norm_num
  have hRic : ∀ s ∈ Icc (T - 1 / 2) T, ∀ y,
      riemannianEDistOf (X.data.S.base.metric T) x y < ENNReal.ofReal (1 / 4) →
        Real.sqrt (normSq0S (X.data.S.base.metric s) y 2 (X.data.S.ricciAt s y)) ≤
          poleCylRicci (Module.finrank ℝ E) := by
    intro s hs y hy
    have hpy : riemannianEDistOf (X.data.S.base.metric T) p y <
        ENNReal.ofReal ((3 : ℝ) / 2 / 2) :=
      calc riemannianEDistOf (X.data.S.base.metric T) p y
          ≤ riemannianEDistOf (X.data.S.base.metric T) p x +
              riemannianEDistOf (X.data.S.base.metric T) x y :=
            DifferentialGeometry.Toponogov.riemannianEDistOf_triangle _ p x y
        _ < ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4) := ENNReal.add_lt_add hx hy
        _ = ENNReal.ofReal ((3 : ℝ) / 2 / 2) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
    have hst : |s - T| ≤ ((3 : ℝ) / 2 / 2) ^ 2 := by
      rw [hsq, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    exact sqrt_ricci_le_of_isCurvatureRadius_lap X.data.S (ε := 3 / 2) hrad'
      (hcar ⟨by linarith [hs.1], by linarith [hs.2]⟩) hst hpy
  have hA : (1 / 2 : ℝ) + pstarHalfWindowConstant (Module.finrank ℝ E) (1 / 4)
      (poleCylRicci (Module.finrank ℝ E)) <
        (poleCylPStarRadius (Module.finrank ℝ E) : ℝ) := by
    have h0 := pstarHalfWindowConstant_nonneg (Module.finrank ℝ E) (R := 1 / 4) (by norm_num)
      (poleCylRicci (Module.finrank ℝ E))
    unfold poleCylPStarRadius
    rw [Real.coe_toNNReal _ (by linarith)]
    linarith
  have hmem := mem_kernelParabolicNeighborhood_half_of_local_ricci X.data.S X.data.isSolution
    X.isKernel ha hb hreg (by norm_num : (0 : ℝ) < 1 / 4)
    (poleCylRicci_nonneg (Module.finrank ℝ E)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (σ := t - T) ⟨by linarith [ht.1], by linarith [ht.2]⟩ hx.le hRic hA
  have e : T + (t - T) = t := by ring
  rwa [e] at hmem

/-! ## (L1) -/

/-- **(L1) `CentredPoleCylinderSupBoundStatementGen`, proved for every `n`.** With
`Λ* = poleCylPStarRadius n`, eventually `δᵢ⁻¹ ≥ 2 (4 κ (1 + Λ*)² + 2)`; the cylinder lies in
`P*(pᵢ, sᵢ; Λ*, 1/2, 1/2)` (`mem_pstarHalf_of_curvatureRadius`, from `centre_radius`), and
the `±1/2` row bound gives `|Yⱼ| ≤ C(A) (1 + Λ*)` there. -/
theorem centredPoleCylinderSupBoundGen (n : ℕ) :
    CentredPoleCylinderSupBoundStatementGen.{u} E n := by
  intro hdim hn _ A X y s p B δ D hrows j
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  set Λs := poleCylPStarRadius (Module.finrank ℝ E) with hΛs
  refine ⟨pstarHalfConstant (Module.finrank ℝ E) A * (1 + (Λs : ℝ)), ?_⟩
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  have hc : 0 < 1 / (2 * (4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λs : ℝ)) ^ 2) +
      2)) := by
    have : 0 ≤ pstarLinKappa (Module.finrank ℝ E) * (1 + (Λs : ℝ)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    exact div_pos one_pos (by linarith)
  filter_upwards [(tendsto_order.1 hrows.tol_tendsto).2 _ hc] with i hi t ht x hx
  have hinv := (inv_lt_inv₀ hc (hrows.tol_pos i)).2 hi
  rw [one_div, inv_inv] at hinv
  have hT := splittingStart_le_sub_hundred (T := s i) (hrows.tol_pos i) (hrows.tol_le i)
  have hreg : Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hrows.regular i)
  have hmem := (X i).mem_pstarHalf_of_curvatureRadius hreg
    (by linarith [hrows.kernel_start i]) (by linarith [hrows.pole_after i])
    (hrows.centre_radius i) hx ht
  exact (X i).abs_centredCoord_le_pstarHalfGen (hrows.tol_pos i) (hrows.tol_le i) hinv.le
    (hrows.regular i) (hrows.kernel_start i) (hrows.pole_after i) (hrows.smooth i)
    (hrows.heat i) (hrows.entropy_lower i) (hrows.split i) j hmem

/-! ## Corollaries -/

/-- **`CentredPolePastLaplacianBoundStatementGen`, proved for every `n`**: (L1)
`centredPoleCylinderSupBoundGen`, (L2) `poleInteriorHessianEstimate`, (L3) inside
`centredPolePastLaplacianBoundGen_of_children`. -/
theorem centredPolePastLaplacianBoundGen (n : ℕ) :
    CentredPolePastLaplacianBoundStatementGen.{u} E n :=
  centredPolePastLaplacianBoundGen_of_children (centredPoleCylinderSupBoundGen n)
    poleInteriorHessianEstimate

/-- **Node (5) (Gen), the past linear coordinates, over A1-Gen only.** -/
theorem centredPastLinearCoordinatesGen_of_charts {n : ℕ}
    (hA1 : CentredPastFlatLimitChartsStatementGen.{u} E n) :
    CentredPastLinearCoordinatesStatementGen.{u} E n :=
  centredPastLinearCoordinatesGen_of_boundAndCharts (centredPolePastLaplacianBoundGen n) hA1

end RicciFlow.Bamler.Structure
