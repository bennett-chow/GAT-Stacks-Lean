/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSplitSupChildren
import RicciFlow.Bamler.Structure.CentredPolePStarLinearBoundProof
import RicciFlow.Bamler.Structure.CentredLimitPoleKernelBoundProof
import RicciFlow.Bamler.Structure.CentredRowPolePointKernelBoundProof
import RicciFlow.Bamler.Structure.CentredRowMapLocalDistanceProof

/-! # (E-y-i), the `C⁰` bound of the splitting maps along the glued maps, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_splitting_map_HE_control_beyond`
(l.6454, proof l.6476–6489), with `Prop_inheriting_bounds` (l.2586), `Prop_int_ealphaf`
(l.2192) and `Prop_properties_splitting_map` (l.3824); l.7129 (`Lem_conv_P_star`); Bamler II,
arXiv:2008.09298v2, Definition 6.10 and Theorem 9.31(c).

Both children of `WeakBckwdsDevSplitSupChildren.lean` are proved here:

* (HE) `weakBckwdsDevSplitHEControl`: the route of Lane A's
  `ClosedUnitRicciSource.abs_centredCoord_le_pstarLinear`, run backward from the row time `T`
  (window `P*(p, T; Λ, 3, 0)`), for `k` components, with the entropy at the comparison scale
  `3 + τ` obtained from `𝒩_{p,T}(1)` by `pointedNashEntropy_two_scale`;
* (P*) `weakBckwdsDevSplitPStarRadius`: the route of Lane A's `centredChartFamilyPStarRadius`
  on the generic limit-row tools (`kernelProbability_wassersteinOnePrimal_bounded_of_isCompact`,
  `centredRowPoleConverges`, `limitToRowKernelWasserstein_le`, `limitRowMapLocalDistance`,
  `LimitRow.exists_wassersteinOne_drift_le`), at the slab time `-3` of the window.

`weakBckwdsDevSplitSup` is the closed form of `WeakBckwdsDevSplitSupStatement`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open MeasureTheory.ProbabilityMeasure DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Variance RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## The constants -/

/-- The comparison gap `τ = 12 κ (1 + Λ)²`. -/
def splitHETau (n : ℕ) (Λ : ℝ≥0) : ℝ := 12 * (pstarLinKappa n * (1 + (Λ : ℝ)) ^ 2)

/-- The two-scale entropy factor at `τ₁ = 1`, `τ₂ = 3 + τ`, `R₀ = -n / (2 τ₂)`. -/
def splitHEQ (n : ℕ) (τ₂ : ℝ) : ℝ := τ₂ / 1 * (1 - (2 * (-(n : ℝ) / (2 * τ₂)) / n) * (τ₂ - 1))

/-- The entropy constant at the comparison scale. -/
def splitHEEnt (n : ℕ) (A : ℝ) (Λ : ℝ≥0) : ℝ :=
  A + (n : ℝ) / 2 * Real.log (splitHEQ n (3 + splitHETau n Λ))

/-- The final constant. -/
def splitHEConst (n : ℕ) (A : ℝ) (Λ : ℝ≥0) : ℝ :=
  pstarLinCw n (splitHEEnt n A Λ) *
    (1 / (2 * (1 + (Λ : ℝ))) * (4 * (3 + splitHETau n Λ)) +
      (1 + (Λ : ℝ)) / 2 * Real.exp n)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section HE

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **Child (HE), proved.** -/
theorem weakBckwdsDevSplitHEControl : WeakBckwdsDevSplitHEControlStatement.{u} E := by
  intro _ A Λ
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = 1 + (Λ : ℝ) := ⟨_, rfl⟩
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ, τ = splitHETau (Module.finrank ℝ E) Λ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm_def]; linarith [Λ.coe_nonneg]
  have hm0 : 0 < m := by linarith
  have hmsq : 1 ≤ m ^ 2 := one_le_pow₀ hm1
  have hκm : 4 * m ^ 2 ≤ pstarLinKappa (Module.finrank ℝ E) * m ^ 2 :=
    mul_le_mul_of_nonneg_right hκ4 (sq_nonneg m)
  have hτ' : τ = 12 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2) := by
    rw [hτ_def, hm_def]; rfl
  have hτm : 48 * m ^ 2 ≤ τ := by rw [hτ']; linarith
  have hτ48 : 48 ≤ τ := by linarith
  refine ⟨splitHEConst (Module.finrank ℝ E) A Λ, 1 / (2 * (τ + 4)), by positivity, ?_⟩
  intro X k y δ hδ hδ₀ hreg hks hsm hheat hN hY j w hw
  have : Nonempty X.data.M := ⟨X.data.basepoint⟩
  set T := X.time with hT_def
  set p := X.data.basepoint with hp_def
  have hδinv : 2 * (τ + 4) ≤ δ⁻¹ := by
    have h1 := one_div_le_one_div_of_le hδ hδ₀
    rw [one_div_one_div] at h1
    rwa [one_div] at h1
  have hδ1 : δ ≤ 1 / 100 := by
    have h1 : 1 / (2 * (τ + 4)) ≤ 1 / 100 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  -- the slab
  have hae : splittingStart T δ 1 = T - δ⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hab : splittingStart T δ 1 < T := by rw [hae]; linarith
  have hK : IsEvolvingHeatKernel X.data.S.base.metric (splittingStart T δ 1) T X.kernel :=
    X.isKernel_restrict hks hab le_rfl hreg
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric (splittingStart T δ 1) T :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo (splittingStart T δ 1) T ⊆ X.domain.regular :=
    Ioo_subset_Icc_self.trans hreg
  have hcar : Icc (splittingStart T δ 1) T ⊆ X.domain.carrier :=
    hreg.trans X.domain.regular_subset
  -- the neighbourhood
  obtain ⟨hbase, hxb, hy1, hyb, -, hW⟩ := hw
  have e3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have hrT : T - ((3 : ℝ≥0) : ℝ) ≤ T := by rw [e3]; linarith
  have ht₁r : T - ((3 : ℝ≥0) : ℝ) ≤ w.2 := hy1
  have ht₁T : w.2 ≤ T := hyb
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = T - 3 - τ := ⟨_, rfl⟩
  have hsr : s < T - ((3 : ℝ≥0) : ℝ) := by rw [e3]; linarith
  have hrs : T - ((3 : ℝ≥0) : ℝ) - s = τ := by rw [e3]; linarith
  have has : splittingStart T δ 1 ≤ s := by rw [hae]; linarith
  have hsT : s < T := by linarith
  have hst₁ : s < w.2 := by linarith
  have hsa : τ + 5 ≤ s - splittingStart T δ 1 := by rw [hae]; linarith
  have hτpos : 0 < τ := by linarith
  -- scalar curvature at `s`
  have hlow : ∀ z, -(Module.finrank ℝ E : ℝ) / (2 * (s - splittingStart T δ 1)) <
      X.data.S.scalar s z := fun z =>
    scalar_lower_bound_from_earlier_slice X.data.S X.data.isSolution
      (by linarith : splittingStart T δ 1 < s)
      (fun t ht => hcar ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => hflow ⟨ht.1, by linarith [ht.2]⟩) z
  have hlow' : ∀ c : ℝ, 0 < c → c ≤ s - splittingStart T δ 1 → ∀ z,
      -(Module.finrank ℝ E : ℝ) / (2 * c) ≤ X.data.S.scalar s z := by
    intro c hc hcs z
    refine le_trans ?_ (hlow z).le
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hR : ∀ z, pstarLinR (Module.finrank ℝ E) / τ ≤
      metricScalarAt (X.data.S.base.metric s) z := by
    intro z
    have h := hlow' τ hτpos (by linarith) z
    have e2 : pstarLinR (Module.finrank ℝ E) / τ = -(Module.finrank ℝ E : ℝ) / (2 * τ) := by
      unfold pstarLinR; field_simp
    rw [e2]
    exact h
  -- Nash entropy at `s`
  have hNs : -splitHEEnt (Module.finrank ℝ E) A Λ ≤
      pointedNashEntropy X.data.S.base.metric X.kernel s T p := by
    have h2 := pointedNashEntropy_two_scale X.data.S X.data.isSolution hK hg le_rfl hflow hcar
      hn one_pos (by linarith : (1 : ℝ) ≤ 3 + τ) (by rw [hae]; linarith) p
      (R₀ := -(Module.finrank ℝ E : ℝ) / (2 * (3 + τ)))
      (by
        have e : T - (3 + τ) = s := by linarith
        rw [e]
        exact hlow' (3 + τ) (by linarith) (by linarith))
    obtain ⟨-, h2, -⟩ := h2
    have e : T - (3 + τ) = s := by linarith
    rw [e] at h2
    have hNe : X.entropy = pointedNashEntropy X.data.S.base.metric X.kernel (T - 1) T p := rfl
    have h3 : pointedNashEntropy X.data.S.base.metric X.kernel (T - 1) T p -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (splitHEQ (Module.finrank ℝ E) (3 + τ)) ≤
        pointedNashEntropy X.data.S.base.metric X.kernel s T p := h2
    rw [hNe] at hN
    unfold splitHEEnt
    rw [← hτ_def]
    linarith
  -- `Prop_inheriting_bounds`
  have hΛτ : (Λ : ℝ) ≤ ((1 : ℝ≥0) : ℝ) * Real.sqrt (T - ((3 : ℝ≥0) : ℝ) - s) := by
    rw [hrs, NNReal.coe_one, one_mul]
    have h1 : m ≤ Real.sqrt τ := by
      rw [← Real.sqrt_sq hm0.le]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hcomp := weighted_kernel_measure_comparison_bound (α₀ := 1 / 4) (α₁ := 0)
    (by norm_num) (by norm_num) (pstarLinR (Module.finrank ℝ E))
    (splitHEEnt (Module.finrank ℝ E) A Λ) 1 1
    (pstarLinL1 (Module.finrank ℝ E)) (pstarLin_small _) X.data.S X.data.isSolution hK hg
    hflow hcar has hsr hrT ht₁r le_rfl ht₁T p w.1
    (by rw [hrs]; exact hR)
    (by rw [hrs, NNReal.coe_one, one_mul, e3]; linarith)
    (by
      rw [hrs]
      change w.2 - (T - ((3 : ℝ≥0) : ℝ)) ≤ 1 / (4 * pstarLinKappa _) * τ
      rw [e3, hτ', show 1 / (4 * pstarLinKappa (Module.finrank ℝ E)) *
        (12 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2)) = 3 * m ^ 2 by
          field_simp; ring]
      linarith)
    (hW.le.trans hΛτ) (Or.inl hNs)
  -- probability measures
  have h1prob : IsProbabilityMeasure
      (conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s) :=
    hK.isProbabilityMeasure_conjugate has hst₁.le ht₁T w.1
  have h0prob : IsProbabilityMeasure
      (conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) :=
    hK.isProbabilityMeasure_conjugate has hsT.le le_rfl p
  -- continuity of the slices
  have hsmem : s ∈ Icc (splittingStart T δ 1) T := ⟨has, hsT.le⟩
  have hu : Continuous (y j s) :=
    continuousOn_univ.mp ((hsm j).continuousOn.uncurry_left s hsmem)
  have hf : Continuous (kernelPotential X.data.S.base.metric X.kernel s T p) :=
    (kernelPotential_contMDiff hK has hsT le_rfl p).continuous
  -- the reproduction formula
  have hrep : y j w.2 w.1 =
      ∫ z, y j s z ∂conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s := by
    have hsub : Icc s w.2 ⊆ Icc (splittingStart T δ 1) T :=
      Icc_subset_Icc has ht₁T
    have hh := hK.eq_kernelEvolution_of_heat_solution_on_subinterval has hst₁ ht₁T
      (isHeatSolution_of_contMDiffOn X.data.S.base.metric s w.2 (y j)
        ((hsm j).mono (prod_mono hsub Subset.rfl))
        (fun t ht x => (hheat j t (hsub ht) x).mono hsub)) w.2 ⟨hst₁.le, le_rfl⟩ w.1
    rw [hK.kernelEvolution_eq_integral has hst₁.le ht₁T w.1 (y j s)] at hh
    exact hh
  -- the second moment at tolerance `2δ`
  have hs2 : splittingStart T (2 * δ) 1 = T - δ⁻¹ / 2 := by
    unfold splittingStart; rw [mul_inv]; ring
  have he2 : splittingEnd T (2 * δ) 1 = T - 2 * δ := by
    unfold splittingEnd; ring
  have hmom := (hY.mono hδ (by linarith : δ ≤ 2 * δ)).second_moment_bounds X.data.isSolution
    hK hg (by rw [hs2, hae]; linarith) le_rfl
    (fun t ht => hflow ⟨by rw [hae]; rw [hs2] at ht; linarith [ht.1], ht.2⟩)
    (fun t ht => hcar ⟨by rw [hae]; rw [hs2] at ht; linarith [ht.1],
      by rw [he2] at ht; linarith [ht.2]⟩)
    ⟨by linarith, by linarith⟩ one_pos
    (⟨by rw [hs2]; linarith, by rw [he2]; linarith⟩ :
      s ∈ Ioo (splittingStart T (2 * δ) 1) (splittingEnd T (2 * δ) 1)) j
  obtain ⟨-, hF⟩ := hmom
  have hF4 : (∫ z, y j s z ^ 2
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
      hflow hg hK has hsT le_rfl p
      (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2)) hR).trans ?_
    apply Real.exp_le_exp.mpr
    have hq : (T - s) / τ ≤ 2 := (div_le_iff₀ hτpos).mpr (by linarith)
    have e : (T - s) * (pstarLinR (Module.finrank ℝ E) / τ) =
        -((Module.finrank ℝ E : ℝ) / 2) * ((T - s) / τ) := by unfold pstarLinR; ring
    rw [e]
    have hn0 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left hq hn0]
  -- the measure comparison without the trivial weight
  set u := y j s with hu_def
  set f := kernelPotential X.data.S.base.metric X.kernel s T p with hf_def
  set Cw := pstarLinCw (Module.finrank ℝ E) (splitHEEnt (Module.finrank ℝ E) A Λ) with hCw_def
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
  have hTs : T - s = 3 + τ := by linarith
  have hfin : 1 / (2 * m) * (∫ z, u z ^ 2 ∂conjugateKernelMeasure X.data.S.base.metric
      X.kernel T p s) + m / 2 * (∫ z, Real.exp (1 / 2 * f z)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) ≤
      1 / (2 * m) * (4 * (3 + τ)) + m / 2 * Real.exp (Module.finrank ℝ E) := by
    have h1 := mul_le_mul_of_nonneg_left hF4 (by positivity : (0 : ℝ) ≤ 1 / (2 * m))
    have h2 := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ m / 2)
    rw [hTs] at h1
    linarith [h1, h2]
  calc |y j w.2 w.1|
      ≤ ∫ z, |u z| ∂conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s := by
        rw [hrep]; exact abs_integral_le_integral_abs
    _ ≤ Cw * ∫ z, G z ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s := hA2
    _ ≤ Cw * (1 / (2 * m) * (4 * (3 + τ)) + m / 2 * Real.exp (Module.finrank ℝ E)) := by
        rw [hA3]; exact mul_le_mul_of_nonneg_left hfin hCw.le
    _ = splitHEConst (Module.finrank ℝ E) A Λ := by
        rw [hCw_def, hm_def, hτ_def]; rfl

end HE

/-! ## Child (P*), proved -/

section PStar

attribute [local instance] borelOf

/-- **A time floor below a compact set of the window `(-3, 0)`.** -/
theorem splitSup_time_floor {I : Set ℝ} (F : Bamler.MetricFlow.{u} I)
    (S : Set F.SpaceTime) (hS : IsCompact S)
    (hSt : ∀ x ∈ S, -3 < (x.time : ℝ) ∧ (x.time : ℝ) < 0) :
    ∃ r : ℝ, -3 < r ∧ r < 0 ∧ ∀ x ∈ S, r < (x.time : ℝ) := by
  rcases S.eq_empty_or_nonempty with hE | hne
  · exact ⟨-1, by norm_num, by norm_num, by simp [hE]⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne F.continuous_time.continuousOn
    obtain ⟨h1, h2⟩ := hSt x₀ hx₀
    refine ⟨((x₀.time : ℝ) - 3) / 2, by linarith, by linarith, fun x hx => ?_⟩
    have h3 : (x₀.time : ℝ) ≤ x.time := isMinOn_iff.1 hmin x hx
    linarith

/-- The supplied `W₁` distance of two kernels of one row at a common earlier time, `0` off the
kernel slab. -/
def splitSupW (X : ClosedUnitRicciSource.{u} E) (s t₁ t₂ : ℝ) (q₁ q₂ : X.data.M) : ℝ :=
  if h : X.kernelStart ≤ s ∧ s ≤ t₁ ∧ t₁ ≤ X.time ∧ s ≤ t₂ ∧ t₂ ≤ X.time then
    (riemannianWassersteinOne (X.data.S.base.metric s)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel h.1 h.2.1 h.2.2.1 q₁)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel h.1 h.2.2.2.1
        h.2.2.2.2 q₂)).toReal
  else 0

theorem splitSupW_eq (X : ClosedUnitRicciSource.{u} E) {s t₁ t₂ : ℝ} {q₁ q₂ : X.data.M}
    (has : X.kernelStart ≤ s) (h₁ : s ≤ t₁) (h₂ : t₁ ≤ X.time) (h₃ : s ≤ t₂)
    (h₄ : t₂ ≤ X.time) :
    splitSupW X s t₁ t₂ q₁ q₂ =
      (riemannianWassersteinOne (X.data.S.base.metric s)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has h₁ h₂ q₁)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has h₃ h₄
          q₂)).toReal := by
  unfold splitSupW
  split_ifs with h
  · rfl
  · exact absurd ⟨has, h₁, h₂, h₃, h₄⟩ h

theorem splitSupW_triangle (X : ClosedUnitRicciSource.{u} E) {s t₁ t₂ t₃ : ℝ}
    {q₁ q₂ q₃ : X.data.M} (has : X.kernelStart ≤ s) (h₁ : s ≤ t₁) (h₂ : t₁ ≤ X.time)
    (h₃ : s ≤ t₂) (h₄ : t₂ ≤ X.time) (h₅ : s ≤ t₃) (h₆ : t₃ ≤ X.time) :
    splitSupW X s t₁ t₃ q₁ q₃ ≤ splitSupW X s t₁ t₂ q₁ q₂ + splitSupW X s t₂ t₃ q₂ q₃ := by
  rw [splitSupW_eq X has h₁ h₂ h₅ h₆, splitSupW_eq X has h₁ h₂ h₃ h₄,
    splitSupW_eq X has h₃ h₄ h₅ h₆]
  exact riemannianWassersteinOne_toReal_triangle _ _ _ _

/-- **The slab cost is the row `W₁`**, for any certificate of the row kernel. -/
theorem LimitRow.splitSup_slab_wasserstein_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : LimitRow.{u} E Y) (τ : Z.slabPair.times) (q₁ q₂ : Z.slabPair.flow.SpaceTime)
    (hτ₁ : (τ : ℝ) < q₁.time) (hτ₂ : (τ : ℝ) < q₂.time) (h₁ : τ ≤ q₁.time) (h₂ : τ ≤ q₂.time)
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Z.M} (hg : g = Z.S.base.metric)
    {K : KernelFunction Z.M} (hKK : K = Z.K)
    {a b : ℝ} (hK : IsEvolvingHeatKernel g a b K) (x₁ x₂ : Z.M)
    (hx₁ : Subtype.val q₁.point = x₁) (hx₂ : Subtype.val q₂.point = x₂) (s u₁ u₂ : ℝ)
    (hs : s = Z.T + τ) (hu₁ : u₁ = Z.T + q₁.time) (hu₂ : u₂ = Z.T + q₂.time)
    (has : a ≤ s) (k₁ : s ≤ u₁) (k₂ : u₁ ≤ b) (k₃ : s ≤ u₂) (k₄ : u₂ ≤ b) :
    wassersteinOnePrimal (Z.slabPair.flow.kernelProbability τ q₁.time h₁ q₁.point)
        (Z.slabPair.flow.kernelProbability τ q₂.time h₂ q₂.point) =
      riemannianWassersteinOne (g s)
        (conjugateKernelProbability g K hK has k₁ k₂ x₁)
        (conjugateKernelProbability g K hK has k₃ k₄ x₂) := by
  subst hg hKK
  obtain ⟨t₁, q₁⟩ := q₁
  obtain ⟨t₂, q₂⟩ := q₂
  change (τ : ℝ) < t₁ at hτ₁
  change (τ : ℝ) < t₂ at hτ₂
  change τ ≤ t₁ at h₁
  change τ ≤ t₂ at h₂
  subst hx₁ hx₂ hs hu₁ hu₂
  have hτ0 : Z.shiftStart ≤ (τ : ℝ) := τ.2.1
  have ht₁ : (t₁ : ℝ) ≤ 0 := t₁.2.2
  have ht₂ : (t₂ : ℝ) ≤ 0 := t₂.2.2
  refine (ofConjugateHeatFlowSupport_wassersteinOnePrimal_kernel
    Z.slabConjugate τ t₁ t₂ h₁ h₂ q₁ q₂).trans ?_
  have e2 := metricFlowOfRicciFlowOn_kernel_wassersteinOne_eq ordConnected_Icc
    Z.shift_isRicciFlowOn Z.shift_isEvolvingHeatKernelOn Z.shiftStart_lt subset_rfl τ t₁ t₂
    hτ0 h₁ h₂ ht₁ ht₂ (show Z.M from q₁.val) (show Z.M from q₂.val)
  dsimp only at e2
  refine e2.trans ?_
  have key : ∀ (g g' : SmoothRiemannianMetric 𝓘(ℝ, E) Z.M)
      (μ ν μ' ν' : ProbabilityMeasure Z.M), g = g' →
      (μ : Measure Z.M) = μ' → (ν : Measure Z.M) = ν' →
      riemannianWassersteinOne g μ ν = riemannianWassersteinOne g' μ' ν' := by
    rintro g g' μ ν μ' ν' rfl hμ hν
    rw [Subtype.ext hμ, Subtype.ext hν]
  refine key _ _ _ _ _ _ ?_ ?_ ?_
  · rw [LimitRow.shiftMetric_apply]
  · exact Z.shift_conjugateKernelMeasure_gen _ _ _
  · exact Z.shift_conjugateKernelMeasure_gen _ _ _

/-- **Two row kernels at nearby space-time points**, for any certificate of the row kernel:
`d_{W₁}^{s}(ν_{q, t}, ν_{q', t'}) ≤ d_t(q, q') + d_{W₁}^{t}(ν_{q', t'; t}, δ_{q'})`
(backward contraction from `s` to `t`, `ν_{q, t; t} = δ_q`, the triangle inequality). -/
theorem LimitRow.splitSup_twoPoint_le [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : LimitRow.{u} E Y) (q q' : Z.M) {a b s t t' : ℝ}
    (hK : IsEvolvingHeatKernel Z.S.base.metric a b Z.K)
    (hσs : splittingStart Z.T Z.tolerance 1 ≤ s) (htt' : t ≤ t') (ht'T : t' ≤ Z.T)
    (has : a ≤ s) (h₁ : s ≤ t) (h₂ : t ≤ b) (h₃ : s ≤ t') (h₄ : t' ≤ b) :
    (riemannianWassersteinOne (Z.S.base.metric s)
      (conjugateKernelProbability Z.S.base.metric Z.K hK has h₁ h₂ q)
      (conjugateKernelProbability Z.S.base.metric Z.K hK has h₃ h₄ q')).toReal ≤
      (riemannianEDistOf (Z.S.base.metric t) q q').toReal +
      (riemannianWassersteinOne (Z.S.base.metric t)
        (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel (hσs.trans h₁) htt' ht'T q')
        (Measure.dirac q').toProbabilityMeasure).toReal := by
  have htT : t ≤ Z.T := htt'.trans ht'T
  have hσt := hσs.trans h₁
  have e1 : conjugateKernelProbability Z.S.base.metric Z.K hK has h₁ h₂ q =
      conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel hσs h₁ htT q := rfl
  have e2 : conjugateKernelProbability Z.S.base.metric Z.K hK has h₃ h₄ q' =
      conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel hσs h₃ ht'T q' := rfl
  rw [e1, e2]
  have hmono : (riemannianWassersteinOne (Z.S.base.metric s)
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel hσs h₁ htT q)
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel hσs h₃ ht'T q')).toReal ≤
      (riemannianWassersteinOne (Z.S.base.metric t)
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel hσt le_rfl htT q)
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel hσt htt' ht'T q')).toReal :=
    Z.heatKernel.conjugateKernelDistance_mono Z.locallySmooth hσs h₁ le_rfl htT htt' ht'T
      (fun r hr => Z.slab_superRicci' r ⟨hσs.trans_lt hr.1, hr.2.trans_le htT⟩) q q'
  rw [conjugateKernelProbability_self] at hmono
  have htri := riemannianWassersteinOne_toReal_triangle (Z.S.base.metric t)
    (Measure.dirac q).toProbabilityMeasure (Measure.dirac q').toProbabilityMeasure
    (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel hσt htt' ht'T q')
  rw [riemannianWassersteinOne_dirac_dirac, riemannianWassersteinOne_comm
    (Z.S.base.metric t) (Measure.dirac q').toProbabilityMeasure] at htri
  exact hmono.trans htri

/-- **Child (P*), proved.** Limit bound at `r ∈ (-3, t(S))` (`H_n`-concentration), pointwise
transfer to the rows at slab time `-3` (poles and `Dg.point_tendsto` converge within `C`), local
uniformity (`limitRowMapLocalDistance` and the drift bound under the radius floor), and a finite
cover of `S`; `Λ = Λ₁ + 2`. -/
theorem weakBckwdsDevSplitPStarRadius : WeakBckwdsDevSplitPStarRadiusStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t ht L ξ hξ hD φ R C hlim M hM hSet hI hIn hcompat Dg S hSc
    hSsub
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have e3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have hT : ∀ k, (weakBckwdsDevSlabRows h L hξ hD k).T = (X (L.subsequence (ξ k))).time :=
    fun _ => rfl
  have hstart : ∀ k, splittingStart (weakBckwdsDevSlabRows h L hξ hD k).T
      (weakBckwdsDevSlabRows h L hξ hD k).tolerance 1 = (X (L.subsequence (ξ k))).kernelStart := by
    intro k
    change splittingStart (X _).time ((X _).time - (X _).kernelStart)⁻¹ 1 = _
    simp only [splittingStart, inv_inv, one_pow, mul_one]
    exact sub_sub_cancel _ _
  have hshift : ∀ k, (weakBckwdsDevSlabRows h L hξ hD k).shiftStart =
      (X (L.subsequence (ξ k))).kernelStart - (X (L.subsequence (ξ k))).time := by
    intro k
    rw [LimitRow.shiftStart_eq, hstart, hT]
  have hMev : ∀ᶠ m in atTop, (weakBckwdsDevSlabRows h L hξ hD (φ m)).shiftStart < -3 := by
    filter_upwards [eventually_ge_atTop M] with m hm
    have := hM (m - M)
    rwa [Nat.sub_add_cancel hm] at this
  have hks : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ m)).shiftStart < -3 →
      (X (L.subsequence (ξ (φ m)))).kernelStart ≤
        (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) := by
    intro m hm
    rw [hshift] at hm
    rw [e3]
    linarith
  -- (1) the limit bound
  have hR : R.times = Iic 0 := hlim.2.1
  have hconc := (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated
  obtain ⟨h0, -⟩ := hlim.2.2.2.2.1
  have hSt : ∀ x ∈ S, -3 < (x.time : ℝ) ∧ (x.time : ℝ) < 0 := by
    intro x hx
    obtain ⟨hsw, -⟩ := hSsub hx
    exact hsw
  obtain ⟨r, hr3, hr0, hrS⟩ := splitSup_time_floor R.flow S hSc hSt
  let r' : R.times := ⟨r, by rw [hR]; exact hr0.le⟩
  let t0 : R.times := ⟨0, h0⟩
  obtain ⟨pt⟩ := R.nonempty_slice t0
  have hrt0 : r' ≤ t0 := Subtype.coe_le_coe.1 hr0.le
  obtain ⟨Λ₁, hΛ₁⟩ := kernelProbability_wassersteinOnePrimal_bounded_of_isCompact R.flow hconc
    r' t0 hrt0 pt S hSc (fun x hx => Subtype.coe_lt_coe.1 (hrS x hx))
  let o : R.flow.SpaceTime := ⟨t0, pt⟩
  obtain ⟨xs, hxs, hxsc⟩ := centredRowPoleConverges (E := E) Y
    (weakBckwdsDevSlabRows h L hξ hD) φ R C hlim o rfl
  -- (2) the pointwise bound
  have hpt : ∀ x ∈ S, ∀ᶠ m in atTop,
      splitSupW (X (L.subsequence (ξ (φ m))))
        ((X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ)) (X (L.subsequence (ξ (φ m)))).time
        ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ))
        (X (L.subsequence (ξ (φ m)))).data.basepoint (Dg.map m x) ≤ Λ₁ + 1 / 2 := by
    intro x hx
    obtain ⟨hxw, -⟩ := hSsub hx
    have hrx : r' < x.time := Subtype.coe_lt_coe.1 (hrS x hx)
    let sx : ℕ → ℝ := fun k => max (x.time : ℝ) (weakBckwdsDevSlabRows h L hξ hD (φ k)).shiftStart
    have hsx : ∀ k, sx k ∈ Ico (weakBckwdsDevSlabRows h L hξ hD (φ (id k))).shiftStart 0 :=
      fun k => ⟨le_max_right _ _, max_lt hxw.2 (LimitRow.shiftStart_lt _)⟩
    have hsxev : ∀ᶠ k in atTop, sx k = x.time :=
      hMev.mono fun k hk => max_eq_left (by linarith [hxw.1])
    have hsxt : Tendsto sx atTop (𝓝 (x.time : ℝ)) :=
      tendsto_const_nhds.congr' (hsxev.mono fun k hk => hk.symm)
    obtain ⟨xs', hxs', hxsc'⟩ := Dg.point_tendsto x (hSsub hx) sx hsxt hsx
    have hsR : (-3 : ℝ) ∈ R.times := by
      rw [hR]
      norm_num
    have hro : r' < o.time := Subtype.coe_lt_coe.1 hr0
    have hord : (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R
        (none.map id)).times.OrdConnected := by
      rw [show (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R (none.map id)).times =
        Iic 0 from hlim.2.1]
      exact ordConnected_Iic
    have hev := limitToRowKernelWasserstein_le (C.reindex (Option.map id))
      (fun t => hlim.2.2.2.2.2.1 t) (fun t => hlim.2.2.2.2.2.2.1 t) hord R.subset o x xs xs'
      hxsc hxsc' ⟨-3, hsR⟩ r' hro hrx (show (-3 : ℝ) < r from hr3) (Λ₁ : ℝ≥0∞)
      (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal_pos.2 (by norm_num)) (hΛ₁ x hx hrx.le)
    filter_upwards [hev, hsxev, hMev] with m hm hsm hMm
    have hτm : (-3 : ℝ) ∈ (weakBckwdsDevSlabRows h L hξ hD (φ m)).slabPair.times :=
      ⟨hMm.le, by norm_num⟩
    have hx0 : ((xs m).time : ℝ) = 0 := (hxs m).1
    have hxt : ((xs' m).time : ℝ) = x.time := (hxs' m).1.trans hsm
    have hτ₁ : (-3 : ℝ) < (xs m).time := by rw [hx0]; norm_num
    have hτ₂ : (-3 : ℝ) < (xs' m).time := by rw [hxt]; exact hxw.1
    have hb := hm ⟨-3, hτm⟩ le_rfl hτ₁.le hτ₂.le
    have hk := hks m hMm
    have hy : (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) ≤
        (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ) := by
      rw [e3, hT]; linarith [hxw.1]
    have hyb : (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ) ≤
        (X (L.subsequence (ξ (φ m)))).time := by
      rw [hT]; linarith [hxw.2]
    have h3 : (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) ≤
        (X (L.subsequence (ξ (φ m)))).time := sub_le_self _ (3 : ℝ≥0).coe_nonneg
    have heq := LimitRow.splitSup_slab_wasserstein_eq (weakBckwdsDevSlabRows h L hξ hD (φ m))
      ⟨-3, hτm⟩ (xs m) (xs' m) hτ₁ hτ₂ hτ₁.le hτ₂.le
      (g := (X (L.subsequence (ξ (φ m)))).data.S.base.metric) rfl
      (K := (X (L.subsequence (ξ (φ m)))).kernel) rfl (X (L.subsequence (ξ (φ m)))).isKernel
      (X (L.subsequence (ξ (φ m)))).data.basepoint (Dg.map m x) (hxs m).2 (hxs' m).2
      ((X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ))
      (X (L.subsequence (ξ (φ m)))).time
      ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ))
      (by rw [e3, hT]; change _ = _ + (-3 : ℝ); ring)
      (by rw [hx0, add_zero, hT]) (by rw [hxt]) hk h3 le_rfl hy hyb
    rw [splitSupW_eq _ hk h3 le_rfl hy hyb, ← heq]
    have hfin : ((Λ₁ : ℝ≥0∞) + ENNReal.ofReal (1 / 2)).toReal = (Λ₁ : ℝ) + 1 / 2 := by
      rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
        ENNReal.toReal_ofReal (by norm_num)]
    rw [← hfin]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩) hb
  -- (3) local uniformity
  obtain ⟨r₀, hr₀, hrad⟩ := Dg.radius_lower S hSc hSsub
  obtain ⟨C₁, hC₁, hdrift⟩ := LimitRow.exists_wassersteinOne_drift_le.{u} (E := E)
  have hHn := Hn_pos (Module.finrank ℝ E)
  set K₀ : ℝ := C₁ + 2 * Real.sqrt (Hn (Module.finrank ℝ E)) with hK₀
  have hK₀pos : 0 < K₀ := by positivity
  set ρ : ℝ := min (r₀ / 2) (1 / (4 * K₀)) with hρ
  have hρpos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρr : ρ < r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hρK : K₀ * ρ ≤ 1 / 4 := by
    have h1 : ρ ≤ 1 / (4 * K₀) := min_le_right _ _
    calc K₀ * ρ ≤ K₀ * (1 / (4 * K₀)) := by gcongr
      _ = 1 / 4 := by field_simp
  have hloc : ∀ x ∈ S, ∃ V ∈ 𝓝 x, ∀ᶠ m in atTop, ∀ x' ∈ V ∩ S,
      splitSupW (X (L.subsequence (ξ (φ m))))
        ((X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ))
        ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ))
        ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x'.time : ℝ))
        (Dg.map m x) (Dg.map m x') ≤ 1 / 2 := by
    intro x hx
    obtain ⟨U₂, hU₂, hev⟩ := limitRowMapLocalDistance htol hlim hM hSet
      Dg.toLimitRowSpacetimeMapsAlong' (hSsub hx) (ε := 1 / 4) (by norm_num)
    have hU₁ : {x' : R.flow.SpaceTime | |(x'.time : ℝ) - x.time| < ρ ^ 2} ∈ 𝓝 x := by
      have hc : Continuous fun x' : R.flow.SpaceTime => |(x'.time : ℝ) - x.time| :=
        (R.flow.continuous_time.sub continuous_const).abs
      refine hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds ?_)
      simp only [sub_self, abs_zero]
      positivity
    refine ⟨_, inter_mem hU₁ hU₂, ?_⟩
    filter_upwards [hrad, hev, hMev] with m hi hdi hMm x' hx'
    obtain ⟨hsw, -⟩ := hSsub hx
    obtain ⟨hsw', -⟩ := hSsub hx'.2
    have hk := hks m hMm
    have hss : splittingStart (weakBckwdsDevSlabRows h L hξ hD (φ m)).T
        (weakBckwdsDevSlabRows h L hξ hD (φ m)).tolerance 1 ≤
          (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) := by
      rw [hstart]; exact hk
    have hgap : |(x'.time : ℝ) - x.time| < ρ ^ 2 := hx'.1.1
    rw [abs_lt] at hgap
    have hT' := hT (φ m)
    -- the drift bound at a point of `S`, at its own time
    have hdr : ∀ x₀ ∈ S, ∀ (u : ℝ),
        (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) < u →
        u ≤ (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x₀.time : ℝ) →
        (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x₀.time : ℝ) - u ≤ ρ ^ 2 →
        ∀ (hu₁ : splittingStart (weakBckwdsDevSlabRows h L hξ hD (φ m)).T
            (weakBckwdsDevSlabRows h L hξ hD (φ m)).tolerance 1 ≤ u)
          (hu₂ : u ≤ (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x₀.time : ℝ))
          (hu₃ : (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x₀.time : ℝ) ≤
            (weakBckwdsDevSlabRows h L hξ hD (φ m)).T),
        (riemannianWassersteinOne ((weakBckwdsDevSlabRows h L hξ hD (φ m)).S.base.metric u)
          (conjugateKernelProbability (weakBckwdsDevSlabRows h L hξ hD (φ m)).S.base.metric
            (weakBckwdsDevSlabRows h L hξ hD (φ m)).K
            (weakBckwdsDevSlabRows h L hξ hD (φ m)).heatKernel hu₁ hu₂ hu₃ (Dg.map m x₀))
          (Measure.dirac (Dg.map m x₀)).toProbabilityMeasure).toReal ≤ K₀ * ρ := by
      intro x₀ hx₀ u hsu huu' hgu hu₁ hu₂ hu₃
      obtain ⟨hsw₀, -⟩ := hSsub hx₀
      have hst : splittingStart (weakBckwdsDevSlabRows h L hξ hD (φ m)).T
          (weakBckwdsDevSlabRows h L hξ hD (φ m)).tolerance 1 < u := hss.trans_lt hsu
      have hu'T : (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x₀.time : ℝ) <
          (weakBckwdsDevSlabRows h L hξ hD (φ m)).T := by linarith [hsw₀.2]
      have hr : ENNReal.ofReal ρ < curvatureRadius (weakBckwdsDevSlabRows h L hξ hD (φ m)).S
          (Dg.map m x₀) ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x₀.time : ℝ)) :=
        ((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr hρr).trans_le (hi x₀ hx₀)
      have := hdrift (weakBckwdsDevSlabRows h L hξ hD (φ m)) (Dg.map m x₀) hρpos hu₁ hu₂ hu₃
        hst hu'T hgu hr
      calc _ ≤ C₁ * ρ + 2 * (Real.sqrt (Hn (Module.finrank ℝ E)) * ρ) := this
        _ = K₀ * ρ := by rw [hK₀]; ring
    -- the symmetry of the Riemannian distance
    have hcomm : ∀ (τ : ℝ) (a b : (X (L.subsequence (ξ (φ m)))).data.M),
        riemannianEDistOf ((weakBckwdsDevSlabRows h L hξ hD (φ m)).S.base.metric τ) a b =
          riemannianEDistOf ((weakBckwdsDevSlabRows h L hξ hD (φ m)).S.base.metric τ) b a := by
      intro τ a b
      rw [← riemannianWassersteinOne_dirac_dirac, riemannianWassersteinOne_comm,
        riemannianWassersteinOne_dirac_dirac]
    have h₁ : (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) ≤
        (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ) := by
      rw [e3, hT']; linarith [hsw.1]
    have h₂ : (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ) ≤
        (X (L.subsequence (ξ (φ m)))).time := by rw [hT']; linarith [hsw.2]
    have h₃ : (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) ≤
        (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x'.time : ℝ) := by
      rw [e3, hT']; linarith [hsw'.1]
    have h₄ : (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x'.time : ℝ) ≤
        (X (L.subsequence (ξ (φ m)))).time := by rw [hT']; linarith [hsw'.2]
    have hlt₁ : (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) <
        (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ) := by
      rw [e3, hT']; linarith [hsw.1]
    have hlt₃ : (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) <
        (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x'.time : ℝ) := by
      rw [e3, hT']; linarith [hsw'.1]
    rw [splitSupW_eq _ hk h₁ h₂ h₃ h₄]
    rcases le_total (x.time : ℝ) x'.time with hle | hle
    · have htt' : (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ) ≤
          (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x'.time : ℝ) := by linarith
      have ht'T : (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x'.time : ℝ) ≤
          (weakBckwdsDevSlabRows h L hξ hD (φ m)).T := by linarith [hsw'.2]
      have key := LimitRow.splitSup_twoPoint_le (weakBckwdsDevSlabRows h L hξ hD (φ m))
        (Dg.map m x) (Dg.map m x') (X (L.subsequence (ξ (φ m)))).isKernel hss htt' ht'T hk
        h₁ h₂ h₃ h₄
      have hd1 := hdi x' hx'.1.2 x.time (Or.inl rfl)
      have hd1' := ENNReal.toReal_le_of_le_ofReal (by norm_num) hd1
      have hdd := hdr x' hx'.2 _ hlt₁ htt' (by linarith) (hss.trans h₁) htt' ht'T
      refine key.trans ?_
      linarith
    · have htt' : (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x'.time : ℝ) ≤
          (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ) := by linarith
      have ht'T : (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ) ≤
          (weakBckwdsDevSlabRows h L hξ hD (φ m)).T := by linarith [hsw.2]
      rw [riemannianWassersteinOne_comm]
      have key := LimitRow.splitSup_twoPoint_le (weakBckwdsDevSlabRows h L hξ hD (φ m))
        (Dg.map m x') (Dg.map m x) (X (L.subsequence (ξ (φ m)))).isKernel hss htt' ht'T hk
        h₃ h₄ h₁ h₂
      have hd1 := hdi x' hx'.1.2 x'.time (Or.inr rfl)
      rw [hcomm] at hd1
      have hd1' := ENNReal.toReal_le_of_le_ofReal (by norm_num) hd1
      have hdd := hdr x hx _ hlt₃ htt' (by linarith) (hss.trans h₃) htt' ht'T
      refine key.trans ?_
      linarith
  -- (4) a finite cover of `S`
  have hall : ∀ᶠ m in atTop, ∀ x ∈ S,
      splitSupW (X (L.subsequence (ξ (φ m))))
        ((X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ)) (X (L.subsequence (ξ (φ m)))).time
        ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ))
        (X (L.subsequence (ξ (φ m)))).data.basepoint (Dg.map m x) ≤ Λ₁ + 1 := by
    refine hSc.induction_on (p := fun V : Set R.flow.SpaceTime => ∀ᶠ m in atTop, ∀ x ∈ V,
      splitSupW (X (L.subsequence (ξ (φ m))))
        ((X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ)) (X (L.subsequence (ξ (φ m)))).time
        ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ))
        (X (L.subsequence (ξ (φ m)))).data.basepoint (Dg.map m x) ≤ Λ₁ + 1) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun _ x hx => absurd hx (notMem_empty x)
    · intro V W hVW hW
      filter_upwards [hW] with m hm x hx
      exact hm x (hVW hx)
    · intro V W hV hW
      filter_upwards [hV, hW] with m hmV hmW x hx
      rcases hx with hx | hx
      · exact hmV x hx
      · exact hmW x hx
    · intro x hx
      obtain ⟨V, hV, hev⟩ := hloc x hx
      refine ⟨S ∩ V, inter_mem_nhdsWithin S hV, ?_⟩
      filter_upwards [hpt x hx, hev, hMev] with m hm hmV hMm x' hx'
      obtain ⟨hsw, -⟩ := hSsub hx
      obtain ⟨hsw', -⟩ := hSsub hx'.1
      have hk := hks m hMm
      have hT' := hT (φ m)
      have h3 : (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) ≤
          (X (L.subsequence (ξ (φ m)))).time := sub_le_self _ (3 : ℝ≥0).coe_nonneg
      have h₁ : (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) ≤
          (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ) := by
        rw [e3, hT']; linarith [hsw.1]
      have h₂ : (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ) ≤
          (X (L.subsequence (ξ (φ m)))).time := by rw [hT']; linarith [hsw.2]
      have h₃ : (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) ≤
          (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x'.time : ℝ) := by
        rw [e3, hT']; linarith [hsw'.1]
      have h₄ : (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x'.time : ℝ) ≤
          (X (L.subsequence (ξ (φ m)))).time := by rw [hT']; linarith [hsw'.2]
      have htri := splitSupW_triangle (X (L.subsequence (ξ (φ m))))
        (q₁ := (X (L.subsequence (ξ (φ m)))).data.basepoint) (q₂ := Dg.map m x)
        (q₃ := Dg.map m x') hk h3 le_rfl h₁ h₂ h₃ h₄
      have hloc' := hmV x' ⟨hx'.2, hx'.1⟩
      linarith
  -- (5) the neighbourhood
  refine ⟨Λ₁ + 2, ?_⟩
  filter_upwards [hall, hMev] with m hm hMm x hx
  obtain ⟨hsw, -⟩ := hSsub hx
  have hk := hks m hMm
  have hT' := hT (φ m)
  have h3 : (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) ≤
      (X (L.subsequence (ξ (φ m)))).time := sub_le_self _ (3 : ℝ≥0).coe_nonneg
  have hy : (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) ≤
      (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ) := by
    rw [e3, hT']; linarith [hsw.1]
  have hyb : (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ) ≤
      (X (L.subsequence (ξ (φ m)))).time := by rw [hT']; linarith [hsw.2]
  have hu : (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ) ≤
      (X (L.subsequence (ξ (φ m)))).time + ((0 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_zero, add_zero]; exact hyb
  refine ⟨hk, le_rfl, hy, hyb, hu, ?_⟩
  have h1 := hm x hx
  rw [splitSupW_eq _ hk h3 le_rfl hy hyb] at h1
  refine lt_of_le_of_lt h1 ?_
  push_cast
  linarith

end PStar

/-! ## The closed form -/

/-- **(E-y-i) `WeakBckwdsDevSplitSupStatement`, proved.** -/
theorem weakBckwdsDevSplitSup : WeakBckwdsDevSplitSupStatement.{u} E :=
  weakBckwdsDevSplitSup_of_children weakBckwdsDevSplitPStarRadius weakBckwdsDevSplitHEControl

end RicciFlow.Bamler.Structure
