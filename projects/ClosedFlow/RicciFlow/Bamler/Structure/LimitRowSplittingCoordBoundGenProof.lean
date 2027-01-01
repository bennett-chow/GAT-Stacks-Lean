/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastWindowCoordBoundProof
import RicciFlow.Bamler.Structure.CentredPastTiedLinesProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarParabolic
import RicciFlow.Bamler.Structure.LimitToRowKernelWasserstein

/-! # (b-bd) `LimitRowSplittingCoordBoundStatement k`, proved for every `k`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(TeX lines 6454–6488, proof 6476–6489) and `Lem_conv_P_star` (line 7129).

`limitRowSplittingCoordBound k` proves the frozen `LimitRowSplittingCoordBoundStatement E k`
(`CentredPastWindowTiedLimitChildrenPrime.lean`) along the route of the proved
`centredPastWindowCoordBound_spacetime` (`CentredPastWindowCoordBoundProof.lean`):

1. (Generic HE control.) `IsStrongSplittingMap.abs_le_lrcbWindow`: on a closed connected Ricci
   flow with a heat kernel on `[a, T]`, a strong `(k, δ, 1)`-splitting map at `(p, T)` with
   `𝒩_{p,T}(1) ≥ -Y` is bounded by `C(n, Y, Λ, W)` at every `(x, t)`, `T - W ≤ t ≤ T - δ`, whose
   kernel is `W₁`-within `Λ` of the pole kernel at time `T - W`, once `δ⁻¹ ≥ 2 (τ + W + 2)`.
   Reproduction formula from `s = T - W - τ`, `weighted_kernel_measure_comparison_bound`
   (`e^{f/4}` weight, two-scale entropy), Young, the second moments of the splitting map
   (`second_moment_bounds`, which uses the `mean` field) and `integral_exp_kernelPotential_le`.
2. (Limit side.) `U` is the past kernel ball of `ν_{o; t(x) - 1}` (`o` the time-`0` point) of
   radius `Λ₁ > d_{W₁}(ν_{o; t(x) - 1}, ν_{x; t(x) - 1})`, cut to times `< t(x)/2`.
3. (Rows.) The poles converge within `C` along every subsequence (`cwb_poleConverges`);
   `limitToRowKernelWasserstein_le` and `LimitRow.lrcb_slab_kernel_riemannianWassersteinOne_eq`
   bound the row `W₁` at row time `Tᵢ + t(x) - 2` by `Λ₁ + 1/2`; step 1 with `W = 2 - t(x)`.

This is the untracked draft `LimitRowSplittingCoordBoundProof` + `LimitRowSplittingHEControl`
(not imported) with two repairs: the generic lemma assumes `[ConnectedSpace M]` (needed by the
Riemannian `W₁`; limit rows are connected, `LimitRow.connectedSpace`), and the comparison
hypothesis `T - (T - W) ≤ τ` is proved from `τ ≥ W + 1`.

Corollaries: the J214 closers of (S2′-Gen), (α2a′-Gen), (S2′) at `n = 4`, the frozen
`CentredLimitSpacetimeSplittingStatement` and (α2a′) at `n = 4`, without the binder `hbd`.
-/

set_option autoImplicit false
noncomputable section

universe u uE

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure
/-- The comparison time `τ = 4 κ (1 + Λ)² (W + 1)`. -/
def lrcbTau (n : ℕ) (Λ W : ℝ≥0) : ℝ :=
  4 * (pstarLinKappa n * (1 + (Λ : ℝ)) ^ 2) * ((W : ℝ) + 1)

/-- The entropy budget at scale `W + τ`: the unit floor `Y` plus the two-scale loss with
`R ≥ -n/2`. -/
def lrcbEntropyBudget (n : ℕ) (Y : ℝ) (Λ W : ℝ≥0) : ℝ :=
  Y + (n : ℝ) / 2 * Real.log (((W : ℝ) + lrcbTau n Λ W) / 1 *
    (1 - 2 * (-(n : ℝ) / 2) / (n : ℝ) * ((W : ℝ) + lrcbTau n Λ W - 1)))

/-- The HE constant `C(n, Y, Λ, W)`. -/
def lrcbWindowConstant (n : ℕ) (Y : ℝ) (Λ W : ℝ≥0) : ℝ :=
  cwbWindowConstant n (lrcbEntropyBudget n Y Λ W) W * (1 + (Λ : ℝ))

section Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **`Lem_splitting_map_HE_control_beyond`, generic.** See the module docstring. -/
theorem IsStrongSplittingMap.abs_le_lrcbWindow [NeZero (Module.finrank ℝ E)]
    {J : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a T δ Y : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a T K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a T)
    (hflow : Ioo a T ⊆ J.regular) (hcar : Icc a T ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hY : IsStrongSplittingMap S.base.metric K T δ 1 p y)
    (hN1 : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p) {Λ W : ℝ≥0}
    (hδΛ : 2 * (lrcbTau (Module.finrank ℝ E) Λ W + W + 2) ≤ δ⁻¹)
    (j : Fin k) {x : M} {t : ℝ} (hr₀ : a ≤ T - W) (hr₁ : T - (W : ℝ) ≤ T)
    (hrt : T - (W : ℝ) ≤ t) (htT : t ≤ T) (hte : t ≤ splittingEnd T δ 1)
    (hW : (riemannianWassersteinOne (S.base.metric (T - W))
      (conjugateKernelProbability S.base.metric K hK hr₀ hr₁ le_rfl p)
      (conjugateKernelProbability S.base.metric K hK hr₀ hrt htT x)).toReal ≤ Λ) :
    |y j t x| ≤ lrcbWindowConstant (Module.finrank ℝ E) Y Λ W := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have : Nonempty M := ⟨p⟩
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  have hW0 : (0 : ℝ) ≤ (W : ℝ) := W.coe_nonneg
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = 1 + (Λ : ℝ) := ⟨_, rfl⟩
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ,
      τ = 4 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2) * ((W : ℝ) + 1) := ⟨_, rfl⟩
  have hτl : lrcbTau (Module.finrank ℝ E) Λ W = τ := by rw [hτ_def, hm_def]; rfl
  set A := lrcbEntropyBudget (Module.finrank ℝ E) Y Λ W with hA_def
  unfold lrcbWindowConstant
  rw [← hA_def, ← hm_def]
  rw [hτl] at hδΛ
  have hm1 : 1 ≤ m := by rw [hm_def]; linarith [Λ.coe_nonneg]
  have hm0 : 0 < m := by linarith
  have hmsq : 1 ≤ m ^ 2 := one_le_pow₀ hm1
  have hτm : m ^ 2 ≤ τ := by
    have h1 : m ^ 2 ≤ pstarLinKappa (Module.finrank ℝ E) * m ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg m) (by linarith)
    have h2 : 4 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2) ≤ τ := by
      rw [hτ_def]
      exact le_mul_of_one_le_right (by linarith [sq_nonneg m]) (by linarith)
    linarith [sq_nonneg m]
  have hτ4 : 4 ≤ τ := by
    have h := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ pstarLinKappa _) hmsq
    have h2 : 4 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2) ≤ τ := by
      rw [hτ_def]
      exact le_mul_of_one_le_right (by linarith [sq_nonneg m]) (by linarith)
    linarith
  have hκne : pstarLinKappa (Module.finrank ℝ E) ≠ 0 := (lt_of_lt_of_le (by norm_num) hκ4).ne'
  have hae : splittingStart T δ 1 = T - δ⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hend : splittingEnd T δ 1 = T - δ := by
    simp only [splittingEnd, one_pow, mul_one]
  -- the comparison time
  have hrT : T - (W : ℝ) ≤ T := hr₁
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = T - (W : ℝ) - τ := ⟨_, rfl⟩
  have hsr : s < T - (W : ℝ) := by linarith
  have hrs : T - (W : ℝ) - s = τ := by linarith
  have hss : splittingStart T δ 1 ≤ s := by rw [hae]; linarith
  have has : a ≤ s := ha.trans hss
  have hsT : s < T := by linarith
  have hst₁ : s < t := by linarith
  have hsa : τ ≤ s - splittingStart T δ 1 := by rw [hae]; linarith
  -- scalar curvature at `s`
  have hR : ∀ z, pstarLinR (Module.finrank ℝ E) / τ ≤
      metricScalarAt (S.base.metric s) z := by
    intro z
    have hlt := scalar_lower_bound_from_earlier_slice S hS
      (by linarith : splittingStart T δ 1 < s)
      (fun t' ht' => hcar ⟨ha.trans ht'.1, by linarith [ht'.2]⟩)
      (fun t' ht' => hflow ⟨lt_of_le_of_lt ha ht'.1, by linarith [ht'.2]⟩) z
    have hτpos : 0 < τ := by linarith
    have hdiv : ((Module.finrank ℝ E : ℝ) / 2) / (s - splittingStart T δ 1) ≤
        ((Module.finrank ℝ E : ℝ) / 2) / τ :=
      div_le_div_of_nonneg_left (by positivity) hτpos hsa
    have e1 : -(Module.finrank ℝ E : ℝ) / (2 * (s - splittingStart T δ 1)) =
        -(((Module.finrank ℝ E : ℝ) / 2) / (s - splittingStart T δ 1)) := by
      rw [div_div, neg_div]
    have e2 : pstarLinR (Module.finrank ℝ E) / τ = -(((Module.finrank ℝ E : ℝ) / 2) / τ) := by
      unfold pstarLinR; ring
    have hsc : S.scalar s z = metricScalarAt (S.base.metric s) z := rfl
    rw [e1, hsc] at hlt
    rw [e2]
    linarith
  -- Nash entropy at `s`: the two-scale bound from scale `1` to `W + τ`
  have hRs : ∀ z, -(Module.finrank ℝ E : ℝ) / 2 ≤ S.scalar s z := by
    intro z
    have h1 : ((Module.finrank ℝ E : ℝ) / 2) / τ ≤ (Module.finrank ℝ E : ℝ) / 2 :=
      div_le_self (by positivity) (by linarith)
    have e : pstarLinR (Module.finrank ℝ E) / τ = -(((Module.finrank ℝ E : ℝ) / 2) / τ) := by
      unfold pstarLinR; ring
    have hz := hR z
    rw [e] at hz
    have hsc : S.scalar s z = metricScalarAt (S.base.metric s) z := rfl
    rw [hsc]
    linarith
  have hsτ : T - ((W : ℝ) + τ) = s := by linarith
  obtain ⟨-, h2, -⟩ := pointedNashEntropy_two_scale S hS hK hg le_rfl hflow hcar hn one_pos
    (by linarith : (1 : ℝ) ≤ (W : ℝ) + τ) (by rw [hae] at hss; linarith) p
    (R₀ := -(Module.finrank ℝ E : ℝ) / 2) (fun z => by rw [hsτ]; exact hRs z)
  have h2b : pointedNashEntropy S.base.metric K (T - 1) T p -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (((W : ℝ) + τ) / 1 *
        (1 - 2 * (-(Module.finrank ℝ E : ℝ) / 2) / (Module.finrank ℝ E : ℝ) *
          ((W : ℝ) + τ - 1))) ≤ pointedNashEntropy S.base.metric K s T p := by
    rw [← hsτ]
    exact h2
  have hNs : -A ≤ pointedNashEntropy S.base.metric K s T p := by
    rw [hA_def, lrcbEntropyBudget, hτl]
    linarith
  -- `Prop_inheriting_bounds`
  have hΛτ : (Λ : ℝ) ≤ ((1 : ℝ≥0) : ℝ) * Real.sqrt (T - (W : ℝ) - s) := by
    rw [hrs, NNReal.coe_one, one_mul]
    have h1 : m ≤ Real.sqrt τ := by
      rw [← Real.sqrt_sq hm0.le]
      exact Real.sqrt_le_sqrt hτm
    linarith
  have hWτ : (W : ℝ) ≤ τ := by
    have h4 : 1 ≤ 4 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2) := by
      have := mul_le_mul_of_nonneg_left hmsq (by linarith : (0 : ℝ) ≤ pstarLinKappa _)
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ (W : ℝ) + 1)
    rw [hτ_def]
    linarith
  have hcomp := weighted_kernel_measure_comparison_bound (α₀ := 1 / 4) (α₁ := 0)
    (by norm_num) (by norm_num) (pstarLinR (Module.finrank ℝ E)) A 1 1
    (pstarLinL1 (Module.finrank ℝ E)) (pstarLin_small _) S hS hK hg
    hflow hcar has hsr hrT hrt le_rfl htT p x
    (by rw [hrs]; exact hR)
    (by rw [hrs, NNReal.coe_one, one_mul]; linarith)
    (by
      rw [hrs]
      change t - (T - (W : ℝ)) ≤ 1 / (4 * pstarLinKappa _) * τ
      rw [hτ_def, show 4 * (pstarLinKappa (Module.finrank ℝ E) * m ^ 2) * ((W : ℝ) + 1) =
          (4 * pstarLinKappa (Module.finrank ℝ E)) * (m ^ 2 * ((W : ℝ) + 1)) by ring,
        ← mul_assoc, one_div_mul_cancel (mul_ne_zero four_ne_zero hκne), one_mul]
      nlinarith [mul_le_mul_of_nonneg_right hmsq (by linarith : (0 : ℝ) ≤ (W : ℝ) + 1)])
    (hW.trans hΛτ) (Or.inl hNs)
  -- probability measures
  have h1prob : IsProbabilityMeasure (conjugateKernelMeasure S.base.metric K t x s) :=
    hK.isProbabilityMeasure_conjugate has hst₁.le htT x
  have h0prob : IsProbabilityMeasure (conjugateKernelMeasure S.base.metric K T p s) :=
    hK.isProbabilityMeasure_conjugate has hsT.le le_rfl p
  -- continuity of the slices
  have hsmem : s ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1) :=
    ⟨hss, by rw [hend]; linarith [hδ.2]⟩
  have hu : Continuous (y j s) := (splitting_component_contMDiff (hY.smooth j) hsmem).continuous
  have hf : Continuous (kernelPotential S.base.metric K s T p) :=
    (kernelPotential_contMDiff hK has hsT le_rfl p).continuous
  -- the reproduction formula
  have hrep : y j t x = ∫ z, y j s z ∂conjugateKernelMeasure S.base.metric K t x s := by
    have hsub : Icc s t ⊆ Icc (splittingStart T δ 1) (splittingEnd T δ 1) :=
      Icc_subset_Icc hss hte
    have hh := hK.eq_kernelEvolution_of_heat_solution_on_subinterval has hst₁ htT
      (isHeatSolution_of_contMDiffOn S.base.metric s t (y j)
        ((hY.smooth j).mono (prod_mono hsub Subset.rfl))
        (fun t' ht' z => (hY.heat j t' (hsub ht') z).mono hsub)) t ⟨hst₁.le, le_rfl⟩ x
    rw [hK.kernelEvolution_eq_integral has hst₁.le htT x (y j s)] at hh
    exact hh
  -- the second moment
  have hmom := hY.second_moment_bounds hS hK hg ha le_rfl
    (fun t' ht' => hflow ⟨lt_of_le_of_lt ha ht'.1, ht'.2⟩)
    (fun t' ht' => hcar ⟨ha.trans ht'.1, by rw [hend] at ht'; linarith [ht'.2, hδ.1]⟩)
    hδ one_pos (⟨by rw [hae]; linarith, by rw [hend]; linarith [hδ.2]⟩ :
      s ∈ Ioo (splittingStart T δ 1) (splittingEnd T δ 1)) j
  obtain ⟨-, hF⟩ := hmom
  have hF4 : (∫ z, y j s z ^ 2 ∂conjugateKernelMeasure S.base.metric K T p s) ≤
      4 * (T - s) := by
    have hq : δ * 1 ^ 2 / (s - splittingStart T δ 1) ≤ 1 := by
      rw [div_le_one (by linarith), one_pow, mul_one]
      linarith [hδ.2]
    refine hF.trans ?_
    linarith [mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ 2 * (T - s))]
  -- `Prop_int_ealphaf`
  have hE : (∫ z, Real.exp (1 / 2 * kernelPotential S.base.metric K s T p z)
      ∂conjugateKernelMeasure S.base.metric K T p s) ≤ Real.exp (Module.finrank ℝ E) := by
    refine (integral_exp_kernelPotential_le S hS hflow hg hK has hsT le_rfl p
      (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2)) hR).trans ?_
    apply Real.exp_le_exp.mpr
    have hq : (T - s) / τ ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have e : (T - s) * (pstarLinR (Module.finrank ℝ E) / τ) =
        -((Module.finrank ℝ E : ℝ) / 2) * ((T - s) / τ) := by unfold pstarLinR; ring
    rw [e]
    have hn0 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left hq hn0]
  -- the measure comparison without the trivial weight
  set u := y j s with hu_def
  set f := kernelPotential S.base.metric K s T p with hf_def
  set Cw := pstarLinCw (Module.finrank ℝ E) A with hCw_def
  have hCw : 0 < Cw := weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _
  have hcomp' : conjugateKernelMeasure S.base.metric K t x s ≤
      ENNReal.ofReal Cw • (conjugateKernelMeasure S.base.metric K T p s).withDensity
        (fun z => ENNReal.ofReal (Real.exp (1 / 4 * f z))) := by
    have h1 : (conjugateKernelMeasure S.base.metric K t x s).withDensity
        (fun z => ENNReal.ofReal (Real.exp (0 * kernelPotential S.base.metric K s t x z))) =
        conjugateKernelMeasure S.base.metric K t x s := by
      simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one]
      exact withDensity_one
    rw [← h1]
    exact hcomp
  -- the pointwise Young inequality
  let G : M → ℝ := fun z => 1 / (2 * m) * u z ^ 2 + m / 2 * Real.exp (1 / 2 * f z)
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
  have huint : Integrable u (conjugateKernelMeasure S.base.metric K t x s) :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGc : Continuous G := by
    simp only [G]
    fun_prop
  have hGint : Integrable G (conjugateKernelMeasure S.base.metric K T p s) :=
    hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : ∫⁻ z, ENNReal.ofReal |u z| ∂conjugateKernelMeasure S.base.metric K t x s ≤
      ENNReal.ofReal Cw * ∫⁻ z, ENNReal.ofReal (G z)
        ∂conjugateKernelMeasure S.base.metric K T p s := by
    have hwm : Measurable fun z => ENNReal.ofReal (Real.exp (1 / 4 * f z)) :=
      (Real.continuous_exp.comp (continuous_const.mul hf)).measurable.ennreal_ofReal
    have hum : Measurable fun z => ENNReal.ofReal |u z| :=
      hu.abs.measurable.ennreal_ofReal
    calc _ ≤ ∫⁻ z, ENNReal.ofReal |u z| ∂(ENNReal.ofReal Cw •
          (conjugateKernelMeasure S.base.metric K T p s).withDensity
            (fun z => ENNReal.ofReal (Real.exp (1 / 4 * f z)))) :=
          lintegral_mono' hcomp' le_rfl
      _ = ENNReal.ofReal Cw * ∫⁻ z, ENNReal.ofReal |u z| ∂(conjugateKernelMeasure
          S.base.metric K T p s).withDensity
            (fun z => ENNReal.ofReal (Real.exp (1 / 4 * f z))) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = ENNReal.ofReal Cw * ∫⁻ z, ENNReal.ofReal (Real.exp (1 / 4 * f z)) *
          ENNReal.ofReal |u z| ∂conjugateKernelMeasure S.base.metric K T p s := by
          rw [lintegral_withDensity_eq_lintegral_mul _ hwm hum]
          rfl
      _ ≤ _ := by gcongr with z; exact hpt z
  have hA2 : (∫ z, |u z| ∂conjugateKernelMeasure S.base.metric K t x s) ≤
      Cw * ∫ z, G z ∂conjugateKernelMeasure S.base.metric K T p s := by
    rw [← ofReal_integral_eq_lintegral_ofReal huint.abs
        (Eventually.of_forall fun z => abs_nonneg (u z)),
      ← ofReal_integral_eq_lintegral_ofReal hGint (Eventually.of_forall hG0),
      ← ENNReal.ofReal_mul hCw.le] at hL
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hCw.le (integral_nonneg hG0))).mp hL
  have hA3 : (∫ z, G z ∂conjugateKernelMeasure S.base.metric K T p s) =
      1 / (2 * m) * (∫ z, u z ^ 2 ∂conjugateKernelMeasure S.base.metric K T p s)
        + m / 2 * ∫ z, Real.exp (1 / 2 * f z) ∂conjugateKernelMeasure S.base.metric K T p s := by
    have h2 : Integrable (fun z => u z ^ 2) (conjugateKernelMeasure S.base.metric K T p s) :=
      (hu.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h3 : Integrable (fun z => Real.exp (1 / 2 * f z))
        (conjugateKernelMeasure S.base.metric K T p s) :=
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
  have hfin : 1 / (2 * m) * (∫ z, u z ^ 2 ∂conjugateKernelMeasure S.base.metric K T p s) +
      m / 2 * (∫ z, Real.exp (1 / 2 * f z) ∂conjugateKernelMeasure S.base.metric K T p s) ≤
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
  calc |y j t x|
      ≤ ∫ z, |u z| ∂conjugateKernelMeasure S.base.metric K t x s := by
        rw [hrep]; exact abs_integral_le_integral_abs
    _ ≤ Cw * ∫ z, G z ∂conjugateKernelMeasure S.base.metric K T p s := hA2
    _ ≤ Cw * ((4 * ((W : ℝ) + 4 * pstarLinKappa (Module.finrank ℝ E) * ((W : ℝ) + 1)) +
        Real.exp (Module.finrank ℝ E)) / 2 * m) := by
        rw [hA3]; exact mul_le_mul_of_nonneg_left hfin hCw.le
    _ = cwbWindowConstant (Module.finrank ℝ E) A W * m := by
        rw [hCw_def]; unfold cwbWindowConstant; ring

end Generic

open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.SmoothKernel
open Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open MeasureTheory.ProbabilityMeasure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The slab transport cost of a limit row is the row's Riemannian one**, at the untranslated
times, for the row kernel on `[Tᵢ - εᵢ⁻¹, Tᵢ]`. -/
theorem LimitRow.lrcb_slab_kernel_riemannianWassersteinOne_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : LimitRow.{u} E Y) (τ : Z.slabPair.times) (q₁ q₂ : Z.slabPair.flow.SpaceTime)
    (h₁ : τ ≤ q₁.time) (h₂ : τ ≤ q₂.time) (x₁ x₂ : Z.M)
    (hx₁ : Subtype.val q₁.point = x₁) (hx₂ : Subtype.val q₂.point = x₂) (s u₁ u₂ : ℝ)
    (hs : s = Z.T + τ) (hu₁ : u₁ = Z.T + q₁.time) (hu₂ : u₂ = Z.T + q₂.time)
    (has : splittingStart Z.T Z.tolerance 1 ≤ s) (k₁ : s ≤ u₁) (k₂ : u₁ ≤ Z.T)
    (k₃ : s ≤ u₂) (k₄ : u₂ ≤ Z.T) :
    wassersteinOnePrimal (Z.slabPair.flow.kernelProbability τ q₁.time h₁ q₁.point)
        (Z.slabPair.flow.kernelProbability τ q₂.time h₂ q₂.point) =
      riemannianWassersteinOne (Z.S.base.metric s)
        (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel has k₁ k₂ x₁)
        (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel has k₃ k₄ x₂) := by
  obtain ⟨t₁, q₁⟩ := q₁
  obtain ⟨t₂, q₂⟩ := q₂
  change τ ≤ t₁ at h₁
  change τ ≤ t₂ at h₂
  subst hx₁ hx₂ hs hu₁ hu₂
  have hτ0 : Z.shiftStart ≤ (τ : ℝ) := τ.2.1
  have ht₁ : (t₁ : ℝ) ≤ 0 := t₁.2.2
  have ht₂ : (t₂ : ℝ) ≤ 0 := t₂.2.2
  refine (ofConjugateHeatFlowSupport_wassersteinOnePrimal_kernel Z.slabConjugate τ t₁ t₂ h₁ h₂
    q₁ q₂).trans ?_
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
  refine key _ _ _ _ _ _ ?_ (Z.shift_conjugateKernelMeasure_gen t₁ _ τ)
    (Z.shift_conjugateKernelMeasure_gen t₂ _ τ)
  rw [LimitRow.shiftMetric_apply]

variable (E) in
/-- **Child (b-bd), proved: `LimitRowSplittingCoordBoundStatement`.** See the module
docstring. -/
theorem limitRowSplittingCoordBound (k : ℕ) : LimitRowSplittingCoordBoundStatement.{u} E k := by
  intro _ Y Z y htol hsplit φ R C hlim x _ hx
  have hR : R.times = Iic 0 := hlim.2.1
  have hconc := (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated
  obtain ⟨h0, -⟩ := hlim.2.2.2.2.1
  have hne : Nonempty (R.flow.Slice ⟨0, h0⟩) :=
    nonempty_of_isProbabilityMeasure (R.conjugate.probability ⟨0, h0⟩ : Measure _)
  let o : R.flow.SpaceTime := ⟨⟨0, h0⟩, Classical.choice hne⟩
  have ho : (o.time : ℝ) = 0 := rfl
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, (x.time : ℝ) = s₀ := ⟨_, rfl⟩
  have hx0 : s₀ < 0 := hs₀ ▸ hx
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
    R.flow.pastKernelBall rl μ Λ₁ ∩ {x' | (x'.time : ℝ) < s₀ / 2}
  have hUo : IsOpen U := (R.flow.isOpen_pastKernelBall rl μ Λ₁).inter
    (isOpen_lt R.flow.continuous_time continuous_const)
  have hxU : x ∈ U := ⟨⟨hrx, hΛ₁⟩, by change (x.time : ℝ) < s₀ / 2; linarith⟩
  obtain ⟨W, hWr⟩ : ∃ W : ℝ≥0, (W : ℝ) = 2 - s₀ := ⟨⟨2 - s₀, by linarith⟩, rfl⟩
  obtain ⟨Λ, hΛr⟩ : ∃ Λ : ℝ≥0, (Λ : ℝ) = Λ₁ + 1 := ⟨⟨Λ₁ + 1, by positivity⟩, rfl⟩
  refine ⟨U, hUo.mem_nhds hxU, lrcbWindowConstant (Module.finrank ℝ E) Y Λ W, ?_⟩
  intro κ hκ x' hx' sq hsq xs hxs
  obtain ⟨⟨hrx', hW'⟩, hx't⟩ := hx'
  have hx't' : (x'.time : ℝ) < s₀ / 2 := hx't
  have hrx'r : s₀ - 1 < (x'.time : ℝ) := hrx'
  obtain ⟨ps, hps, hpsc⟩ := cwb_poleConverges hlim hκ o ho
  obtain ⟨xs', hxs', hxsc'⟩ := hxs
  have hord : (limitRowFamily Z φ R (none.map κ)).times.OrdConnected := by
    rw [show (limitRowFamily Z φ R (none.map κ)).times = Iic 0 from hlim.2.1]
    exact ordConnected_Iic
  have hev := limitToRowKernelWasserstein_le.{u, u} (C.reindex (Option.map κ))
    (fun t => hlim.2.2.2.2.2.1 t) (fun t => hlim.2.2.2.2.2.2.1 t) hord R.subset o x' ps xs'
    hpsc hxsc' bl rl hro hrx' (by change s₀ - 2 < s₀ - 1; linarith) (Λ₁ : ℝ≥0∞)
    (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal_pos.2 (by norm_num)) hW'.le
  have hsev : ∀ᶠ n in atTop, sq n ∈ Ioo (s₀ - 1) (s₀ / 2) :=
    hsq (Ioo_mem_nhds hrx'r hx't')
  have hδφ : Tendsto (fun n => (Z (φ (κ n))).tolerance) atTop (𝓝 0) :=
    htol.comp (hlim.1.comp hκ).tendsto_atTop
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  have hW0 : (0 : ℝ) ≤ (W : ℝ) := W.coe_nonneg
  have hτ0 : 0 ≤ lrcbTau (Module.finrank ℝ E) Λ W :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg _)))
      (by linarith)
  have hc0 : 0 < 1 / (2 * (lrcbTau (Module.finrank ℝ E) Λ W + W + 2)) :=
    div_pos one_pos (by linarith)
  have hc : 0 < min (1 / (2 * (lrcbTau (Module.finrank ℝ E) Λ W + W + 2))) (-s₀ / 2) :=
    lt_min hc0 (by linarith)
  filter_upwards [hev, hsev, (tendsto_order.1 hδφ).2 _ hc] with n hn hsn hdn j
  have hδ := (Z (φ (κ n))).tolerance_mem
  have hd1 := hdn.trans_le (min_le_left _ _)
  have hd2 := hdn.trans_le (min_le_right _ _)
  have hinv := (inv_lt_inv₀ hc0 hδ.1).2 hd1
  rw [one_div, inv_inv] at hinv
  have hss : splittingStart (Z (φ (κ n))).T (Z (φ (κ n))).tolerance 1 =
      (Z (φ (κ n))).T - (Z (φ (κ n))).tolerance⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hse : splittingEnd (Z (φ (κ n))).T (Z (φ (κ n))).tolerance 1 =
      (Z (φ (κ n))).T - (Z (φ (κ n))).tolerance := by
    simp only [splittingEnd, one_pow, mul_one]
  have hshift : (Z (φ (κ n))).shiftStart ≤ s₀ - 2 := by
    rw [(Z (φ (κ n))).shiftStart_eq, hss]
    linarith
  let τv : (Z (φ (κ n))).slabPair.times := ⟨s₀ - 2, ⟨hshift, by linarith⟩⟩
  have hp0 : ((ps n).time : ℝ) = 0 := (hps n).1
  have hxt : ((xs' n).time : ℝ) = sq n := (hxs' n).1
  have hτ₁ : τv ≤ (ps n).time := by
    change s₀ - 2 ≤ ((ps n).time : ℝ)
    rw [hp0]; linarith
  have hτ₂ : τv ≤ (xs' n).time := by
    change s₀ - 2 ≤ ((xs' n).time : ℝ)
    rw [hxt]; linarith [hsn.1]
  have hb := hn τv le_rfl hτ₁ hτ₂
  have hstart : splittingStart (Z (φ (κ n))).T (Z (φ (κ n))).tolerance 1 ≤
      (Z (φ (κ n))).T - (W : ℝ) := by
    rw [hss, hWr]; linarith
  have hr₁ : (Z (φ (κ n))).T - (W : ℝ) ≤ (Z (φ (κ n))).T := by linarith
  have hrt : (Z (φ (κ n))).T - (W : ℝ) ≤ (Z (φ (κ n))).T + sq n := by
    rw [hWr]; linarith [hsn.1]
  have htT : (Z (φ (κ n))).T + sq n ≤ (Z (φ (κ n))).T := by linarith [hsn.2]
  have hte : (Z (φ (κ n))).T + sq n ≤ splittingEnd (Z (φ (κ n))).T (Z (φ (κ n))).tolerance 1 := by
    rw [hse]; linarith [hsn.2]
  have heq := (Z (φ (κ n))).lrcb_slab_kernel_riemannianWassersteinOne_eq τv (ps n) (xs' n) hτ₁ hτ₂
    (Z (φ (κ n))).p (xs n) (hps n).2 (hxs' n).2 ((Z (φ (κ n))).T - (W : ℝ)) (Z (φ (κ n))).T
    ((Z (φ (κ n))).T + sq n)
    (by change _ = (Z (φ (κ n))).T + (s₀ - 2); rw [hWr]; ring)
    (by rw [hp0, add_zero]) (by rw [hxt]) hstart hr₁ le_rfl hrt htT
  have hfin2 : ((Λ₁ : ℝ≥0∞) + ENNReal.ofReal (1 / 2)).toReal = (Λ₁ : ℝ) + 1 / 2 := by
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (by norm_num)]
  have hrow : (riemannianWassersteinOne ((Z (φ (κ n))).S.base.metric ((Z (φ (κ n))).T - W))
      (conjugateKernelProbability (Z (φ (κ n))).S.base.metric (Z (φ (κ n))).K
        (Z (φ (κ n))).heatKernel hstart hr₁ le_rfl (Z (φ (κ n))).p)
      (conjugateKernelProbability (Z (φ (κ n))).S.base.metric (Z (φ (κ n))).K
        (Z (φ (κ n))).heatKernel hstart hrt htT (xs n))).toReal ≤ Λ := by
    rw [← heq]
    refine (ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩) hb).trans ?_
    rw [hfin2, hΛr]
    linarith
  exact IsStrongSplittingMap.abs_le_lrcbWindow (Z (φ (κ n))).S (Z (φ (κ n))).isSolutionOn
    (Z (φ (κ n))).heatKernel (Z (φ (κ n))).locallySmooth (Z (φ (κ n))).regularSlab
    (Z (φ (κ n))).window le_rfl hδ (hsplit _) (Z (φ (κ n))).entropy hinv.le j hstart hr₁ hrt
    htT hte hrow

/-! ## The J214 closers without `hbd` -/

/-- **(S2′-Gen) over hComp-Gen, (a′-Gen) and (b-lines-Gen)**: `centredPastTiedLinesGen'_of_lines`
with (b-bd) `limitRowSplittingCoordBound (n - 2)`. -/
theorem centredPastTiedLinesGen'_of_comp_lines {n : ℕ}
    (hComp : Thm1550CompletenessStatement.{u} E n 2 (n - 2))
    (ha' : CentredPastBaseChangeTransportStatementGen'.{u} E n)
    (hlines : LimitRowTiedLinesOfTieStatementGen.{u} E n (n - 2)) :
    CentredPastTiedLinesStatementGen'.{u} E n :=
  centredPastTiedLinesGen'_of_lines hComp (limitRowSplittingCoordBound E (n - 2)) ha' hlines

/-- **(α2a′-Gen) over (W-Gen), hComp-Gen, (a′-Gen) and (b-lines-Gen)**, without `hbd`. -/
theorem centredLimitWindowGradientLinesGen'_of_comp_lines {n : ℕ}
    (hW : CentredPastWindowTiedLimitStatementGen.{u} E n)
    (hComp : Thm1550CompletenessStatement.{u} E n 2 (n - 2))
    (ha' : CentredPastBaseChangeTransportStatementGen'.{u} E n)
    (hlines : LimitRowTiedLinesOfTieStatementGen.{u} E n (n - 2)) :
    CentredLimitWindowGradientLinesStatementGen'.{u} E n :=
  centredLimitWindowGradientLinesGen'_of_baseChangeLines hW hComp
    (limitRowSplittingCoordBound E (n - 2)) ha' hlines

/-- **(S2′) at `n = 4` over (a′) and (b-lines)**, without `hbd`. -/
theorem centredPastTiedLines'_of_lines
    (ha' : CentredPastBaseChangeTransportStatement'.{u} E)
    (hlines : LimitRowTiedLinesOfTieStatement.{u} E) :
    CentredPastTiedLinesStatement'.{u} E :=
  centredPastTiedLines'_of_baseChangeLines (limitRowSplittingCoordBound E 2) ha' hlines

/-- **The frozen `n = 4` spacetime splitting over hComp, (a′) and (b-lines)**, without `hbd`. -/
theorem centredLimitSpacetimeSplitting_of_lines
    (hComp : Thm1550CompletenessStatement.{u} E 4 2 2)
    (ha' : CentredPastBaseChangeTransportStatement'.{u} E)
    (hlines : LimitRowTiedLinesOfTieStatement.{u} E) :
    CentredLimitSpacetimeSplittingStatement.{u} E :=
  centredLimitSpacetimeSplitting_of_baseChangeLines hComp (limitRowSplittingCoordBound E 2) ha'
    hlines

/-- **(α2a′) at `n = 4` over hComp, (a′) and (b-lines)**, without `hbd`. -/
theorem centredLimitWindowGradientLines'_of_lines
    (hComp : Thm1550CompletenessStatement.{u} E 4 2 2)
    (ha' : CentredPastBaseChangeTransportStatement'.{u} E)
    (hlines : LimitRowTiedLinesOfTieStatement.{u} E) :
    CentredLimitWindowGradientLinesStatement'.{u} E :=
  centredLimitWindowGradientLines'_of_baseChangeLines hComp (limitRowSplittingCoordBound E 2) ha'
    hlines

end RicciFlow.Bamler.Structure
