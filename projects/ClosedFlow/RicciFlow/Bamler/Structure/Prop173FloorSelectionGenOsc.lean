/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenSplit
import RicciFlow.Bamler.Structure.PotentialSublevelEntropyGen
import RicciFlow.Bamler.Structure.WeightedInnerSlab
import RicciFlow.Bamler.Entropy.NashDoubling

/-! # `Prop_Slicing_c` in dimension `n`, reduced to one small-scale child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`, lines
6954–6975, with `Lem_almost_eucl_slice_loc`.

This file reduces child (1d) `SplitFiberOscillationStatementGen E n` to one named child,
`SplitFiberSmallScaleOscillationStatementGen E n`, which is the single-source, fixed-tolerance,
small-scale form of the same estimate with a pointed Nash entropy floor at `x` in place of the
potential cutoff (`splitFiberOscillationGen_of_smallScale`). The reduction does three things.

* **Uniformity in `ε`.** Passing data at a tolerance `ε ≤ η` is passing data at `η`
  (`SplitPassingAtScaleGen.mono`), so the child is only used at the one tolerance `η` it
  chooses.
* **Large scales.** Above `h_s = min(1/20, √(η/10))` the crude bound
  `|e^{-f(x)/4} - e^{-f(x')/4}| ≤ e^{B₀/4} ≤ (e^{B₀/4} h_s^{-1/4}) h^{1/4}` is used, with
  the potential floor `f ≥ -B₀(n, A)` on the slices `[-2,-1]`
  (`ClosedUnitRicciSource.slice_potential_lower_gen`, the dimension-`n` form of
  `unitSlicePotentialLower`).
* **Small scales.** For `h ≤ h_s` the age `η⁻¹ h²` is at most `1/10`, so `Cl_Y_prime_F`
  (`ClosedUnitRicciSource.entropy_lower_on_potential_sublevel_gen`) and the monotonicity of the
  Nash entropy give the entropy floor at `(x, t)` and age `η⁻¹ h²`; the splitting windows of the
  child hold on every row, since `kernelStart ≤ -δ⁻¹ ≤ -4`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-! ## The child -/

/-- **Child: `Prop_Slicing_c` at small scales and one tolerance.** Bamler III, proof of
`Prop_Slicing`, lines 6954–6975, with `Lem_almost_eucl_slice_loc`. For an entropy floor `Y`
and an energy bound `L` there are a tolerance `η ≤ 1/4` and a constant `C` such that, on a
single normalized source (pole time `0`, unit strong coordinates `y` at tolerance `δ ≤ 1/4`,
regular kernel slab, staticity), on a regular fiber `Σ = y(t, ·)⁻¹(a)`, `t ∈ [-2,-1]`, of
energy `≤ L`: if `h ≤ min(1/10, r_Rm(x, t))`, the pointed Nash entropy at `(x, t)` and age
`η⁻¹ h²` is `≥ -Y`, the coordinates are caloric on `[t - η⁻¹ h², t + h²]` (the windows of the
unit map), and `x` has the passing data at tolerance `η` and scale `h`, then `e^{-f/4}`
oscillates by at most `C h^{1/4}` on the intrinsic `h/10`-ball of `x` in `Σ`.

Why true: this is the hypothesis list of the four-dimensional
`SelectedFiberSliceChartStatement` (proved, `selectedFiberSliceChart`) with `n - 2`
coordinates. With `y' = B(y - y(x))` strong `(n - 2, η, h)`-splitting, `det B ≠ 0` and
`r_Rm ≥ h`, `Lem_almost_eucl_slice_loc` (`η ≤ η̄(Y)`) makes `B^Σ(x, .9h)` (the fiber of `y'`
through `x` is `Σ`) a disk with principal curvatures `≤ 10⁻³ h⁻¹` and injectivity radius
`≥ c(Y) h`. By the coarea formula the energy is `∫_Σ |∇f|⁴ (4π|t|)^{-n/2} e^{-f} dH²`, so
`∫_{B^Σ(x,.9h)} |∇^Σ e^{-f/4}|⁴ ≤ 4⁻⁴ (8π)^{n/2} L`, and the two-dimensional Morrey inequality
with `p = 4` gives the oscillation `≤ C(Y) L^{1/4} h^{1/2} ≤ C h^{1/4}`. The energy carries no
Jacobian factor, so neither `|B|` nor `det B` needs a bound (the four-dimensional energy weight
has no `|ω|` factor, which is where its `2 / det B` comes from).

Size: 1.5–3k lines (dimension four: `SliceChart*`, `SelectedFiberSlice*`, ~5k lines with
Fin 4 charts); the iterated two-scalar regular levels must be replaced by the level set of
`n - 2` scalars. -/
def SplitFiberSmallScaleOscillationStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ Y L : ℝ,
  ∃ η C : ℝ, η ∈ Ioc (0 : ℝ) (1 / 4) ∧ 0 ≤ C ∧
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
    X.time = 0 → δ ∈ Ioc (0 : ℝ) (1 / 4) → X.kernelStart ≤ splittingStart 0 δ 1 →
    Icc X.kernelStart 0 ⊆ X.domain.regular →
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    X.almostStatic δ →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ a : Fin (n - 2) → ℝ,
    RegularSplitFiber X y t a →
    splitFiberEnergyGen X y t a ≤ ENNReal.ofReal L →
    ∀ x ∈ splitFiber y t a, ∀ x' ∈ splitFiber y t a, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
    X.kernelStart ≤ splittingStart t η h →
    splittingStart 0 δ 1 ≤ splittingStart t η h →
    t + h ^ 2 ≤ splittingEnd 0 δ 1 →
    h ≤ (curvatureRadius X.data.S x t).toReal →
    -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η h) t x →
    SplitPassingAtScaleGen X y t x η h →
    subsetPathEDist (X.data.S.base.metric t) (splitFiber y t a) x x' <
      ENNReal.ofReal (h / 10) →
    |Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x / 4) -
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x' / 4)| ≤
      C * h ^ (1 / 4 : ℝ)

/-! ## The potential floor on the slices, dimension `n` -/

/-- The arithmetic of the two-scale comparison. -/
private theorem entropy_floor_arith {N1 N2 m lq A : ℝ} (h2 : N1 - m / 2 * lq ≤ N2)
    (hl : lq ≤ 9) (hm : 1 ≤ m) (hN : -A ≤ N1) : -(A + 5 * m) ≤ N2 := by
  have hmul : m / 2 * lq ≤ m / 2 * 9 := mul_le_mul_of_nonneg_left hl (by linarith only [hm])
  linarith only [h2, hmul, hN, hm]

/-- The pole entropy floor at age `121/50 = 2 (11/10)²` of a normalized source, from the
two-scale Nash comparison with the static scalar floor `R ≥ -1`. -/
private theorem ClosedUnitRicciSource.pole_entropy_floor_gen
    (hn0 : 0 < Module.finrank ℝ E) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart 0 δ 1) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hst : X.almostStatic δ) :
    -(A + 5 * (Module.finrank ℝ E : ℝ)) ≤
      pointedNashEntropy X.data.S.base.metric X.kernel (0 - 121 / 50) 0 X.data.basepoint := by
  let S := X.data.S
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hK : IsEvolvingHeatKernel S.base.metric X.kernelStart 0 X.kernel := by
    have hh := X.isKernel
    rwa [htime] at hh
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo X.kernelStart 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc X.kernelStart 0 ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have hR (x : X.data.M) : (-1 : ℝ) ≤ S.scalar (0 - 121 / 50) x := by
    have hband : (0 - 121 / 50 : ℝ) ∈ Icc (splittingStart X.time δ 1)
        (splittingEnd X.time δ 1) := by
      simp only [splittingStart, splittingEnd, htime, one_pow, mul_one, zero_sub]
      constructor <;> linarith only [hinv, hδ.2]
    have hh := hst.scalar_lower (0 - 121 / 50) hband x
    simp only [inv_one, one_pow, mul_one] at hh
    exact (by linarith only [hδ.2] : (-1 : ℝ) ≤ -δ).trans hh
  have hh := pointedNashEntropy_two_scale S X.data.isSolution hK hg le_rfl hflow hcarrier
    hn0 (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 121 / 50)
    (by linarith only [ha4] : (121 / 50 : ℝ) ≤ 0 - X.kernelStart) X.data.basepoint hR
  have hnR : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn0
  set q : ℝ := 121 / 50 / 1 * (1 - 2 * (-1) / (Module.finrank ℝ E : ℝ) * (121 / 50 - 1))
    with hqdef
  have hc : 2 * (-1 : ℝ) / (Module.finrank ℝ E : ℝ) ≥ -2 := by
    rw [ge_iff_le, le_div_iff₀ (by linarith only [hnR])]
    linarith only [hnR]
  have hq : q ≤ 10 := by
    rw [hqdef]
    nlinarith only [hc]
  have hlog : Real.log q ≤ 9 :=
    (Real.log_le_sub_one_of_pos hh.1).trans (by linarith only [hq])
  have hN' : -A ≤ pointedNashEntropy S.base.metric X.kernel (0 - 1) 0 X.data.basepoint := by
    simpa only [ClosedUnitRicciSource.entropy, htime] using hN
  have h2 := hh.2.1
  simp only [SolutionOn.family] at h2
  exact entropy_floor_arith h2 hlog hnR hN'

/-- **The potential floor on the slices `[-2,-1]`, dimension `n`.** The dimension-`n` form of
`unitSlicePotentialLower`: the inner-slab bound `kernelPotential_ge_on_inner_slab` at radius
`11/10` with the pole entropy floor at age `2 (11/10)²`. -/
theorem ClosedUnitRicciSource.slice_potential_lower_gen
    (hn0 : 0 < Module.finrank ℝ E) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart 0 δ 1) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hst : X.almostStatic δ) {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1))
    (x : X.data.M) :
    -weightedPotentialLowerConstant (Module.finrank ℝ E) (A + 5 * (Module.finrank ℝ E : ℝ)) ≤
      kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x := by
  have : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn0⟩
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hK : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
    have hh := X.isKernel
    rwa [htime] at hh
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo X.kernelStart 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc X.kernelStart 0 ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have hP := X.pole_entropy_floor_gen hn0 A htime hδ ha hJ hN hst
  exact kernelPotential_ge_on_inner_slab X.data.S X.data.isSolution hflow hcarrier hg hK
    (r := 11 / 10) (by norm_num; linarith only [ha4]) (by norm_num) le_rfl
    ⟨by norm_num; linarith only [ht.1], by linarith only [ht.2]⟩ X.data.basepoint
    (by norm_num at hP ⊢; exact hP) x

/-! ## Assembly -/

/-- **`Prop_Slicing_c` in dimension `n` over its small-scale child.** -/
theorem splitFiberOscillationGen_of_smallScale {n : ℕ}
    (hC : SplitFiberSmallScaleOscillationStatementGen.{u} E n) :
    SplitFiberOscillationStatementGen.{u} E n := by
  intro hdim hn A G L
  have hn0 : 0 < Module.finrank ℝ E := by omega
  obtain ⟨η, C, hη, hC0, hmain⟩ :=
    hC hdim hn (potentialSublevelEntropyBudgetGen (Module.finrank ℝ E) A G) L
  set B0 : ℝ :=
    weightedPotentialLowerConstant (Module.finrank ℝ E) (A + 5 * (Module.finrank ℝ E : ℝ))
    with hB0def
  set hs : ℝ := min (1 / 20) (Real.sqrt (η / 10)) with hsdef
  have hhs : 0 < hs := lt_min (by norm_num) (Real.sqrt_pos.mpr (by linarith only [hη.1]))
  set Bu : ℝ := Real.exp (B0 / 4) with hBudef
  refine ⟨η, max C (Bu / hs ^ (1 / 4 : ℝ)), hη, le_max_of_le_left hC0, ?_⟩
  intro ε hε X δ y hrows
  refine Filter.Eventually.of_forall fun i => ?_
  intro t ht a hreg hen x hx x' hx' h hh hhr hf hpass hd
  have htime := hrows.time_eq i
  have hδ : δ i ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hrows.tolerance_pos i, hrows.tolerance_le i⟩
  have hinv : 4 ≤ (δ i)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have hst0 : splittingStart 0 (δ i) 1 ≤ -4 := by
    simp only [splittingStart, one_pow, mul_one, zero_sub]
    linarith only [hinv]
  have hks : (X i).kernelStart ≤ -4 := (hrows.kernel_start i).trans hst0
  have htI : t ∈ Icc (-2 : ℝ) (-1) := ⟨ht.1.le, ht.2.le⟩
  by_cases hsmall : h ≤ hs
  · -- small scales: the child at tolerance `η`
    have hh2 : h ^ 2 ≤ η / 10 := by
      have h1 : h ≤ Real.sqrt (η / 10) := hsmall.trans (min_le_right _ _)
      have h2 := pow_le_pow_left₀ hh.1.le h1 2
      rwa [Real.sq_sqrt (by linarith only [hη.1])] at h2
    have hτ : η⁻¹ * h ^ 2 ≤ 1 / 10 := by
      calc η⁻¹ * h ^ 2 ≤ η⁻¹ * (η / 10) :=
            mul_le_mul_of_nonneg_left hh2 (inv_nonneg.mpr hη.1.le)
        _ = 1 / 10 := by rw [← mul_div_assoc, inv_mul_cancel₀ hη.1.ne']
    have hτ0 : 0 < η⁻¹ * h ^ 2 := mul_pos (inv_pos.mpr hη.1) (pow_pos hh.1 2)
    have hstart : splittingStart t η h = t - η⁻¹ * h ^ 2 := rfl
    have hW1 : (X i).kernelStart ≤ splittingStart t η h := by
      rw [hstart]; linarith only [hks, ht.1, hτ]
    have hW2 : splittingStart 0 (δ i) 1 ≤ splittingStart t η h := by
      rw [hstart]; linarith only [hst0, ht.1, hτ]
    have hW3 : t + h ^ 2 ≤ splittingEnd 0 (δ i) 1 := by
      have hh2' : h ^ 2 ≤ 1 / 100 := by nlinarith only [hh.1, hh.2]
      simp only [splittingEnd, one_pow, mul_one, zero_sub]
      linarith only [ht.2, hh2', hδ.2]
    -- the entropy floor at age `1/10`, then at age `η⁻¹ h²`
    have hy : Real.exp (-G / 4) / 2 ≤ Real.exp (-kernelPotential (X i).data.S.base.metric
        (X i).kernel t 0 (X i).data.basepoint x / 4) := by
      have h1 : Real.exp (-G / 4) ≤ Real.exp (-kernelPotential (X i).data.S.base.metric
          (X i).kernel t 0 (X i).data.basepoint x / 4) :=
        Real.exp_le_exp.mpr (by linarith only [hf])
      linarith only [h1, Real.exp_pos (-G / 4)]
    have h0 := (X i).entropy_lower_on_potential_sublevel_gen hn0 A G htime hδ
      (by rw [htime]; exact hrows.kernel_start i) (by rw [htime]; exact hrows.regular i)
      (hrows.entropy i) (hrows.static i) htI x hy
    have hJ := hrows.regular i
    have hK : IsEvolvingHeatKernel (X i).data.S.base.metric (X i).kernelStart 0
        (X i).kernel := by
      have hh' := (X i).isKernel
      rwa [htime] at hh'
    have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
    have hflow : Ioo (X i).kernelStart t ⊆ (X i).domain.regular :=
      fun s hs' => hJ ⟨hs'.1.le, hs'.2.le.trans (by linarith only [ht.2])⟩
    have hcarrier : Icc (X i).kernelStart t ⊆ (X i).domain.carrier :=
      fun s hs' => (X i).domain.regular_subset
        (hJ ⟨hs'.1, hs'.2.trans (by linarith only [ht.2])⟩)
    have hmono := pointedNashEntropy_antitoneOn_scale (X i).data.S (X i).data.isSolution hK hg
      (by linarith only [ht.2] : t ≤ 0) hflow hcarrier hn0 x
    have hcmp := hmono ⟨hτ0, by linarith only [hτ, hks, ht.1]⟩
      ⟨by norm_num, by linarith only [hks, ht.1]⟩ hτ
    have hNash : -potentialSublevelEntropyBudgetGen (Module.finrank ℝ E) A G ≤
        pointedNashEntropy (X i).data.S.base.metric (X i).kernel (splittingStart t η h) t x := by
      rw [hstart]; exact h0.trans hcmp
    have hpη : SplitPassingAtScaleGen (X i) (y i) t x η h :=
      hpass.mono hε.1 hε.2 (by linarith only [hη.2])
    have hosc := hmain (X i) (δ i) (y i) htime hδ (hrows.kernel_start i) hJ (hrows.split i)
      (hrows.static i) t htI a hreg hen x hx x' hx' h hh hW1 hW2 hW3 hhr hNash hpη hd
    exact hosc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hh.1.le _))
  · -- large scales: the crude bound from the potential floor
    rw [not_le] at hsmall
    have hlow (z : (X i).data.M) :
        Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
          (X i).data.basepoint z / 4) ≤ Bu := by
      have hz := (X i).slice_potential_lower_gen hn0 A htime hδ (hrows.kernel_start i)
        (hrows.regular i) (hrows.entropy i) (hrows.static i) htI z
      exact Real.exp_le_exp.mpr (by rw [← hB0def] at hz; linarith only [hz])
    have hdiff : |Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
          (X i).data.basepoint x / 4) -
        Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
          (X i).data.basepoint x' / 4)| ≤ Bu := by
      rw [abs_sub_le_iff]
      constructor
      · linarith only [hlow x, Real.exp_pos (-kernelPotential (X i).data.S.base.metric
          (X i).kernel t 0 (X i).data.basepoint x' / 4)]
      · linarith only [hlow x', Real.exp_pos (-kernelPotential (X i).data.S.base.metric
          (X i).kernel t 0 (X i).data.basepoint x / 4)]
    have hsq : 0 < hs ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hhs _
    have hpow : hs ^ (1 / 4 : ℝ) ≤ h ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hhs.le hsmall.le (by norm_num)
    calc _ ≤ Bu := hdiff
      _ = Bu / hs ^ (1 / 4 : ℝ) * hs ^ (1 / 4 : ℝ) := by field_simp
      _ ≤ max C (Bu / hs ^ (1 / 4 : ℝ)) * h ^ (1 / 4 : ℝ) :=
        mul_le_mul (le_max_right _ _) hpow hsq.le
          ((div_pos (Real.exp_pos _) hsq).le.trans (le_max_right _ _))

end RicciFlow.Bamler.Structure
