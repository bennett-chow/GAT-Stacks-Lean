/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenSplit
import RicciFlow.Analysis.Sequences.FiniteTestDepth

/-! # The regular-fiber selector in dimension `n`, with an eventual energy bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`,
`eq_int_nabf_4_bound` and `eq_properties_Sigma` (lines 6942–6952).

The frozen child (1b) `SplitFiberSelectorStatementGen` asks for the fiber energy bound
`splitFiberEnergyGen ≤ L(A)` on **every** row. Its source proof bounds
`∫ |∇f|⁴ |ω_k| dν_t` by Hölder with `‖∇y_i‖_{L^q(ν_t)}`, `q > k = n - 2`, and these come
from hypercontractivity (`IsStrongSplittingMap.gradient_lp_sq_le_of_time_ratio`), which
needs `q - 1 ≤ |c| / |t|` with `c` in the splitting band `(-δ⁻¹, -δ)`. For a row with
`δ = 1/4` and `t ∈ (-2, -1)` this gives only `q < 5`, so for `n ≥ 7` the strong splitting
hypotheses of an early row do not supply the bound (the Gaussian case shows that this
exponent range is sharp for hypercontractivity). The source only uses late rows.

This file therefore states the add-only sibling `SplitFiberSelectorEventualStatementGen`,
whose energy bound holds eventually, shows that the frozen (1b) implies it, that it
suffices for `SplitFiberGoodSelectionStatementGen`
(`splitFiberGoodSelectionGen_of_children_eventual`), and proves it over two children:

* `SplitFiberSardStatementGen`: on each row the parameters `(t, a)` with `t ∈ (-2, -1)` of
  non-regular fibers form a null set (Sard for `(t, y)`);
* `SplitFiberEnergyMarkovStatementGen`: on late rows and at every `t ∈ (-2, -1)`, the values
  `a` with fiber energy above `L(A)` have outer measure at most `1/4` (Fatou, Tonelli and the
  energy bound, then Markov).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Statements -/

/-- **Sibling of (1b) with an eventual energy bound.** As `SplitFiberSelectorStatementGen`,
except that `splitFiberEnergyGen ≤ L` is only asked on late rows. -/
def SplitFiberSelectorEventualStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ A : ℝ, ∃ L : ℝ, 0 ≤ L ∧
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  ∀ P : ∀ i, ℕ → ℝ → (X i).data.M → Prop,
  (∀ m : ℕ, Tendsto (fun i => volume (splitProjectedBadSetGen (X i) (y i) (P i m) m))
    atTop (𝓝 0)) →
  ∃ (t : ℕ → ℝ) (a : ℕ → Fin (n - 2) → ℝ),
    (∀ i, t i ∈ Ioo (-2 : ℝ) (-1)) ∧ (∀ i j, a i j ∈ Ioo (-1 : ℝ) 1) ∧
    (∀ i, RegularSplitFiber (X i) (y i) (t i) (a i)) ∧
    (∀ᶠ i in atTop, splitFiberEnergyGen (X i) (y i) (t i) (a i) ≤ ENNReal.ofReal L) ∧
    ∀ m : ℕ, ∀ᶠ i in atTop, ∀ x ∈ splitFiber (y i) (t i) (a i),
      kernelPotential (X i).data.S.base.metric (X i).kernel (t i) 0
        (X i).data.basepoint x ≤ (m : ℝ) →
      P i m (t i) x

/-- **Child (Sard for `(t, y)`).** On each normalized row, the parameters `(t, a)` with
`t ∈ (-2, -1)` whose fiber `y(t, ·)⁻¹(a)` is not regular form a Lebesgue-null set.

Why true: `y` is smooth on the splitting band `[-δ⁻¹, -δ] ⊇ [-2, -1]`; by Sard
(`ContMDiff.sard_of_isCompact`) applied to `φ(t, x) = (t, y(t, x))` on the compact set
`[-2, -1] × M` the critical values of `φ` are null, and at a regular value `(t, a)` of
`φ` the spatial differential of `y(t, ·)` is onto at every point of the fiber, since
`dφ(s, v) = (s, s ∂_t y + d_x y(v))`. -/
def SplitFiberSardStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y → ∀ i,
    volume {p : ℝ × (Fin (n - 2) → ℝ) |
      p.1 ∈ Ioo (-2 : ℝ) (-1) ∧ ¬ RegularSplitFiber (X i) (y i) p.1 p.2} = 0

/-- **Child (Markov for the fiber energy).** For an entropy budget `A` there is `L ≥ 0`
such that on late normalized rows, at every `t ∈ (-2, -1)`, the values `a` of fiber
energy above `L` have outer measure at most `1/4`.

Why true: the fiber energy is at most `liminf_j` of the measurable functions
`a ↦ (2ρ_j)^{-k} ∫_{|y - a| < ρ_j} |∇f|⁴ |ω_k| dν_t`, `ρ_j → 0`, whose integrals over `a`
equal `∫ |∇f|⁴ |ω_k| dν_t` (Tonelli). By Fatou this bounds `∫ E(t, a) da`. Hadamard gives
`|ω_k| ≤ ∏ |∇y_i|`, and Hölder with the moment bound for `∫ |∇f|⁸ dν_t` and the
hypercontractive bound `‖∇y_i‖_{L^{2k}(ν_t)}² ≤ 1 + δ` on late rows
(`IsStrongSplittingMap.gradient_lp_sq_le_on_epsilon_band`) bounds that by `C(n)`;
`L = 4 C(n)` and Markov finish.

**Off-route.** The per-time bound at every `t` is not supported by the source, whose
`|∇f|⁴` bounds (`Prop_improved_L2`, `eq_int_nabf_4_bound`) are time-integrated; the route
selects `(a, t')` jointly instead (`Prop173FloorSelectionGenJoint.lean`). -/
def SplitFiberEnergyMarkovStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ A : ℝ, ∃ L : ℝ, 0 ≤ L ∧
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  ∀ᶠ i in atTop, ∀ t ∈ Ioo (-2 : ℝ) (-1),
    volume {a : Fin (n - 2) → ℝ |
      ENNReal.ofReal L < splitFiberEnergyGen (X i) (y i) t a} ≤ 1 / 4

/-! ## The frozen child gives the sibling, and the sibling suffices -/

/-- The frozen (1b) implies its eventual sibling. -/
theorem splitFiberSelectorEventualGen_of_selector {n : ℕ}
    (h : SplitFiberSelectorStatementGen.{u} E n) :
    SplitFiberSelectorEventualStatementGen.{u} E n := by
  intro hdim hn A
  obtain ⟨L, hL, hsel⟩ := h hdim hn A
  refine ⟨L, hL, fun X δ y hrows P hP => ?_⟩
  obtain ⟨t, a, ht, ha, hreg, hen, hgood⟩ := hsel X δ y hrows P hP
  exact ⟨t, a, ht, ha, hreg, Eventually.of_forall hen, hgood⟩

/-- **The good-fiber selection in dimension `n` over (1a), the sibling of (1b), (1c) and
(1d).** As `splitFiberGoodSelectionGen_of_children`; the energy bound is only used on late
rows. -/
theorem splitFiberGoodSelectionGen_of_children_eventual {n : ℕ}
    (h1a : SplitFiberStoppingTestStatementGen.{u} E n)
    (h1b : SplitFiberSelectorEventualStatementGen.{u} E n)
    (h1c : SplitFiberPassingPointStatementGen.{u} E n)
    (h1d : SplitFiberOscillationStatementGen.{u} E n) :
    SplitFiberGoodSelectionStatementGen.{u} E n := by
  intro hdim hn A X δ y hrows εc hεc
  obtain ⟨L, -, hsel⟩ := h1b hdim hn A
  choose ε₀ Cosc hε₀ hCosc hosc using fun m : ℕ => h1d hdim hn A (m : ℝ) L
  set ε' : ℕ → ℝ := fun m => min (εc m) (ε₀ m) with hε'def
  have hε' : ∀ m, ε' m ∈ Ioc (0 : ℝ) (1 / 4) := fun m =>
    ⟨lt_min (hεc m).1 (hε₀ m).1, (min_le_left _ _).trans (hεc m).2⟩
  choose σbar hσbar hpass using fun m : ℕ => h1c hdim hn A (m : ℝ) (ε' m) (hε' m)
  choose σ rmin hσ hrmin hbad using fun m : ℕ => h1a hdim hn A m (σbar m) (hσbar m)
  obtain ⟨t, a, ht, ha, hreg, hen, hP⟩ := hsel X δ y hrows
    (fun i m t x => splitStoppingTestGen (X i) (y i) (σ m) (rmin m) t x)
    (fun m => hbad m X δ y hrows)
  refine ⟨t, a, ht, ha, hreg, fun m => ⟨Cosc m, hCosc m, ?_⟩⟩
  have hε'pos : 0 < ε' m := (hε' m).1
  have hε'le : ε' m ≤ εc m := min_le_left _ _
  have hεc1 : εc m < 1 := (hεc m).2.trans_lt (by norm_num)
  filter_upwards [hP m, hpass m (σ m) (hσ m) (rmin m) (hrmin m) X δ y hrows,
    hosc m (ε' m) ⟨hε'pos, min_le_right _ _⟩ X δ y hrows, hen] with i hPi hpi hoi heni
  have hgood : ∀ x ∈ splitFiber (y i) (t i) (a i),
      kernelPotential (X i).data.S.base.metric (X i).kernel (t i) 0
        (X i).data.basepoint x ≤ (m : ℝ) →
      ∀ h ∈ Ioc (0 : ℝ) (1 / 10), SplitPassingAtScaleGen (X i) (y i) (t i) x (ε' m) h :=
    fun x hx hf => hpi (t i) (Ioo_subset_Icc_self (ht i)) x hf (hPi x hx hf)
  refine ⟨fun x hx hf h hh => ?_, fun x hx x' hx' h hh hhr hf hd => ?_⟩
  · exact (hgood x hx hf h hh).mono hε'pos hε'le hεc1
  · exact hoi (t i) (ht i) (a i) (hreg i) heni x hx x' hx' h hh hhr hf
      (hgood x hx hf h hh) hd

/-! ## One-row selection in the parameter box -/

/-- In the box `(-2, -1) × (-1, 1)^k`: given a set `D` of outer measure `< 1/4` and, for
each time, a set `G t` of outer measure `≤ 1/4`, some `(t, a)` of the box avoids `D` and
`a ∉ G t`. The slice of a measurable hull of `D` is small at some time (Tonelli). -/
theorem exists_mem_splitBox_avoiding {k : ℕ} (D : Set (ℝ × (Fin k → ℝ)))
    (hD : volume D < 1 / 4) (G : ℝ → Set (Fin k → ℝ))
    (hG : ∀ t ∈ Ioo (-2 : ℝ) (-1), volume (G t) ≤ 1 / 4) :
    ∃ t ∈ Ioo (-2 : ℝ) (-1), ∃ a : Fin k → ℝ, (∀ j, a j ∈ Ioo (-1 : ℝ) 1) ∧
      (t, a) ∉ D ∧ a ∉ G t := by
  classical
  set H := toMeasurable volume D with hHdef
  have hHm : MeasurableSet H := measurableSet_toMeasurable _ _
  have hHv : volume H < 1 / 4 := by rw [hHdef, measure_toMeasurable]; exact hD
  have hslice : ∃ t ∈ Ioo (-2 : ℝ) (-1), volume (Prod.mk t ⁻¹' H) < 1 / 4 := by
    by_contra hno
    push Not at hno
    have h1 : (1 / 4 : ℝ≥0∞) ≤ ∫⁻ t in Ioo (-2 : ℝ) (-1), volume (Prod.mk t ⁻¹' H) := by
      calc (1 / 4 : ℝ≥0∞) = ∫⁻ _ in Ioo (-2 : ℝ) (-1), (1 / 4 : ℝ≥0∞) := by
            rw [setLIntegral_const, Real.volume_Ioo]; norm_num
        _ ≤ _ := setLIntegral_mono' measurableSet_Ioo (fun t ht => hno t ht)
    have h2 : ∫⁻ t in Ioo (-2 : ℝ) (-1), volume (Prod.mk t ⁻¹' H) ≤ volume H := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hHm]
      exact setLIntegral_le_lintegral _ _
    exact absurd (h1.trans h2) (not_le.mpr hHv)
  obtain ⟨t, ht, hts⟩ := hslice
  refine ⟨t, ht, ?_⟩
  set Q : Set (Fin k → ℝ) := univ.pi fun _ => Ioo (-1 : ℝ) 1 with hQdef
  have hQ : 1 ≤ volume Q := by
    rw [hQdef, Real.volume_pi_Ioo, Finset.prod_const]
    exact one_le_pow₀ (by norm_num)
  by_contra hno
  push Not at hno
  have hsub : Q ⊆ (Prod.mk t ⁻¹' H) ∪ G t := by
    intro a ha
    by_cases hDa : (t, a) ∈ D
    · exact Or.inl (subset_toMeasurable _ _ hDa)
    · exact Or.inr (hno a (fun j => ha j (mem_univ j)) hDa)
  have hle := (hQ.trans (measure_mono hsub)).trans (measure_union_le _ _)
  have hlt : volume (Prod.mk t ⁻¹' H) + volume (G t) < 1 :=
    calc volume (Prod.mk t ⁻¹' H) + volume (G t) < 1 / 4 + 1 / 4 :=
          ENNReal.add_lt_add_of_lt_of_le
            (ne_top_of_le_ne_top (by norm_num) (hG t ht)) hts (hG t ht)
      _ ≤ 1 := by
          rw [ENNReal.div_add_div_same]
          exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  exact absurd hle (not_le.mpr hlt)

/-! ## The sibling over its two children -/

/-- **The eventual selector over Sard and the energy Markov bound.** At row `i` the box
point avoids the critical parameters, the projected failures of the cutoffs `m ≤ d i`
(when their total outer measure is below `1/4`; `d i → ∞`) and, on late rows, the values
of energy above `L`. -/
theorem splitFiberSelectorEventualGen_of_children {n : ℕ}
    (hsard : SplitFiberSardStatementGen.{u} E n)
    (hmk : SplitFiberEnergyMarkovStatementGen.{u} E n) :
    SplitFiberSelectorEventualStatementGen.{u} E n := by
  classical
  intro hdim hn A
  obtain ⟨L, hL, hmark⟩ := hmk hdim hn A
  refine ⟨L, hL, fun X δ y hrows P hP => ?_⟩
  let B := fun i m => splitProjectedBadSetGen (X i) (y i) (P i m) m
  have hfinite (j : ℕ) : ∀ᶠ i in atTop,
      (∑ m ∈ Finset.range (j + 1), volume (B i m)) < 1 / 4 := by
    have hs := tendsto_finsetSum (Finset.range (j + 1)) (fun m _ => hP m)
    have hs' : Tendsto (fun i => ∑ m ∈ Finset.range (j + 1), volume (B i m))
        atTop (𝓝 0) := by simpa only [Finset.sum_const_zero] using hs
    exact hs'.eventually (isOpen_Iio.mem_nhds (by norm_num))
  obtain ⟨d, hd, hdi⟩ := RicciFlow.Analysis.exists_finite_test_depth_tendsto_atTop
    (fun j i => (∑ m ∈ Finset.range (j + 1), volume (B i m)) < 1 / 4) hfinite
  let Crit := fun i => {p : ℝ × (Fin (n - 2) → ℝ) |
    p.1 ∈ Ioo (-2 : ℝ) (-1) ∧ ¬ RegularSplitFiber (X i) (y i) p.1 p.2}
  let U := fun i => if (∑ m ∈ Finset.range (d i + 1), volume (B i m)) < 1 / 4
    then ⋃ m ∈ Finset.range (d i + 1), B i m else ∅
  let D := fun i => U i ∪ Crit i
  have hDv (i : ℕ) : volume (D i) < 1 / 4 := by
    refine (measure_union_le _ _).trans_lt ?_
    rw [hsard hdim hn A X δ y hrows i, add_zero]
    by_cases h : (∑ m ∈ Finset.range (d i + 1), volume (B i m)) < 1 / 4
    · simp only [U, ite_eq_left h]
      exact (measure_biUnion_finset_le _ _).trans_lt h
    · simp only [U, ite_eq_right h, measure_empty]
      norm_num
  let Big := fun i t => {a : Fin (n - 2) → ℝ |
    ENNReal.ofReal L < splitFiberEnergyGen (X i) (y i) t a}
  let G := fun i t => if (∀ t ∈ Ioo (-2 : ℝ) (-1), volume (Big i t) ≤ 1 / 4)
    then Big i t else ∅
  have hGv (i : ℕ) : ∀ t ∈ Ioo (-2 : ℝ) (-1), volume (G i t) ≤ 1 / 4 := by
    intro t ht
    by_cases h : ∀ t ∈ Ioo (-2 : ℝ) (-1), volume (Big i t) ≤ 1 / 4
    · simp only [G, ite_eq_left h]
      exact h t ht
    · simp only [G, ite_eq_right h, measure_empty]
      exact bot_le
  choose t ht a ha hDa hGa using fun i =>
    exists_mem_splitBox_avoiding (D i) (hDv i) (G i) (hGv i)
  refine ⟨t, a, ht, fun i j => ha i j, ?_, ?_, ?_⟩
  · intro i
    by_contra h
    exact hDa i (Or.inr ⟨ht i, h⟩)
  · filter_upwards [hmark X δ y hrows] with i hi
    by_contra h
    apply hGa i
    change a i ∈ (if _ then Big i (t i) else ∅)
    rw [ite_eq_left hi]
    exact lt_of_not_ge h
  · intro m
    filter_upwards [hdi, hd.eventually (eventually_ge_atTop m)] with i hi hmi x hx hf
    by_contra hnot
    apply hDa i
    left
    simp only [U, ite_eq_left (hi (d i) le_rfl)]
    apply mem_iUnion₂.mpr
    refine ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
    have hxa : ∀ j, y i j (t i) x = a i j := hx
    refine ⟨(x, t i), ⟨ht i, fun j => ?_, hf, hnot⟩, ?_⟩
    · rw [hxa j]
      exact ha i j
    · simp only [Prod.mk.injEq, true_and]
      funext j
      exact hxa j

end RicciFlow.Bamler.Structure
