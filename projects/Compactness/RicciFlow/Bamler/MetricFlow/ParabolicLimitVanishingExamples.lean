/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitVanishingCanonical
import RicciFlow.Bamler.MetricFlow.ParabolicLimitVanishingSup
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClausesExamples
import RicciFlow.Bamler.MetricFlow.RegularChartMeasureExamples

/-!
# Non-vacuity of lane B8's pieces (Theorem 9.24(b))

Lane B8 of Theorem 9.24 (TeX l.6275–6287; scouts S-924B §2 and S-924C §2).

- B8.M runs on the `0`-dimensional chart of the one-point flow, with `Y` the whole stage.
- B8.mass and B8.v run on the constant one-point sequence (`pointPair_setting`) at a regular
  point, with `D' = 0`. A nonempty flowed ball keeps its mass and density at `T₀` in a nonsingular
  flow, so a nonempty ball with vanishing mass or density needs a singular limit flow; the library
  has no such example.
- B8.1: `StageIdentification` is inhabited for every stage once `D' ≤ 0`, and then every
  hypothesis of B8.1 holds, given a stage and two times after `t(x_∞) + T*`. The library has no
  concrete `ParabolicStage` (stages come from `exists_parabolicStage` under its hypotheses).
-/

open Set Filter MeasureTheory Topology
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.VanishingExamples

open Lemma923Map.Examples RegularClausesExamples MetricFlowPair.FullExtensionExample
open RicciFlow.Geometry

/-- The slice ball of a nonpositive radius is empty. Infrastructure for the examples (P). -/
theorem notMem_sliceBall_of_nonpos {I : Set ℝ} {𝓜 : Type*} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlowSpacetime I 𝓜) {x y : 𝓜} {r : ℝ} (hr : r ≤ 0) : y ∉ 𝓢.sliceBall x r :=
  fun hy => by simpa [ENNReal.ofReal_eq_zero.2 hr] using hy.2

/-- **Non-vacuity of B8.M** (TeX l.6283–6285): on the one-point flow over `ℝ`, its `0`-dimensional
regular chart `φ` (`onePointChart`), `c = φ(·, 0)`, `Y = E = ℝ⁰`, `ι = id`, and the canonical
density of the point mass before `t* = 1`, every hypothesis holds with `Y` nonempty. -/
example := measure_setOf_eq_lintegral_of_isChartDensityBefore (F := onePoint (univ : Set ℝ))
  (onePointChart.metric 0) (mem_univ 0) one_pos
  (isChartDensityBefore_nonterminalDensity ordConnected_univ (onePointConjugate univ)
    fun tm htm => absurd (lt_add_one tm) (htm.2 (mem_univ _)).not_gt)
  (c := fun y => onePointChart.toSpaceTime (y, ⟨0, mem_univ 0⟩)) isOpen_univ
  (fun _ _ _ _ hab => congrArg Prod.fst (onePointChart.injective_toSpaceTime hab))
  (fun y _ => ⟨onePointChart, univ_mem, _, rfl⟩)
  (fun y _ => ⟨onePointChart, rfl, univ, isOpen_univ, mem_univ y, subset_rfl, id, contMDiffOn_id,
    mem_univ 0, fun y' _ => ⟨rfl, fun e₁ e₂ => by rw [mfderiv_id]; rfl⟩⟩)
  MeasurableSet.univ subset_rfl

/-- The regular point `φ(0, 0)` of the one-point sequence (`pointPair_regularClauses`). -/
abbrev x₀ : pointPair.flow.regularPart := ⟨_, pointPair_regularClauses.1⟩

/-- **Non-vacuity of B8.mass** (TeX l.6279–6287): on `pointPair_setting`, at `x₀`, with `D' = 0`,
`T₀ = 0`, `t* = 1`, `t₁ = 1/2`, `s_i = -1/(i+1)` and `μ̃ = μ^∞` before `1`. -/
example := tendsto_survivalSliceSet_zero_of_distinguished (hI := fun _ => ordConnected_univ)
  (hIn := fun _ => nontrivial_univ) (hcompat := pointPair_setting.regularPartsCompatible')
  pointPair_setting x₀ 0 0 1 one_pos
  ⟨1 / 2, mem_univ _, by norm_num, by norm_num⟩
  (pointPair.conjugate.restrict pointPair.flow inter_subset_left)
  (fun i : ℕ => ⟨-(1 / ((i : ℝ) + 1)), mem_univ _⟩)
  (fun i => (neg_neg_of_pos (by positivity) : -(1 / ((i : ℝ) + 1)) < 0))
  (by simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).neg)
  (by
    have h : ∀ s, survivalSliceSet (P := fun _ => pointPair) (fun _ => ordConnected_univ)
        (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' x₀ 0 s = ∅ :=
      fun s => eq_empty_of_forall_notMem fun _ ⟨_, _, hy, _⟩ =>
        notMem_sliceBall_of_nonpos _ le_rfl hy
    simp only [h, measure_empty, tendsto_const_nhds])

/-- **Non-vacuity of B8.v** (TeX l.6209–6212): on `pointPair_setting`, at `x₀`, with `D' = 0`,
`T₀ = 0`, the guard time `1`, and `vInf` the canonical density itself. -/
example := supTendstoZero_of_isChartDensityBefore_of_nonterminal (hI := fun _ => ordConnected_univ)
  (hIn := fun _ => nontrivial_univ) (hcompat := pointPair_setting.regularPartsCompatible')
  pointPair_setting x₀ 0 0 ⟨1, mem_univ _, one_pos⟩
  (fun _ _ => ⟨1, one_pos, fun _ _ _ hy => (notMem_sliceBall_of_nonpos _ le_rfl hy).elim⟩)
  (nonterminalDensity ordConnected_univ pointPair.conjugate)
  (isChartDensityBefore_nonterminalDensity ordConnected_univ pointPair.conjugate
    fun tm htm => absurd (lt_add_one tm) (htm.2 (mem_univ _)).not_gt)

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

variable (C J) in
/-- **B8's bundle is inhabited** once the flowed ball is empty (`D' ≤ 0`): `Y = Y₀ = ∅`, and
`slice_eq` holds since the slice ball is empty. Data for the examples (P). -/
def emptyStageIdentification (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    (xInf : (P none).flow.SpaceTime) (h : xInf ∈ (P none).flow.regularPart) {D' : ℝ}
    (a' Tstar : ℝ) (hD' : D' ≤ 0) : StageIdentification C J St xInf h D' a' Tstar where
  Y := ∅
  isOpen_Y := isOpen_empty
  isCompact_closure_Y := by simp
  χ _ := xInf
  mem_regularPart _ _ _ hy := (notMem_empty _ hy).elim
  mem_smoothSet _ _ _ hy := (notMem_empty _ hy).elim
  injOn _ _ := injOn_empty _
  Y₀ := ∅
  isOpen_Y₀ := isOpen_empty
  Y₀_subset := subset_rfl
  slice_eq _ _ _ := ⟨fun ⟨_, hy, _⟩ => (notMem_sliceBall_of_nonpos _ hD' hy).elim,
    fun ⟨_, hy, _⟩ => (notMem_empty _ hy).elim⟩
  tendsto_within _ _ _ hy := (notMem_empty _ hy).elim
  isometry _ hp := (notMem_empty _ hp.2).elim

/-- **Non-vacuity of B8.1, given a stage** (TeX l.6275–6287): with `D' ≤ 0`, two times
`t₁ < t₂` of `I^∞` after `t(x_∞) + T*`, `t* = t₂`, `μ̃ = μ^∞` before `t₂`, `ṽ = v^∞` and `w = 0`,
every hypothesis of B8.1 holds. -/
example {H : ℝ≥0} (hS : Setting P C J H) (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    (xInf : (P none).flow.SpaceTime) (h : xInf ∈ (P none).flow.regularPart) {D' a' Tstar b' : ℝ}
    (hD' : D' ≤ 0) (ha' : a ≤ a') (ha'0 : a' < 0) (hT0 : 0 < Tstar) (hTb' : Tstar < b')
    (hb' : b' ≤ b) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ (P none).times) (ht₂ : t₂ ∈ (P none).times)
    (hTt₁ : (xInf.time : ℝ) + Tstar < t₁) (ht₁₂ : t₁ < t₂) :=
  supTendstoZero_of_stage_extension hS St xInf h ha' ha'0 hT0 hTb' hb'
    (emptyStageIdentification C J St xInf h a' Tstar hD')
    (fun _ _ => ⟨1, one_pos, fun _ _ _ hy => (notMem_sliceBall_of_nonpos _ hD' hy).elim⟩)
    t₂ (hTt₁.trans ht₁₂) ⟨t₁, ht₁, hTt₁, ht₁₂⟩ _ _
    (isChartDensityBefore_nonterminalDensity (hI none) (P none).conjugate
      fun _ htm => htm.2 ht₂)
    (fun _ => 0) continuousOn_const fun _ _ _ hy => (notMem_empty _ hy).elim

end Bamler.MetricFlow.SmoothConvergence.VanishingExamples

end
