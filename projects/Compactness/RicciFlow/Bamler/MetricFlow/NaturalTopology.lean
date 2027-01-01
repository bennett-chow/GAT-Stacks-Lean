/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicBall
import Mathlib.Tactic.Push
/-! # The natural topology of a metric flow
The exact openness rule in journal Definition 3.32 supplies the topology laws.
Proposition 3.34(a, b) uses the journal's left-accumulation hypothesis in (b).
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The natural metric-flow topology, defined by the exact small-radius rule. -/
instance naturalTopology (F : MetricFlow.{u} I) : TopologicalSpace F.SpaceTime where
  IsOpen U := ∀ x ∈ U, ∃ r : ℝ≥0, 0 < r ∧
    ∀ r' : ℝ≥0, 0 < r' → r' ≤ r →
      ∀ hb : (x.time : ℝ) - (r' ^ 2 : ℝ≥0) ∈ I, F.parabolicBall x r' hb ⊆ U
  isOpen_univ := by
    intro x _
    exact ⟨1, by norm_num, fun _ _ _ _ => subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV x hx
    obtain ⟨r, hr, hUr⟩ := hU x hx.1
    obtain ⟨s, hs, hVs⟩ := hV x hx.2
    refine ⟨min r s, lt_min hr hs, ?_⟩
    intro r' hr' hle hb y hy
    exact ⟨hUr r' hr' (hle.trans (min_le_left _ _)) hb hy,
      hVs r' hr' (hle.trans (min_le_right _ _)) hb hy⟩
  isOpen_sUnion := by
    intro S hS x hx
    obtain ⟨U, hUS, hxU⟩ := hx
    obtain ⟨r, hr, hUr⟩ := hS U hUS x hxU
    exact ⟨r, hr, fun r' hr' hle hb y hy => ⟨U, hUS, hUr r' hr' hle hb hy⟩⟩

/-- The openness rule is exactly the defining small-radius condition. -/
theorem isOpen_natural_iff (F : MetricFlow.{u} I) (U : Set F.SpaceTime) :
    IsOpen U ↔ ∀ x ∈ U, ∃ r : ℝ≥0, 0 < r ∧
    ∀ r' : ℝ≥0, 0 < r' → r' ≤ r →
      ∀ hb : (x.time : ℝ) - (r' ^ 2 : ℝ≥0) ∈ I, F.parabolicBall x r' hb ⊆ U := Iff.rfl

/-- The real-valued time map is continuous in the natural topology. -/
theorem continuous_time (F : MetricFlow.{u} I) :
    Continuous (fun x : F.SpaceTime => (x.time : ℝ)) := by
  rw [continuous_def]
  intro U hU x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (x.time : ℝ) hx
  let r : ℝ≥0 := ⟨Real.sqrt (ε / 2), Real.sqrt_nonneg _⟩
  have hr : 0 < r := by
    change 0 < Real.sqrt (ε / 2)
    positivity
  have hs : (r : ℝ) ^ 2 = ε / 2 := by
    change (Real.sqrt (ε / 2)) ^ 2 = ε / 2
    exact Real.sq_sqrt (by positivity)
  refine ⟨r, hr, ?_⟩
  intro r' hr' hle hb y hy
  obtain ⟨hyl, hyu, _⟩ := hy
  apply hball
  change dist (y.time : ℝ) x.time < ε
  rw [Real.dist_eq, abs_lt]
  have hsq : (r' : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ r'.coe_nonneg (by exact_mod_cast hle) 2
  change (x.time : ℝ) - (r' ^ 2 : ℝ≥0) ≤ y.time at hyl
  simp only [NNReal.coe_pow] at hyl hyu
  constructor <;> linarith

/-- A point without sufficiently small admissible parabolic balls is isolated. -/
theorem isOpen_singleton_of_no_small_parabolicBall (F : MetricFlow.{u} I)
    (x : F.SpaceTime) (r : ℝ≥0) (hr : 0 < r)
    (hgap : ∀ r' : ℝ≥0, 0 < r' → r' ≤ r →
      (x.time : ℝ) - (r' ^ 2 : ℝ≥0) ∉ I) : IsOpen ({x} : Set F.SpaceTime) := by
  intro y hy
  have hxy : y = x := mem_singleton_iff.mp hy
  subst y
  exact ⟨r, hr, fun r' hr' hle hb => False.elim (hgap r' hr' hle hb)⟩

/-- Times strictly below t occur arbitrarily close to t. -/
def IsLeftAccumulationTime (I : Set ℝ) (t : ℝ) : Prop :=
  ∀ ε > 0, ∃ s ∈ I, t - ε < s ∧ s < t

/-- Left accumulation produces an admissible positive radius below any positive bound. -/
theorem exists_parabolicRadius_le (F : MetricFlow.{u} I) (x : F.SpaceTime)
    (ht : IsLeftAccumulationTime I x.time) (r : ℝ≥0) (hr : 0 < r) :
    ∃ r' : ℝ≥0, 0 < r' ∧ r' ≤ r ∧ (x.time : ℝ) - (r' ^ 2 : ℝ≥0) ∈ I := by
  obtain ⟨s, hs, hsl, hsu⟩ := ht ((r : ℝ) ^ 2) (by positivity)
  let r' : ℝ≥0 := ⟨Real.sqrt ((x.time : ℝ) - s), Real.sqrt_nonneg _⟩
  have hsq : (r' : ℝ) ^ 2 = (x.time : ℝ) - s := by
    change Real.sqrt ((x.time : ℝ) - s) ^ 2 = (x.time : ℝ) - s
    exact Real.sq_sqrt (sub_nonneg.mpr hsu.le)
  have hr' : 0 < r' := by change 0 < Real.sqrt ((x.time : ℝ) - s); positivity
  have hle : r' ≤ r := by
    exact_mod_cast (show (r' : ℝ) ≤ r by nlinarith [r'.coe_nonneg, r.coe_nonneg])
  refine ⟨r', hr', hle, ?_⟩
  have heq : (x.time : ℝ) - (r' ^ 2 : ℝ≥0) = s := by
    simp only [NNReal.coe_pow]
    linarith
  simpa only [heq] using hs

/-- The ordinary metric ball in the center slice lies in the parabolic ball. -/
theorem slice_ball_subset_parabolicBall (F : MetricFlow.{u} I)
    (t : I) (x : F.Slice t) (r : ℝ≥0) (hb : (t : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) :
    (fun y : F.Slice t => (⟨t, y⟩ : F.SpaceTime)) '' Metric.ball x (r : ℝ) ⊆
      F.parabolicBall ⟨t, x⟩ r hb := by
  rintro _ ⟨y, hy, rfl⟩
  have hmem : (⟨t, y⟩ : F.SpaceTime) ∈ F.parabolicNeighborhood ⟨t, x⟩ r 0 0 (by simp) := by
    rw [F.mem_parabolicNeighborhood_zero_time_iff]
    simpa only [Metric.mem_ball, dist_comm] using hy
  exact F.parabolicNeighborhood_mono ⟨t, x⟩ le_rfl bot_le bot_le (by simp) hb hmem

/-- The slice inclusion is continuous at a left-accumulation time. -/
theorem continuous_sliceInclusion (F : MetricFlow.{u} I) (t : I)
    (ht : IsLeftAccumulationTime I t) :
    Continuous (fun y : F.Slice t => (⟨t, y⟩ : F.SpaceTime)) := by
  rw [continuous_def]
  intro U hU
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨r, hr, hUr⟩ := (F.isOpen_natural_iff U).mp hU ⟨t, x⟩ hx
  obtain ⟨r', hr', hle, hb⟩ := F.exists_parabolicRadius_le ⟨t, x⟩ ht r hr
  refine ⟨(r' : ℝ), by exact_mod_cast hr', ?_⟩
  intro y hy
  exact hUr r' hr' hle hb (F.slice_ball_subset_parabolicBall t x r' hb ⟨y, hy, rfl⟩)

/-- Every point at a time isolated from the left is open as a singleton. -/
theorem isOpen_singleton_of_not_leftAccumulation (F : MetricFlow.{u} I) (x : F.SpaceTime)
    (ht : ¬ IsLeftAccumulationTime I x.time) : IsOpen ({x} : Set F.SpaceTime) := by
  classical
  unfold IsLeftAccumulationTime at ht
  push Not at ht
  obtain ⟨ε, hε, hgap⟩ := ht
  let r : ℝ≥0 := ⟨Real.sqrt (ε / 2), Real.sqrt_nonneg _⟩
  have hr : 0 < r := by change 0 < Real.sqrt (ε / 2); positivity
  have hsq : (r : ℝ) ^ 2 = ε / 2 := by
    change Real.sqrt (ε / 2) ^ 2 = ε / 2
    exact Real.sq_sqrt (by positivity)
  apply F.isOpen_singleton_of_no_small_parabolicBall x r hr
  intro r' hr' hle hb
  have hsmall : (r' : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 :=
    pow_le_pow_left₀ r'.coe_nonneg (by exact_mod_cast hle) 2
  have hpos : (0 : ℝ) < r' := by exact_mod_cast hr'
  have hlt : (x.time : ℝ) - ε < (x.time : ℝ) - (r' ^ 2 : ℝ≥0) := by
    simp only [NNReal.coe_pow]
    linarith
  have hge := hgap ((x.time : ℝ) - (r' ^ 2 : ℝ≥0)) hb hlt
  simp only [NNReal.coe_pow] at hge
  nlinarith

/-- An isolated-time singleton is a neighborhood of its point. -/
theorem singleton_mem_nhds_of_not_leftAccumulation (F : MetricFlow.{u} I)
    (x : F.SpaceTime) (ht : ¬ IsLeftAccumulationTime I x.time) :
    ({x} : Set F.SpaceTime) ∈ 𝓝 x :=
  (F.isOpen_singleton_of_not_leftAccumulation x ht).mem_nhds (mem_singleton x)

end Bamler.MetricFlow
