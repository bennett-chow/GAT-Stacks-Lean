/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith

/-! # Local representatives and sharp estimates in a length metric -/

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace MeasureTheory

/-- Local continuous versions glue uniquely on the overlaps, since the
measure sees every open set. A countable subcover gives global a.e. equality. -/
theorem exists_continuous_version_of_locally {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {u : X → ℝ}
    (h : ∀ x, ∃ (U : Set X) (f : X → ℝ),
      IsOpen U ∧ x ∈ U ∧ ContinuousOn f U ∧ u =ᵐ[μ.restrict U] f) :
    ∃ f : X → ℝ, Continuous f ∧ u =ᵐ[μ] f := by
  choose U v op mem cont eq using h
  let f (x : X) := v x x
  have agree (x : X) : EqOn f (v x) (U x) := by
    intro y hy
    have a : u =ᵐ[μ.restrict (U y ∩ U x)] v y :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (eq y)
    have b : u =ᵐ[μ.restrict (U y ∩ U x)] v x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (eq x)
    exact Measure.eqOn_open_of_ae_eq (a.symm.trans b) ((op y).inter (op x))
      ((cont y).mono inter_subset_left) ((cont x).mono inter_subset_right) ⟨mem y, hy⟩
  refine ⟨f, continuous_iff_continuousAt.mpr ?_, ?_⟩
  · intro x
    exact ((cont x).congr (agree x)).continuousAt ((op x).mem_nhds (mem x))
  · obtain ⟨T, small, all⟩ := TopologicalSpace.isOpen_iUnion_countable U op
    have cover : (⋃ i ∈ T, U i) = univ := by
      rw [all, eq_univ_iff_forall]
      exact fun x => mem_iUnion.mpr ⟨x, mem x⟩
    have hfull : u =ᵐ[μ.restrict (⋃ i ∈ T, U i)] f := by
      apply (ae_restrict_biUnion_iff U small (fun x => u x = f x)).mpr
      intro i _
      filter_upwards [eq i, ae_restrict_mem (μ := μ) (op i).measurableSet] with x h₁ hx
      exact h₁.trans (agree i hx).symm
    rwa [cover, Measure.restrict_univ] at hfull

end MeasureTheory

namespace Metric

variable {X Z : Type*} [TopologicalSpace X] [MetricSpace Z] {a : X → Z} {f : X → ℝ}

/-- The labelling map measures lengths in the target distance. Only curves
whose time is arbitrarily close to that distance are required. -/
def HasShortCurves (a : X → Z) : Prop :=
  ∀ x y, ∀ ε : ℝ, 0 < ε → ∃ (T : ℝ) (γ : ℝ → X), 0 ≤ T ∧
    T ≤ dist (a x) (a y) + ε ∧ Continuous γ ∧ LipschitzWith 1 (a ∘ γ) ∧
    γ 0 = x ∧ γ T = y

/-- Local bounds with one constant control the global distance by continuous
induction along short curves, even without a minimizing geodesic. -/
theorem HasShortCurves.dist_le_of_local (paths : HasShortCurves a)
    (hf : Continuous f) {K : ℝ} (hK : 0 ≤ K)
    (bounds : ∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, dist (f x) (f y) ≤ K * dist (a x) (a y))
    (x y : X) : dist (f x) (f y) ≤ K * dist (a x) (a y) := by
  have approx (ε : ℝ) (hε : 0 < ε) : dist (f x) (f y) ≤ K * (dist (a x) (a y) + ε) := by
    obtain ⟨T, γ, hT, hlen, hγ, lip, hx, hy⟩ := paths x y ε hε
    let S := {s : ℝ | dist (f x) (f (γ s)) ≤ K * s}
    have closed : IsClosed S :=
      isClosed_le (continuous_const.dist (hf.comp hγ)) (continuous_const.mul continuous_id')
    have h₀ : 0 ∈ S := by simp [S, hx]
    have claim : Icc 0 T ⊆ S := by
      apply (closed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h₀
      rintro s ⟨hs, _⟩
      obtain ⟨U, hU, h⟩ := bounds (γ s)
      have neigh : ∀ᶠ t in 𝓝[>] s, γ t ∈ U :=
        mem_nhdsWithin_of_mem_nhds (hγ.continuousAt hU)
      filter_upwards [neigh, self_mem_nhdsWithin] with t ht hst
      have l : dist (a (γ s)) (a (γ t)) ≤ t - s := by
        have d := lip.dist_le_mul s t
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_of_lt hst))] at d
        simpa [Function.comp_def] using d
      change dist (f x) (f (γ s)) ≤ K * s at hs
      change dist (f x) (f (γ t)) ≤ K * t
      linarith only [dist_triangle (f x) (f (γ s)) (f (γ t)), hs, h _ ht,
        mul_le_mul_of_nonneg_left l hK]
    have atEnd : dist (f x) (f (γ T)) ≤ K * T := claim ⟨hT, le_rfl⟩
    rw [hy] at atEnd
    exact atEnd.trans (mul_le_mul_of_nonneg_left hlen hK)
  have lim : Tendsto (fun ε : ℝ => K * (dist (a x) (a y) + ε)) (𝓝[>] 0)
      (𝓝 (K * dist (a x) (a y))) := by
    simpa using (((show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).const_add (dist (a x) (a y))).const_mul K)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact approx ε hε

omit [TopologicalSpace X] in
/-- Extend an estimate in the marked distance to the target, including when
the labels have a nontrivial fiber. For a dense marking the extension is unique. -/
theorem exists_lipschitz_factor {K : ℝ≥0}
    (bound : ∀ x y, dist (f x) (f y) ≤ K * dist (a x) (a y)) :
    ∃ F : Z → ℝ, LipschitzWith K F ∧ ∀ x, F (a x) = f x := by
  classical
  let v (z : Z) := if h : z ∈ range a then f h.choose else 0
  have eq (x : X) : v (a x) = f x := by
    have hx : a x ∈ range a := mem_range_self x
    rw [show v (a x) = _ from dite_eq_left hx]
    have le := bound hx.choose x
    rw [hx.choose_spec, dist_self, mul_zero] at le
    exact dist_le_zero.mp le
  have lip : LipschitzOnWith K v (range a) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [eq, eq]
    exact bound x y
  obtain ⟨F, hF, hv⟩ := lip.extend_real
  exact ⟨F, hF, fun x => (hv (mem_range_self x)).symm.trans (eq x)⟩

end Metric
