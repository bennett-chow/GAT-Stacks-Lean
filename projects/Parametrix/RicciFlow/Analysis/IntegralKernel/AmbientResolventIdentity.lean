/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.AmbientCausality
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # The genuine resolvent identity on the original ambient interval -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped NNReal ENNReal Topology
namespace MeasureTheory
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [CompactSpace M]

/-- A continuous causal kernel on a compact time carrier has a bounded
measurable causal extension agreeing there. The extension is used only for
estimates and is never differentiated. -/
theorem exists_bounded_causal_carrier_extension
    (A B : ℝ) (R : (ℝ × M) → (ℝ × M) → ℝ)
    (hc : ContinuousOn (Function.uncurry R)
      ((Icc A B ×ˢ univ) ×ˢ (Icc A B ×ˢ univ)))
    (hz : ∀ x ∈ Icc A B ×ˢ (univ : Set M), ∀ y ∈ Icc A B ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0) :
    ∃ F : (ℝ × M) → (ℝ × M) → ℝ,
      Measurable (Function.uncurry F) ∧
      (∃ C ≥ 0, ∀ x y, ‖F x y‖ ≤ C) ∧
      (∀ x y, x.1 ≤ y.1 → F x y = 0) ∧
      EqOn (Function.uncurry F) (Function.uncurry R)
        ((Icc A B ×ˢ univ) ×ˢ (Icc A B ×ˢ univ)) := by
  classical
  let S : Set (ℝ × M) := Icc A B ×ˢ univ
  let F (x y : ℝ × M) := (S ×ˢ S).piecewise (Function.uncurry R) (fun _ => 0) (x, y)
  have hm : MeasurableSet (S ×ˢ S) :=
    (measurableSet_Icc.prod MeasurableSet.univ).prod
      (measurableSet_Icc.prod MeasurableSet.univ)
  refine ⟨F, hc.measurable_piecewise continuousOn_const hm, ?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := ((isCompact_Icc.prod isCompact_univ).prod
      (isCompact_Icc.prod isCompact_univ)).exists_bound_of_continuousOn hc
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro x y
    by_cases h : (x, y) ∈ S ×ˢ S
    · simpa only [F, piecewise_eq_of_mem _ _ _ h] using
        (hC (x, y) h).trans (le_max_left C 0)
    · simp only [F, piecewise_eq_of_notMem _ _ _ h, norm_zero]
      exact le_max_right _ _
  · intro x y hxy
    by_cases h : (x, y) ∈ S ×ˢ S
    · simpa only [F, piecewise_eq_of_mem _ _ _ h, Function.uncurry] using hz x h.1 y h.2 hxy
    · exact piecewise_eq_of_notMem _ _ _ h
  · intro w hw
    change (S ×ˢ S).piecewise (Function.uncurry R) (fun _ => 0) w = R w.1 w.2
    exact piecewise_eq_of_mem _ _ _ hw

/-- The original correction satisfies its actual integral equation at every
pair of endpoint times in the open interval. The convolution is genuinely
integrable, despite the residual being arbitrary outside that interval. -/
theorem ambient_leftKernelResolvent_identity
    (μ : Measure M) [SFinite μ] (a b V : ℝ) (hab : a ≤ b) (hV : 0 ≤ V)
    (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    {O : Set ℝ} (hO : IsOpen O) (hOI : OrdConnected O) (hJ : Icc a b ⊆ O)
    (R : (ℝ × M) → (ℝ × M) → ℝ)
    (hc : ContinuousOn (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    (x y : ℝ × M) (hx : x.1 ∈ O) (hy : y.1 ∈ O) :
    Integrable (fun z => R x z * leftKernelResolvent (spacetimeMeasure μ a b ρ) R z y)
      (spacetimeMeasure μ a b ρ) ∧
    R x y + leftKernelResolvent (spacetimeMeasure μ a b ρ) R x y +
      (∫ z, R x z * leftKernelResolvent (spacetimeMeasure μ a b ρ) R z y
        ∂spacetimeMeasure μ a b ρ) = 0 := by
  obtain ⟨A, B, _, hJO, hJAB, ht, hs⟩ :=
    exists_ambient_interval_carrier hO hOI hab hJ hx hy
  let S : Set (ℝ × M) := Icc A B ×ˢ univ
  have hSO : S ⊆ O ×ˢ univ := prod_mono hJO Subset.rfl
  obtain ⟨F, hFm, ⟨C, hC, hFb⟩, hFc, hFR⟩ := exists_bounded_causal_carrier_extension A B R
    (hc.mono (prod_mono hSO hSO)) (fun p hp q hq => hz p (hSO hp) q (hSO hq))
  have hxS : x ∈ S := ⟨⟨ht.1.le, ht.2.le⟩, mem_univ _⟩
  have hyS : y ∈ S := ⟨⟨hs.1.le, hs.2.le⟩, mem_univ _⟩
  have hS : ∀ᵐ z ∂spacetimeMeasure μ a b ρ, z ∈ S := by
    filter_upwards [spacetimeMeasure_ae_time_mem μ a b ρ] with z hz
    exact ⟨Ioo_subset_Icc_self (hJAB hz), mem_univ _⟩
  have he (p q : ℝ × M) (hp : p ∈ S) (hq : q ∈ S) :=
    leftKernelResolvent_congr_on (spacetimeMeasure μ a b ρ) S hS F R hFR p q hp hq
  have hae : (fun z => F x z * leftKernelResolvent (spacetimeMeasure μ a b ρ) F z y) =ᵐ[
      spacetimeMeasure μ a b ρ]
      (fun z => R x z * leftKernelResolvent (spacetimeMeasure μ a b ρ) R z y) := by
    filter_upwards [hS] with z hzS
    rw [show F x z = R x z from @hFR (x, z) ⟨hxS, hzS⟩, he z y hzS hyS]
  refine ⟨(integrable_mul_leftKernelResolvent μ a b V hV ρ hρ hmass F hFm C hC hFb hFc x y).congr
    hae, ?_⟩
  have h := leftKernelResolvent_identity μ a b V hV ρ hρ hmass F hFm C hC hFb hFc x y
  rwa [show F x y = R x y from @hFR (x, y) ⟨hxS, hyS⟩,
    he x y hxS hyS, integral_congr_ae hae] at h

/-- Every finite recursion is a genuine integrable convolution on the
original fixed measure, for arbitrary admissible ambient endpoints. -/
theorem ambient_leftKernelIterate_integrable_product
    (μ : Measure M) [SFinite μ] (a b V : ℝ) (hab : a ≤ b)
    (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    {O : Set ℝ} (hO : IsOpen O) (hOI : OrdConnected O) (hJ : Icc a b ⊆ O)
    (R : (ℝ × M) → (ℝ × M) → ℝ)
    (hc : ContinuousOn (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    (n : ℕ) (x y : ℝ × M) (hx : x.1 ∈ O) (hy : y.1 ∈ O) :
    Integrable (fun z => R x z * leftKernelIterate (spacetimeMeasure μ a b ρ) R n z y)
      (spacetimeMeasure μ a b ρ) := by
  obtain ⟨A, B, _, hJO, hJAB, ht, hs⟩ :=
    exists_ambient_interval_carrier hO hOI hab hJ hx hy
  let S : Set (ℝ × M) := Icc A B ×ˢ univ
  have hSO : S ⊆ O ×ˢ univ := prod_mono hJO Subset.rfl
  obtain ⟨F, hFm, ⟨C, hC, hFb⟩, _, hFR⟩ := exists_bounded_causal_carrier_extension A B R
    (hc.mono (prod_mono hSO hSO)) (fun p hp q hq => hz p (hSO hp) q (hSO hq))
  have hxS : x ∈ S := ⟨⟨ht.1.le, ht.2.le⟩, mem_univ _⟩
  have hyS : y ∈ S := ⟨⟨hs.1.le, hs.2.le⟩, mem_univ _⟩
  have hS : ∀ᵐ z ∂spacetimeMeasure μ a b ρ, z ∈ S := by
    filter_upwards [spacetimeMeasure_ae_time_mem μ a b ρ] with z hz
    exact ⟨Ioo_subset_Icc_self (hJAB hz), mem_univ _⟩
  have he (p q : ℝ × M) (hp : p ∈ S) (hq : q ∈ S) :=
    leftKernelIterate_congr_on (spacetimeMeasure μ a b ρ) S hS F R hFR n p q hp hq
  have hae : (fun z => F x z * leftKernelIterate (spacetimeMeasure μ a b ρ) F n z y) =ᵐ[
      spacetimeMeasure μ a b ρ]
      (fun z => R x z * leftKernelIterate (spacetimeMeasure μ a b ρ) R n z y) := by
    filter_upwards [hS] with z hzS
    rw [show F x z = R x z from @hFR (x, z) ⟨hxS, hzS⟩, he z y hzS hyS]
  let ν := spacetimeMeasure μ a b ρ
  let : IsFiniteMeasure ν := spacetimeMeasure_isFiniteMeasure μ a b V ρ hρ hmass
  obtain ⟨hFn, hFnb⟩ := leftKernelIterate_measurable_norm_le ν F hFm C hC hFb n
  have hi : Integrable (fun z => F x z * leftKernelIterate ν F n z y) ν := by
    apply (integrable_const (C * (C * (C * ν.real univ) ^ n))).mono'
      ((hFm.comp (measurable_const.prodMk measurable_id)).mul
        (hFn.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    change ‖F x z * leftKernelIterate ν F n z y‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hFb x z) (hFnb z y) (norm_nonneg _) hC
  exact hi.congr hae

end MeasureTheory
