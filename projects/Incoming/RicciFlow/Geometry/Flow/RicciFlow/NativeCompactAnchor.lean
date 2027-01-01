/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeBallExponential

/-! # Propagation of bounds from a single anchor -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A local integral bound may be an arbitrary function of the
anchor height. No fixed extremizing point or graph is supplied. -/
def nativeCompactAnchorContract : Prop :=
  ∀ {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (P : (M → ℝ) → Prop),
    (∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ,
      ∀ f : M → ℝ, P f → Continuous f → (∀ z, 0 ≤ f z) →
      (∃ z ∈ U, f z ≤ B) → (∫ z in U, f z ∂μ) ≤ C) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℝ, P f → Continuous f → (∀ z, 0 ≤ f z) →
      (∃ y, f y = 0) → (∫ z, f z ∂μ) ≤ C

/-- First fix the patch with the zero and use connectedness.
Only then take a finite cover over both the starting patch and
the integration patch. -/
theorem native_compact_anchor : nativeCompactAnchorContract := by
  classical
  intro M _ _ _ _ _ μ _ _ P hall
  choose U hu hx h using hall
  have hi (f : M → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let T (i j : M) (C : ℝ) := ∀ f : M → ℝ, P f → Continuous f → (∀ z, 0 ≤ f z) →
    (∃ z ∈ U i, f z = 0) → (∫ z in U j, f z ∂μ) ≤ C
  have he (i j : M) : ∀ᶠ C in atTop, T i j C := by
    let R (x : M) := ∃ C : ℝ, T i x C
    have hr : R i := by
      obtain ⟨C, hC⟩ := h i 0 le_rfl
      refine ⟨C, ?_⟩
      rintro f hp hf hn ⟨z, hz, he⟩
      exact hC f hp hf hn ⟨z, hz, he.le⟩
    have step (p q : M) (hp : R p) (hpq : (U p ∩ U q).Nonempty) : R q := by
      obtain ⟨C, hC⟩ := hp
      let V := U p ∩ U q
      have hv := (hu p).inter (hu q)
      have hm : 0 < μ.real V :=
        ENNReal.toReal_pos (hv.measure_pos μ hpq).ne' (measure_ne_top _ _)
      let B := (|C| + 1) / μ.real V
      obtain ⟨D, hD⟩ := h q B (by unfold B; positivity)
      refine ⟨D, ?_⟩
      intro f hf hc hn hz
      apply hD f hf hc hn
      by_contra! ha
      have hle : μ.real V * B ≤ C := calc
        _ = ∫ _ in V, B ∂μ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ z in V, f z ∂μ := setIntegral_mono_on (integrable_const _)
          (hi f hc).integrableOn hv.measurableSet (fun z h => (ha z h.2).le)
        _ ≤ ∫ z in U p, f z ∂μ := setIntegral_mono_set (hi f hc).integrableOn
          (ae_of_all _ hn) (ae_of_all _ fun _ hv => hv.1)
        _ ≤ C := hC f hf hc hn hz
      unfold B at hle
      rw [mul_div_cancel₀ _ hm.ne'] at hle
      linarith only [hle, le_abs_self C]
    have hj : R j := by
      by_contra hj
      let V := ⋃ k, ⋃ (_ : R k), U k
      let W := ⋃ k, ⋃ (_ : ¬ R k), U k
      have hv : IsOpen V := isOpen_iUnion fun k => isOpen_iUnion fun _ => hu k
      have hw : IsOpen W := isOpen_iUnion fun k => isOpen_iUnion fun _ => hu k
      have hcover : univ ⊆ V ∪ W := by
        intro y _
        by_cases hy : R y
        · exact Or.inl (mem_iUnion₂.mpr ⟨y, hy, hx y⟩)
        · exact Or.inr (mem_iUnion₂.mpr ⟨y, hy, hx y⟩)
      obtain ⟨z, _, hz, hz'⟩ := isPreconnected_univ V W hv hw hcover
        ⟨i, mem_univ _, mem_iUnion₂.mpr ⟨i, hr, hx i⟩⟩
        ⟨j, mem_univ _, mem_iUnion₂.mpr ⟨j, hj, hx j⟩⟩
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.mp hz
      obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.mp hz'
      exact hl (step k l hk ⟨z, hzk, hzl⟩)
    obtain ⟨C, hC⟩ := hj
    filter_upwards [eventually_ge_atTop C] with D hd f hp hf hn hz
    exact (hC f hp hf hn hz).trans hd
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hu
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  obtain ⟨C, hC, ht⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_all_finset s).mpr fun i _ =>
      (eventually_all_finset s).mpr fun j _ => he i j)).exists
  refine ⟨∑ _ ∈ s, C, Finset.sum_nonneg fun _ _ => hC, ?_⟩
  rintro f hp hf hn ⟨z, hz⟩
  obtain ⟨i, his, hiz⟩ := mem_iUnion₂.mp (hs (mem_univ z))
  let F := fun j => (U j).indicator f
  have hF (j) (_ : j ∈ s) : Integrable (F j) μ :=
    (hi f hf).indicator (hu j).measurableSet
  have hl (y) : f y ≤ ∑ j ∈ s, F j y := by
    obtain ⟨k, hk, hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    exact (indicator_of_mem hy f).symm.le.trans (Finset.single_le_sum (f := fun j => F j y)
      (fun _ _ => indicator_nonneg (fun w _ => hn w) _) hk)
  refine (integral_mono (hi f hf) (integrable_finsetSum s hF) hl).trans ?_
  rw [integral_finsetSum _ hF]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [show F j = (U j).indicator f from rfl, integral_indicator (hu j).measurableSet]
  exact ht i his j hj f hp hf hn ⟨z, hiz, hz⟩

end DifferentialGeometry.PDE.RicciFlow
end
