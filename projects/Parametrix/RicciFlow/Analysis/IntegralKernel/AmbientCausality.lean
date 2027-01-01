/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.TimeSlabCarrier
import RicciFlow.Analysis.IntegralKernel.AmbientIntervalCarrier

/-! # Causality on the original open endpoint interval -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped NNReal
namespace MeasureTheory

/-- Local causality on the original open interval propagates to the actual
canonical resolvent. No behavior of the residual outside that interval is
assumed, and the original integration measure is retained. -/
theorem ambient_leftKernelResolvent_causal
    {M : Type*} [MeasurableSpace M] (μ : Measure M) [SFinite μ]
    (a b : ℝ) (hab : a ≤ b) (ρ : ℝ × M → ℝ≥0)
    {O : Set ℝ} (hO : IsOpen O) (hOI : OrdConnected O) (hJ : Icc a b ⊆ O)
    (R : (ℝ × M) → (ℝ × M) → ℝ)
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    (x y : ℝ × M) (hx : x.1 ∈ O) (hy : y.1 ∈ O) (hxy : x.1 ≤ y.1) :
    leftKernelResolvent (spacetimeMeasure μ a b ρ) R x y = 0 := by
  obtain ⟨A, B, _, hJO, hJAB, ht, hs⟩ :=
    exists_ambient_interval_carrier hO hOI hab hJ hx hy
  let p : Icc A B × M := (⟨x.1, ht.1.le, ht.2.le⟩, x.2)
  let q : Icc A B × M := (⟨y.1, hs.1.le, hs.2.le⟩, y.2)
  have hc := leftKernelResolvent_causal (timeSlabMeasure μ a b ρ A B)
    (fun z : Icc A B × M => z.1.val)
    (fun z w => R (timeSlabEmbedding A B z) (timeSlabEmbedding A B w))
    (fun z w hzw => hz _ ⟨hJO z.1.property, mem_univ _⟩
      _ ⟨hJO w.1.property, mem_univ _⟩ hzw) p q hxy
  rw [leftKernelResolvent_timeSlabMeasure μ a b ρ A B
    (hJAB.trans Ioo_subset_Icc_self)] at hc
  exact hc

/-- Local causality on the original open interval propagates to every actual
finite integral iterate. No behavior of the residual outside that interval is
assumed, and the original integration measure is retained. -/
theorem ambient_leftKernelIterate_causal
    {M : Type*} [MeasurableSpace M] (μ : Measure M) [SFinite μ]
    (a b : ℝ) (hab : a ≤ b) (ρ : ℝ × M → ℝ≥0)
    {O : Set ℝ} (hO : IsOpen O) (hOI : OrdConnected O) (hJ : Icc a b ⊆ O)
    (R : (ℝ × M) → (ℝ × M) → ℝ)
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    (n : ℕ) (x y : ℝ × M) (hx : x.1 ∈ O) (hy : y.1 ∈ O) (hxy : x.1 ≤ y.1) :
    leftKernelIterate (spacetimeMeasure μ a b ρ) R n x y = 0 := by
  obtain ⟨A, B, _, hJO, hJAB, ht, hs⟩ :=
    exists_ambient_interval_carrier hO hOI hab hJ hx hy
  let p : Icc A B × M := (⟨x.1, ht.1.le, ht.2.le⟩, x.2)
  let q : Icc A B × M := (⟨y.1, hs.1.le, hs.2.le⟩, y.2)
  have hc := leftKernelIterate_causal (timeSlabMeasure μ a b ρ A B)
    (fun z : Icc A B × M => z.1.val)
    (fun z w => R (timeSlabEmbedding A B z) (timeSlabEmbedding A B w))
    (fun z w hzw => hz _ ⟨hJO z.1.property, mem_univ _⟩
      _ ⟨hJO w.1.property, mem_univ _⟩ hzw) n p q hxy
  rw [leftKernelIterate_timeSlabMeasure μ a b ρ A B
    (hJAB.trans Ioo_subset_Icc_self)] at hc
  exact hc

end MeasureTheory
