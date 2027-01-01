/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.AmbientCausalResolvent
import RicciFlow.Analysis.IntegralKernel.AmbientCausality

/-! # Actual derivative sums and diagonal jets of the ambient correction -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace MeasureTheory
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every actual mixed coordinate derivative is the actual unordered sum
of the corresponding derivatives of the signed integral iterates. -/
theorem ambient_causal_resolvent_hasSum_derivatives
    (μ : Measure M) [SFinite μ] (a b V : ℝ) (hab : a ≤ b) (hV : 0 ≤ V)
    (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    {O : Set ℝ} (hO : IsOpen O) (hOI : OrdConnected O) (hJ : Icc a b ⊆ O)
    {R : (ℝ × M) → (ℝ × M) → ℝ} {m : ℕ}
    (hR : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    (c d : M) (k : ℕ) (hk : k ≤ m) (w : (ℝ × E) × (ℝ × E))
    (hw : w ∈ (O ×ˢ (extChartAt I c).target) ×ˢ (O ×ˢ (extChartAt I d).target)) :
    HasSum (fun n => iteratedFDeriv ℝ k
      (fun z : (ℝ × E) × (ℝ × E) => (-1 : ℝ) ^ (n + 1) *
        leftKernelIterate (spacetimeMeasure μ a b ρ) R n
          (spacetimeChartPoint (I := I) c z.1) (spacetimeChartPoint (I := I) d z.2)) w)
      (iteratedFDeriv ℝ k
        (fun z : (ℝ × E) × (ℝ × E) => leftKernelResolvent (spacetimeMeasure μ a b ρ) R
          (spacetimeChartPoint (I := I) c z.1) (spacetimeChartPoint (I := I) d z.2)) w) := by
  obtain ⟨A, B, hAB, hJO, hJAB, ht, hs⟩ :=
    exists_ambient_interval_carrier hO hOI hab hJ hw.1.1 hw.2.1
  obtain ⟨K, hK, hwK, hKU⟩ := exists_compact_subset
    (isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) c))
    (show w.1 ∈ Ioo A B ×ˢ (extChartAt I c).target from ⟨ht, hw.1.2⟩)
  obtain ⟨L, hL, hwL, hLU⟩ := exists_compact_subset
    (isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) d))
    (show w.2 ∈ Ioo A B ×ˢ (extChartAt I d).target from ⟨hs, hw.2.2⟩)
  have h := ambient_causal_resolvent_chart_limits μ a b V hV ρ hρ hmass hO hR hz
    hAB.le hJO (hJAB.trans Ioo_subset_Icc_self) c d hK hL hKU hLU
  exact (h.2.2 k hk).2 w ⟨hwK, hwL⟩

/-- All actual mixed endpoint jets vanish on the closed causal half-space,
including the equal-time face, at exactly the original finite order. -/
theorem ambient_causal_resolvent_joint_jets_zero
    (μ : Measure M) [SFinite μ] (a b V : ℝ) (hab : a ≤ b) (hV : 0 ≤ V)
    (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    {O : Set ℝ} (hO : IsOpen O) (hOI : OrdConnected O) (hJ : Icc a b ⊆ O)
    {R : (ℝ × M) → (ℝ × M) → ℝ} {m : ℕ}
    (hR : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    (c d : M) (k : ℕ) (hk : k ≤ m) (w : (ℝ × E) × (ℝ × E))
    (hw : w ∈ (O ×ˢ (extChartAt I c).target) ×ˢ (O ×ˢ (extChartAt I d).target))
    (hws : w.1.1 ≤ w.2.1) :
    iteratedFDeriv ℝ k
      (fun z : (ℝ × E) × (ℝ × E) => leftKernelResolvent (spacetimeMeasure μ a b ρ) R
        (spacetimeChartPoint (I := I) c z.1) (spacetimeChartPoint (I := I) d z.2)) w = 0 := by
  obtain ⟨A, B, hAB, hJO, hJAB, ht, hs⟩ :=
    exists_ambient_interval_carrier hO hOI hab hJ hw.1.1 hw.2.1
  obtain ⟨K, hK, hwK, hKU⟩ := exists_compact_subset
    (isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) c))
    (show w.1 ∈ Ioo A B ×ˢ (extChartAt I c).target from ⟨ht, hw.1.2⟩)
  obtain ⟨L, hL, hwL, hLU⟩ := exists_compact_subset
    (isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) d))
    (show w.2 ∈ Ioo A B ×ˢ (extChartAt I d).target from ⟨hs, hw.2.2⟩)
  have h := ambient_causal_resolvent_chart_limits μ a b V hV ρ hρ hmass hO hR hz
    hAB.le hJO (hJAB.trans Ioo_subset_Icc_self) c d hK hL hKU hLU
  apply iteratedFDeriv_eq_zero_of_later_le_earlier
    (isOpen_interior.prod isOpen_interior) h.1 _ ⟨hwK, hwL⟩ hws hk
  intro v hv hvtime
  exact ambient_leftKernelResolvent_causal μ a b hab ρ hO hOI hJ R hz _ _
    (hJO (Ioo_subset_Icc_self (hKU (interior_subset hv.1)).1))
    (hJO (Ioo_subset_Icc_self (hLU (interior_subset hv.2)).1)) hvtime

end MeasureTheory
