/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.AmbientResolventCharts
import Mathlib.Topology.Compactness.LocallyCompact

/-! # Ambient manifold regularity of the actual causal correction -/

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

/-- The actual alternating causal correction is ambient Cq on the interior
of any larger compact endpoint carrier in the original coefficient domain.
In particular this gives ordinary derivatives at the original slab faces
whenever they lie strictly inside that carrier. -/
theorem ambient_causal_resolvent_contMDiffOn_carrier
    (μ : Measure M) [SFinite μ] (a b V : ℝ) (hV : 0 ≤ V)
    (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    {O : Set ℝ} (hO : IsOpen O) {R : (ℝ × M) → (ℝ × M) → ℝ} {m : ℕ}
    (hR : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    {A B : ℝ} (hAB : A ≤ B) (hJO : Icc A B ⊆ O) (hJ : Icc a b ⊆ Icc A B) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry (leftKernelResolvent (spacetimeMeasure μ a b ρ) R))
      ((Ioo A B ×ˢ univ) ×ˢ (Ioo A B ×ˢ univ)) := by
  intro w hw
  let c := w.1.2
  let d := w.2.2
  let u : ℝ × E := (w.1.1, extChartAt I c c)
  let v : ℝ × E := (w.2.1, extChartAt I d d)
  obtain ⟨K, hK, huK, hKU⟩ := exists_compact_subset
    (isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) c))
      (show u ∈ Ioo A B ×ˢ (extChartAt I c).target from
        ⟨hw.1.1, mem_extChartAt_target c⟩)
  obtain ⟨L, hL, hvL, hLU⟩ := exists_compact_subset
    (isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) d))
      (show v ∈ Ioo A B ×ˢ (extChartAt I d).target from
        ⟨hw.2.1, mem_extChartAt_target d⟩)
  have hh := (ambient_causal_resolvent_chart_limits μ a b V hV ρ hρ hmass hO hR hz
    hAB hJO hJ c d hK hL hKU hLU).1.contDiffAt
      ((isOpen_interior.prod isOpen_interior).mem_nhds
        (show (u, v) ∈ interior K ×ˢ interior L from ⟨huK, hvL⟩))
  let κ := extChartAt ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) w
  have hcoord : κ w = (u, v) := by
    dsimp only [κ]
    rw [extChartAt_prod, extChartAt_prod, extChartAt_prod]
    rfl
  have hinv (z : (ℝ × E) × (ℝ × E)) : κ.symm z =
      (spacetimeChartPoint (I := I) c z.1, spacetimeChartPoint (I := I) d z.2) := by
    dsimp only [κ]
    rw [extChartAt_prod, extChartAt_prod, extChartAt_prod]
    rfl
  have hh' : ContDiffAt ℝ m
      (fun z : (ℝ × E) × (ℝ × E) => leftKernelResolvent (spacetimeMeasure μ a b ρ) R
        (κ.symm z).1 (κ.symm z).2) (κ w) := by
    simpa only [hinv, hcoord] using hh
  have hc := hh'.contMDiffAt.comp w (contMDiffAt_extChartAt
    (I := (𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)))
  apply ContMDiffAt.contMDiffWithinAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds
    (I := (𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) w] with z hz
  simp only [Function.comp_def, κ, (extChartAt _ w).left_inv hz, Function.uncurry]

/-- Every actual finite iterate is ambient Cq on the interior of the
retained compact endpoint carrier, using the original integration slab. -/
theorem ambient_causal_iterates_contMDiffOn_carrier
    (μ : Measure M) [SFinite μ] (a b V : ℝ) (hV : 0 ≤ V)
    (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    {O : Set ℝ} (hO : IsOpen O) {R : (ℝ × M) → (ℝ × M) → ℝ} {m : ℕ}
    (hR : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    {A B : ℝ} (hAB : A ≤ B) (hJO : Icc A B ⊆ O) (hJ : Icc a b ⊆ Icc A B) :
    ∀ n, ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry (leftKernelIterate (spacetimeMeasure μ a b ρ) R n))
      ((Ioo A B ×ˢ univ) ×ˢ (Ioo A B ×ˢ univ)) := by
  intro n w hw
  let c := w.1.2
  let d := w.2.2
  let u : ℝ × E := (w.1.1, extChartAt I c c)
  let v : ℝ × E := (w.2.1, extChartAt I d d)
  obtain ⟨K, hK, huK, hKU⟩ := exists_compact_subset
    (isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) c))
      (show u ∈ Ioo A B ×ˢ (extChartAt I c).target from
        ⟨hw.1.1, mem_extChartAt_target c⟩)
  obtain ⟨L, hL, hvL, hLU⟩ := exists_compact_subset
    (isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) d))
      (show v ∈ Ioo A B ×ˢ (extChartAt I d).target from
        ⟨hw.2.1, mem_extChartAt_target d⟩)
  have hh := (ambient_causal_resolvent_chart_limits μ a b V hV ρ hρ hmass hO hR hz
    hAB hJO hJ c d hK hL hKU hLU).2.1 n |>.contDiffAt
      ((isOpen_interior.prod isOpen_interior).mem_nhds
        (show (u, v) ∈ interior K ×ˢ interior L from ⟨huK, hvL⟩))
  let κ := extChartAt ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) w
  have hcoord : κ w = (u, v) := by
    dsimp only [κ]
    rw [extChartAt_prod, extChartAt_prod, extChartAt_prod]
    rfl
  have hinv (z : (ℝ × E) × (ℝ × E)) : κ.symm z =
      (spacetimeChartPoint (I := I) c z.1, spacetimeChartPoint (I := I) d z.2) := by
    dsimp only [κ]
    rw [extChartAt_prod, extChartAt_prod, extChartAt_prod]
    rfl
  have hh' : ContDiffAt ℝ m
      (fun z : (ℝ × E) × (ℝ × E) => leftKernelIterate (spacetimeMeasure μ a b ρ) R n
        (κ.symm z).1 (κ.symm z).2) (κ w) := by
    simpa only [hinv, hcoord] using hh
  have hc := hh'.contMDiffAt.comp w (contMDiffAt_extChartAt
    (I := (𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)))
  apply ContMDiffAt.contMDiffWithinAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds
    (I := (𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) w] with z hz
  simp only [Function.comp_def, κ, (extChartAt _ w).left_inv hz, Function.uncurry]

end MeasureTheory
