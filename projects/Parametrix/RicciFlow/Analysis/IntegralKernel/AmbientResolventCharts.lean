/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.CompactAmbientResolvent

/-! # Ambient correction chart limits for the original weighted measure -/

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

/-- The compact-carrier proof transfers back to the original actual weighted
spacetime measure. Every signed finite iterate, its ordinary coordinate
jets, and the canonical resolvent are the original ones. -/
theorem ambient_causal_resolvent_chart_limits
    (μ : Measure M) [SFinite μ] (a b V : ℝ) (hV : 0 ≤ V)
    (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    {O : Set ℝ} (hO : IsOpen O) {R : (ℝ × M) → (ℝ × M) → ℝ} {m : ℕ}
    (hR : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    {A B : ℝ} (hAB : A ≤ B) (hJO : Icc A B ⊆ O) (hJ : Icc a b ⊆ Icc A B)
    (c d : M) {K L : Set (ℝ × E)} (hK : IsCompact K) (hL : IsCompact L)
    (hKU : K ⊆ Ioo A B ×ˢ (extChartAt I c).target)
    (hLU : L ⊆ Ioo A B ×ˢ (extChartAt I d).target) :
    ContDiffOn ℝ m (fun w : (ℝ × E) × (ℝ × E) =>
      leftKernelResolvent (spacetimeMeasure μ a b ρ) R
        (spacetimeChartPoint (I := I) c w.1) (spacetimeChartPoint (I := I) d w.2))
      (interior K ×ˢ interior L) ∧
      (∀ n, ContDiffOn ℝ m
        (fun w : (ℝ × E) × (ℝ × E) => leftKernelIterate (spacetimeMeasure μ a b ρ) R n
          (spacetimeChartPoint (I := I) c w.1) (spacetimeChartPoint (I := I) d w.2))
        (interior K ×ˢ interior L)) ∧
      ∀ k ≤ m, TendstoUniformlyOn
        (fun N w => ∑ n ∈ Finset.range N, iteratedFDeriv ℝ k
          (fun z : (ℝ × E) × (ℝ × E) => (-1 : ℝ) ^ (n + 1) *
            leftKernelIterate (spacetimeMeasure μ a b ρ) R n
              (spacetimeChartPoint (I := I) c z.1) (spacetimeChartPoint (I := I) d z.2)) w)
        (fun w => iteratedFDeriv ℝ k
          (fun z : (ℝ × E) × (ℝ × E) => leftKernelResolvent (spacetimeMeasure μ a b ρ) R
            (spacetimeChartPoint (I := I) c z.1) (spacetimeChartPoint (I := I) d z.2)) w)
        atTop (interior K ×ˢ interior L) ∧
        ∀ w ∈ interior K ×ˢ interior L,
          HasSum (fun n => iteratedFDeriv ℝ k
            (fun z : (ℝ × E) × (ℝ × E) => (-1 : ℝ) ^ (n + 1) *
              leftKernelIterate (spacetimeMeasure μ a b ρ) R n
                (spacetimeChartPoint (I := I) c z.1) (spacetimeChartPoint (I := I) d z.2)) w)
            (iteratedFDeriv ℝ k
              (fun z : (ℝ × E) × (ℝ × E) => leftKernelResolvent (spacetimeMeasure μ a b ρ) R
                (spacetimeChartPoint (I := I) c z.1)
                (spacetimeChartPoint (I := I) d z.2)) w) := by
  let ν := timeSlabMeasure μ a b ρ A B
  let F := fun x y => R (timeSlabEmbedding A B x) (timeSlabEmbedding A B y)
  let p := timeSlabChart (I := I) A B hAB c
  let q := timeSlabChart (I := I) A B hAB d
  let U := interior K ×ˢ interior L
  have hU : IsOpen U := isOpen_interior.prod isOpen_interior
  have hp (u : ℝ × E) (hu : u ∈ interior K) :
      timeSlabEmbedding A B (p u) = spacetimeChartPoint (I := I) c u :=
    timeSlabEmbedding_timeSlabChart_eq A B hAB c
      ⟨(hKU (interior_subset hu)).1.1.le, (hKU (interior_subset hu)).1.2.le⟩
  have hq (u : ℝ × E) (hu : u ∈ interior L) :
      timeSlabEmbedding A B (q u) = spacetimeChartPoint (I := I) d u :=
    timeSlabEmbedding_timeSlabChart_eq A B hAB d
      ⟨(hLU (interior_subset hu)).1.1.le, (hLU (interior_subset hu)).1.2.le⟩
  have he : EqOn (fun w : (ℝ × E) × (ℝ × E) => leftKernelResolvent ν F (p w.1) (q w.2))
      (fun w => leftKernelResolvent (spacetimeMeasure μ a b ρ) R
        (spacetimeChartPoint (I := I) c w.1) (spacetimeChartPoint (I := I) d w.2)) U := by
    intro w hw
    have h := leftKernelResolvent_timeSlabMeasure μ a b ρ A B hJ R (p w.1) (q w.2)
    simpa only [hp w.1 hw.1, hq w.2 hw.2] using h
  have hen0 (n : ℕ) : EqOn
      (fun w : (ℝ × E) × (ℝ × E) => leftKernelIterate ν F n (p w.1) (q w.2))
      (fun w => leftKernelIterate (spacetimeMeasure μ a b ρ) R n
        (spacetimeChartPoint (I := I) c w.1) (spacetimeChartPoint (I := I) d w.2)) U := by
    intro w hw
    have h := leftKernelIterate_timeSlabMeasure μ a b ρ A B hJ R n (p w.1) (q w.2)
    simpa only [hp w.1 hw.1, hq w.2 hw.2] using h
  have hen (n : ℕ) : EqOn
      (fun w : (ℝ × E) × (ℝ × E) => (-1 : ℝ) ^ (n + 1) *
        leftKernelIterate ν F n (p w.1) (q w.2))
      (fun w => (-1 : ℝ) ^ (n + 1) * leftKernelIterate (spacetimeMeasure μ a b ρ) R n
        (spacetimeChartPoint (I := I) c w.1) (spacetimeChartPoint (I := I) d w.2)) U := by
    intro w hw
    have h := leftKernelIterate_timeSlabMeasure μ a b ρ A B hJ R n (p w.1) (q w.2)
    simpa only [hp w.1 hw.1, hq w.2 hw.2] using
      congrArg (fun x : ℝ => (-1 : ℝ) ^ (n + 1) * x) h
  have h := compact_ambient_causal_resolvent μ a b V hV ρ hρ hmass hO hR hz
    hAB hJO hJ c d hK hL hKU hLU
  refine ⟨h.1.congr (fun _ hw => (he hw).symm),
    (fun n => (h.2.1 n).congr (fun _ hw => (hen0 n hw).symm)), ?_⟩
  intro k hk
  have hder (w : (ℝ × E) × (ℝ × E)) (hw : w ∈ U) :=
    ((he.eventuallyEq_of_mem (hU.mem_nhds hw)).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds
  have hdern (n : ℕ) (w : (ℝ × E) × (ℝ × E)) (hw : w ∈ U) :=
    (((hen n).eventuallyEq_of_mem (hU.mem_nhds hw)).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds
  refine ⟨?_, ?_⟩
  · apply ((h.2.2 k hk).1.congr_right (fun w hw => hder w hw)).congr
    filter_upwards [] with N w hw
    exact Finset.sum_congr rfl (fun n _ => hdern n w hw)
  · intro w hw
    rw [← hder w hw]
    apply ((h.2.2 k hk).2 w hw).congr
    intro s
    exact Finset.sum_congr rfl (fun n _ => hdern n w hw)

end MeasureTheory
