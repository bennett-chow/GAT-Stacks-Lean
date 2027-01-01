/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientBandSliceJets

/-! # Spatial jets on the original full chart at the prescribed slice -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Spatial jets in the open submanifold with domain the entire manifold
give the jets in the original chart, with no extension outside its target. -/
theorem closedLine_whole_chart_jets_of_top_open_chart
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] (f : ℕ → M → ℝ) (w : M → ℝ)
    (jets : ∀ p : (⊤ : Opens M),
      MapCInfConvergenceOnCompacts (extChartAt 𝓘(ℝ, E) p).target
        (fun i => scalarOnE (I := 𝓘(ℝ, E)) p (fun x => f i x.val))
        (scalarOnE (I := 𝓘(ℝ, E)) p (fun x => w x.val))) (x : M) :
    MapCInfConvergenceOnCompacts (extChartAt 𝓘(ℝ, E) x).target
      (fun i => scalarOnE (I := 𝓘(ℝ, E)) x (f i)) (scalarOnE (I := 𝓘(ℝ, E)) x w) := by
  let p : (⊤ : Opens M) := ⟨x,trivial⟩
  let : Nonempty (⊤ : Opens M) := ⟨p⟩
  let c := extChartAt 𝓘(ℝ, E) p
  let C := extChartAt 𝓘(ℝ, E) x
  have same (y : E) (hy : y ∈ C.target) :
      y ∈ c.target ∧ (c.symm y).val = C.symm y := by
    let q : (⊤ : Opens M) := ⟨C.symm y,trivial⟩
    have hq : q ∈ c.source := by
      rw [show c.source = (chartAt E p).source from extChartAt_source _ _,
        TopologicalSpace.Opens.chartAt_eq,OpenPartialHomeomorph.subtypeRestr_source]
      change C.symm y ∈ (chartAt E x).source
      rw [← extChartAt_source 𝓘(ℝ, E) x]
      exact C.map_target hy
    have hit : c q = y := C.right_inv hy
    refine ⟨hit ▸ c.map_source hq,?_⟩
    exact congrArg Subtype.val (hit ▸ c.left_inv hq)
  have cv : MapCInfConvergenceOnCompacts C.target
      (fun i => scalarOnE (I := 𝓘(ℝ, E)) p (fun z => f i z.val))
      (scalarOnE (I := 𝓘(ℝ, E)) p (fun z => w z.val)) :=
    fun L hL sub => jets p L hL (fun y hy => (same y (sub hy)).1)
  apply cv.congr (isOpen_extChartAt_target x)
  · intro i y hy
    exact congrArg (f i) (same y hy).2.symm
  · intro y hy
    exact congrArg w (same y hy).2.symm

end RicciFlow.VolumeDichotomy
