/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSameRowsAllPoles
import RicciFlow.VolumeDichotomy.ClosedTangentSelfsimilarComparison

/-! # Good-scale closed presentations of successive rescalings at a specified pole -/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)

/-- For any prescribed tolerances one obtains increasing dyadic rescalings
of the given pointed past. Each of these based metric-flow pairs has a
closed-source presentation with the same all-poles bound and whose late native
rows are unit-scale almost selfsimilar. The original entropy lower bound
supplies one L at every scale. -/
theorem exists_dyadic_selfsimilar_all_pole_presentations (hN : P.AllPoleNashLower L)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (b : Q.times) (z : Q.flow.Slice b) (hb : (b : ℝ) < h)
    (hmem : ∀ i, (b : ℝ) ∈ (closedPoleSlab (P.depth i) h hh).carrier)
    (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ ∀ k,
      ∃ S : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L
          (normalizedPastPair Q b z ((2 : ℝ≥0) ^ e k)),
        S.AllPoleNashLower L ∧
          ∀ᶠ i in atTop, S.rowAlmostSelfsimilar i 0 (S.pole i) (ε k) 1 := by
  obtain ⟨x, hx⟩ := P.exists_interior_selfsimilar_comparison_rows hN hH b z hb hmem
  obtain ⟨e, he, row, hrow, good, comp⟩ := hx (σ := 1/2) (by constructor <;> norm_num) ε hε
  refine ⟨e, he, ?_⟩
  intro k
  let r : ℝ := (1/2 : ℝ) ^ e k
  have hr : 0 < r := pow_pos (by norm_num) _
  let c : ℝ≥0 := ⟨r⁻¹, (inv_pos.mpr hr).le⟩
  let : NeZero c := ⟨fun h => (inv_pos.mpr hr).ne' (congrArg (fun q : ℝ≥0 => (q : ℝ)) h)⟩
  have hc : c = (2 : ℝ≥0) ^ e k := by
    ext
    change ((1/2 : ℝ) ^ e k)⁻¹ = (2 : ℝ) ^ e k
    rw [← inv_pow]
    norm_num
  let R := P.subsequence (row k) (hrow k).tendsto_atTop
  obtain ⟨C, hC⟩ := comp k c
  have hS := exists_selfsimilar_closed_presentation_with_all_poles_of_based_rows R
    ((hrow k).tendsto_atTop.eventually hN) hb (fun i => hmem (row k i)) (fun i => x (row k i))
    hr (Eventually.of_forall (good k)) (normalizedPastPair Q b z c) C hC
  have hpair {a d : ℝ≥0} [NeZero a] [NeZero d] (h : a = d) :
      normalizedPastPair Q b z a = normalizedPastPair Q b z d := by
    subst d
    rfl
  rw [← hpair hc]
  exact hS

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
