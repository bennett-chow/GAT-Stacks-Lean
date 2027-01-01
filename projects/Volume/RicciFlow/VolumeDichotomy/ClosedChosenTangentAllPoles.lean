/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPresentationDiagonal
import RicciFlow.VolumeDichotomy.ClosedInteriorAllPoleRescalings

/-! # The same all-poles entropy floor on a presentation of the prescribed tangent -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Any actual compact-window convergence of the original standard tangent
family gives a genuine closed presentation of its exact target, with the
same source-derived all-poles entropy floor L. This directly supplies the
previous target-presentation premise at the original CMZ consumer. -/
theorem ClosedNoncollapsedLimitPresentation.interiorTangentSource_target_all_poles_presentation
    {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
    (hNash : P.AllPoleNashLower L)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (full : Q.times = Iic h) {b : ℝ} (hb : b < h)
    (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)]
    (κ : ℕ → ℕ) {A J : Set ℝ}
    (C : Correspondence.{u, v}
      (fun o => (interiorTangentSourceFamily Q full hb z T scale κ o).flow) A)
    (hconv : ConvergesWithinOnCompacts
      (interiorTangentSourceFamily Q full hb z T scale κ) C J) :
    ∃ S : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L T,
      S.AllPoleNashLower L := by
  classical
  let F := interiorTangentSourceFamily Q full hb z T scale κ
  choose B hB using fun n => P.interiorTangentSource_all_poles_presentation hNash hH full hb z
    T scale κ n
  choose j hj using fun n => eventually_atTop.mp (hB n)
  let B' (n : ℕ) := (B n).subsequence (fun i : ℕ => i + j n)
    (show StrictMono (fun i : ℕ => i + j n) from
      fun _ _ hi => Nat.add_lt_add_right hi _).tendsto_atTop
  obtain ⟨D⟩ := exists_closedPresentationDiagonalData F C (hconv.mono (empty_subset J)) B'
  refine ⟨D.presentation, Eventually.of_forall fun i => ?_⟩
  exact hj (D.outer i) (D.inner i + j (D.outer i)) (Nat.le_add_left _ _)

/-- A bona fide tangent supplies its actual standard outer convergence by
native tangent theory. The same chosen tangent T and scale are kept; the
conclusion is a source-derived normal form, not a geometric tangent theorem. -/
theorem ClosedNoncollapsedLimitPresentation.chosen_tangent_all_poles_presentation
    {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
    (hNash : P.AllPoleNashLower L)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (full : Q.times = Iic h) {b : ℝ} (hb : b < h)
    (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)]
    (htangent : (closedLimitInteriorPast Q full hb).IsTangentFlowAlong
      ⟨0, by simp⟩ z T scale) :
    ∃ S : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L T,
      S.AllPoleNashLower L := by
  obtain ⟨C,_,_,_,hC⟩ := exists_standardTangentFamily_convergence
    (closedLimitInteriorPast Q full hb) z T scale htangent
  have he : interiorTangentSourceFamily Q full hb z T scale id =
      standardTangentFamily (closedLimitInteriorPast Q full hb) z T scale := by
    funext o
    cases o <;> rfl
  obtain ⟨C',hC'⟩ : ∃ C' : Correspondence.{u,u}
      (fun o => (interiorTangentSourceFamily Q full hb z T scale id o).flow) (Iic 0),
      ConvergesWithinOnCompacts (interiorTangentSourceFamily Q full hb z T scale id) C' ∅ := by
    rw [he]
    exact ⟨C,hC⟩
  exact P.interiorTangentSource_target_all_poles_presentation hNash hH full hb z T scale id C' hC'

end RicciFlow.VolumeDichotomy
