/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRebasedNativeConvergence
import RicciFlow.VolumeDichotomy.ClosedPresentationPoleRows

/-! # Common original poles before choosing tangent scales

Retain the original geographic point convergence as well as convergence of
all fixed based rescalings. The poles are chosen once, before either the
length magnification or a later almost-selfsimilarity tolerance.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- The same original source poles converge in the supplied original
comparison and present every fixed normalization of the prescribed based past.
Each based comparison keeps its own complete and separable spaces. -/
theorem exists_rebasedClosed_poles_with_original_comparison
    {h L₀ : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (b : Q.times) (z : Q.flow.Slice b)
    (hmem : ∀ i, (b : ℝ) ∈ (closedPoleSlab (P.depth i) h hh).carrier) :
    let times : ∀ o, (b : ℝ) ∈ (P.poleRows o).times := fun o => match o with
      | none => b.property
      | some i => hmem i
    ∃ xs : ∀ o, (P.poleRows o).flow.Slice ⟨b, times o⟩, xs none = z ∧
      P.comparison.PointConvergesWithinIn (fun o => ⟨b, times o⟩) xs ∅ (Iic h ∩ Iio (b : ℝ)) ∧
      ∀ (c : ℝ≥0) [NeZero c],
        let X := fun i => (P.poleRows (some i)).flow.rescaledPointedPair
          ⟨b, hmem i⟩ (xs (some i)) c
        let T := normalizedPastPair Q b z c
        ∃ C : Correspondence.{u, u} (fun o => (varyingFamily X T o).flow) (Iic 0),
          (∀ s, CompleteSpace (C.Space s)) ∧ (∀ s, SeparableSpace (C.Space s)) ∧
          ConvergesWithinOnCompacts (varyingFamily X T) C ∅ := by
  intro times
  have hall (o : Option ℕ) : (P.poleRows o).flow.IsHConcentrated
      (bamlerHn (Module.finrank ℝ E)) := by
    cases o with
    | none => exact hH
    | some i => exact (P.row_concentrated_singleton i).1
  obtain ⟨xs, hxs, hpoint, D, _, _, _, hD⟩ := exists_fixedBasedPastFamily_convergence
    P.poleRows P.comparison P.converges rfl hall times z
  refine ⟨xs, hxs, hpoint, ?_⟩
  intro c hc X T
  let B := fixedBasedPastFamily P.poleRows times xs
  let sh := -((c : ℝ) ^ 2 * (b : ℝ))
  obtain ⟨C, _, _, _, hC⟩ := exists_fixed_parabolic_rescaled_convergence B D hD
    (ordConnected_Iic.inter ordConnected_Iic) c sh
  let U := fun o => (B o).parabolicRescale c sh
  have hi := normalizedPastDomain_subset Q b c
  obtain ⟨C', hcomplete, hseparable, _, hC'⟩ := exists_convergesWithinOnCompacts
    (varyingFamily X T) ordConnected_Iic ∅ (by
      intro a d had ε hε
      have H := hC a d (had.trans hi)
      filter_upwards [H.2.1, H.2.2.eventually_lt_const hε] with i hdom hd
      have hsmall := (fDistance_restrict_le_fDistanceWithin (J := ∅) U C i hdom.1
        (had.trans hi) H.1).trans_lt hd
      refine ⟨hdom.1, ?_⟩
      simp only [empty_inter] at hsmall ⊢
      let P₀ := (Q.pointedPast b z).shiftRescale b c
      let iso := restrictRestrictIsometry P₀ hi had
      have he : (T.restrict had).IsAEIsometricOn (P₀.restrict (had.trans hi)) ∅ :=
        ⟨iso, empty_subset _⟩
      change ((X i).restrict hdom.1).fDistance (T.restrict had) ∅ < ε
      rw [he.fDistance_eq_right]
      simpa only [U, B, fixedBasedPastFamily, hxs] using! hsmall)
  exact ⟨C', hcomplete, hseparable, hC'⟩

end RicciFlow.VolumeDichotomy
