/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalUnscathedTubesAtPositiveRadius
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtension
import RicciFlow.Bamler.MetricFlow.ParabolicLimitSmoothSet

/-! # A true parabolic neighborhood on the selected strict-past limit -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

set_option maxHeartbeats 1600000 in
-- All comparison points, source radii and smooth-set witnesses refer to the same extraction.
/-- A positive original radius supplies a genuine two-sided regular limit neighborhood
for each sufficiently short forward horizon. If the neighborhood ends before that horizon,
its distinguished density vanishes uniformly on each transported smaller ball. -/
theorem strict_past_parabolic_neighborhood_at_positive_original_radius
    (full : Q.times = Iic h) (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (pole : Q.HasSingletonSlice h) (X : ∀ o, (P.originalOpenPairs o).flow.SpaceTime)
    (conv : P.originalOpenComparison.PointConvergesWithin (fun o => (X o).time)
      (fun o => (X o).point) ∅) {l : ℝ} (pos : 0 < l)
    (radius : ∀ᶠ i in atTop, ENNReal.ofReal l ≤ P.rowCurvatureRadius i
      (P.originalOpenPoint (some i) (X (some i)))) :
    let A := P.original_strict_past_setting full conc
    let I := A.ordConnected_times
    let N := P.originalOpenPairs_nontrivial full
    let C := A.regularPartsCompatible'
    let S := regularSpacetime I N C none
    let z := X none
    ∃ r : ℝ, 0 < r ∧ ∀ δ ∈ Ioc (0 : ℝ) (r ^ 2), (z.time : ℝ) + δ ≤ h →
      ∃ reg : z ∈ (P.originalOpenPairs none).flow.regularPart, ∃ T ∈ Ioc (0 : ℝ) δ,
        let p := (⟨z,reg⟩ : (P.originalOpenPairs none).flow.regularPart)
        Subtype.val '' S.openParabolicNbhd p r (r ^ 2) T ⊆
          smoothSet P.originalOpenComparison ∅ I N C ∧
        S.IsOpenUnscathed p r (r ^ 2) T ∧
        S.RmBoundedOn (S.openParabolicNbhd p r (r ^ 2) T) (r ^ 2)⁻¹ ∧
        (T < δ → ∀ d < r, S.SupTendstoZero (S.sliceBall p d) ((z.time : ℝ) + T)
          (fun w => nonterminalDensity (I none) (P.originalOpenPairs none).conjugate w.val)) := by
  intro A I N C S z
  obtain ⟨r,α,rp,ap,tubes⟩ := P.original_positive_radius_gives_open_unscathed_tubes full
    conc pole X conv pos radius
  refine ⟨r,rp,?_⟩
  intro δ dI cap
  let xs i := X (some i)
  have convergence := conv.congr_eventually (x := X) (y := extend z xs) rfl
    (.of_forall fun _ => rfl)
  have before : ((X none).time : ℝ) < h := (X none).time.2.1
  obtain ⟨u,zu,uh⟩ := exists_between before
  have top : ∃ v ∈ P.originalOpenTimes none, (z.time : ℝ) < v := ⟨u,uh,zu⟩
  obtain ⟨reg,_,hp,hle,bound,safe,curv,witness,disappears⟩ :=
    exists_unscathedTime A I N C z xs convergence top r (r ^ 2) δ (r ^ 2)⁻¹ α rp
      (sq_pos_of_pos rp) dI.1 ap (by
        filter_upwards [tubes] with i hi
        obtain ⟨hy,op,rm,vol⟩ := hi
        exact ⟨hy,op.mono_right dI.2,rm.mono
          ((regularSpacetime I N C (some i)).openParabolicNbhd_mono_right _ dI.2),vol⟩)
  let p := (⟨z,reg⟩ : (P.originalOpenPairs none).flow.regularPart)
  let T := S.unscathedTime p r (r ^ 2) δ
  refine ⟨reg,T,⟨hp,hle⟩,openParabolicNbhd_subset_smoothSet A I N C xs p bound witness,
    safe,curv,?_⟩
  intro short
  have neg : (z.time : ℝ) + T < h := (add_lt_add_right short _).trans_le cap
  obtain ⟨v,tv,vh⟩ := exists_between neg
  exact (disappears short ⟨v,vh,tv⟩).2

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
