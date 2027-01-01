/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedWindowConvergence
import RicciFlow.VolumeDichotomy.ClosedNoncollapsedPresentation

/-! # Keeping the original closed rows when the limit is identified isometrically -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- A prescribed isometry of the actual limit pairs yields a presentation
of the identified pair by the very same closed rows, metrics, poles, and
Nash bound. There is no assumption about retaining exceptional times
in the original convergence. -/
def ClosedNoncollapsedLimitPresentation.of_pair_isometry
    {h L : ℝ} {hh : 0 ≤ h} {Q T : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (e : AEIsometry Q T) :
    ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L T := by
  classical
  let A := fun i => closedPoleHeatPair hh (P.depth i) (P.metric i) (P.ricciFlow i) (P.pole i)
  have HC : ∃ D : Correspondence.{u, u} (fun o => (varyingFamily A T o).flow) (Iic h),
      ConvergesWithinOnCompacts (varyingFamily A T) D ∅ := by
    obtain ⟨D,_,_,_,hD⟩ := exists_convergesWithinOnCompacts (varyingFamily A T) ordConnected_Iic ∅
      (by
        intro a b hab ε hε
        have H := P.converges a b hab
        filter_upwards [H.2.1,H.2.2.eventually_lt_const hε] with n hdom hn
        have hd := fDistance_restrict_le_fDistanceWithin (J := ∅) (varyingFamily A Q)
          P.comparison n hdom.1 hab H.1
        have he : (Q.restrict hab).IsAEIsometricOn (T.restrict hab) ∅ :=
          ⟨e.restrictWindow hab hab,empty_subset _⟩
        refine ⟨hdom.1,?_⟩
        simp only [empty_inter] at hd hn ⊢
        change ((A n).restrict hdom.1).fDistance (T.restrict hab) ∅ < ε
        rw [← he.fDistance_eq_right]
        exact hd.trans_lt hn)
    exact ⟨D,hD⟩
  exact {
    depth := P.depth
    depth_tendsto := P.depth_tendsto
    metric := P.metric
    ricciFlow := P.ricciFlow
    pole := P.pole
    comparison := HC.choose
    converges := HC.choose_spec
    entropy := P.entropy }

end RicciFlow.VolumeDichotomy
