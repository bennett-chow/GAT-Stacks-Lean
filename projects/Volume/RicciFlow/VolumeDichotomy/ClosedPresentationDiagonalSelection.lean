/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPresentationDiagonalData
import RicciFlow.Bamler.MetricFlow.PairConvergenceUniqueness
import RicciFlow.Bamler.MetricFlow.PairIntrinsicTriangle

/-! # A genuine inner row on each growing compact window -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Choose one outer pair and one of its actual presenting rows for each
window. The selected row has depth at least k and retains its original Nash
floor; both intrinsic distance errors are evaluated on that same window. -/
theorem exists_closedPresentationDiagonalData {L : ℝ}
    (F : Option ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))) {A : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (F o).flow) A)
    (hconv : ConvergesWithinOnCompacts F C ∅)
    (P : ∀ i, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F (some i))) :
    Nonempty (ClosedPresentationDiagonalData F P) := by
  classical
  have hchoice (k : ℕ) : ∃ i j : ℕ, ∃ hi : k ≤ i, ∃ hd : k ≤ (P i).depth j,
      L ≤ pointedNashEntropy ((P i).metric j)
        (heatKernelOverOfLocallySmooth ((P i).metric j) ordConnected_Icc
          ((P i).ricciFlow j).locallySmooth)
        (0-1) 0 ((P i).pole j) ∧
      fDistance ((closedPresentationRow (P i) j).restrict (closedPresentationRow_window (P i) hd))
        ((F none).restrict (closedPresentationIntegerWindow_subset k)) ∅ <
          closedPresentationDiagonalError k + closedPresentationDiagonalError k := by
    let W := closedPresentationIntegerWindow k
    have hW := closedPresentationIntegerWindow_subset k
    have htol := closedPresentationDiagonalError_pos k
    have Houter := hconv (-((k:ℝ)+1)) 0 hW
    obtain ⟨i,hi,hik⟩ := ((Houter.2.2.eventually_lt_const htol).and
      (eventually_ge_atTop k)).exists
    have hdouter := fDistance_restrict_le_fDistanceWithin (J := ∅) F C i hW hW Houter.1
    have houter : fDistance ((F (some i)).restrict hW) ((F none).restrict hW) ∅ <
        closedPresentationDiagonalError k := by
      simpa only [empty_inter] using! hdouter.trans_lt hi
    have Hinner := (P i).converges (-((k:ℝ)+1)) 0 hW
    have hdepth := (P i).depth_tendsto.eventually (eventually_ge_atTop k)
    have hjgood : ∀ᶠ j in atTop, ∃ hd : k ≤ (P i).depth j,
        L ≤ pointedNashEntropy ((P i).metric j)
          (heatKernelOverOfLocallySmooth ((P i).metric j) ordConnected_Icc
            ((P i).ricciFlow j).locallySmooth) (0-1) 0 ((P i).pole j) ∧
        fDistance ((closedPresentationRow (P i) j).restrict (closedPresentationRow_window (P i) hd))
          ((F (some i)).restrict hW) ∅ < closedPresentationDiagonalError k := by
      filter_upwards [Hinner.2.1,Hinner.2.2.eventually_lt_const htol,(P i).entropy,hdepth]
        with j hjdom hjsmall hjentropy hjdepth
      refine ⟨hjdepth,hjentropy,?_⟩
      have hdj := fDistance_restrict_le_fDistanceWithin (J := ∅)
        (varyingFamily (fun j => closedPresentationRow (P i) j) (F (some i)))
        (P i).comparison j hjdom.1 hW Hinner.1
      simpa only [empty_inter] using! hdj.trans_lt hjsmall
    obtain ⟨j,hd,hentropy,hinner⟩ := hjgood.exists
    refine ⟨i,j,hik,hd,hentropy,?_⟩
    exact (fDistance_triangle _ ((F (some i)).restrict hW) _ ∅).trans_lt
      (ENNReal.add_lt_add hinner houter)
  choose i j hi hd hent hdist using hchoice
  exact ⟨{
    outer := i
    inner := j
    outer_le := hi
    depth_le := hd
    entropy := hent
    distance := hdist }⟩

end RicciFlow.VolumeDichotomy
