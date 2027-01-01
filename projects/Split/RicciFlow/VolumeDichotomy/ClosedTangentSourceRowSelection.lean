/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPresentationDiagonalData

/-! # Closed rows approximating a sequence before selecting its tangent limit

The presentation and its entropy floor are fixed before the closed row is
chosen. No convergence or geometry of an outer target is assumed.
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- One genuine presenting row for every original outer member, on its
own expanding window. The original pointed Nash floor is retained. -/
structure ClosedTangentSourceRows {L : ℝ} (F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (P : ∀ n, ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) L (F n)) where
  inner : ℕ → ℕ
  depth_le : ∀ k, k ≤ (P k).depth (inner k)
  entropy : ∀ k, L ≤ pointedNashEntropy ((P k).metric (inner k))
    (heatKernelOverOfLocallySmooth ((P k).metric (inner k)) ordConnected_Icc
      ((P k).ricciFlow (inner k)).locallySmooth) (0 - 1) 0 ((P k).pole (inner k))
  distance : ∀ k, fDistance
    ((closedPresentationRow (P k) (inner k)).restrict
      (closedPresentationRow_window (P k) (depth_le k)))
    ((F k).restrict (closedPresentationIntegerWindow_subset k)) ∅ <
      closedPresentationDiagonalError k

/-- Native convergence of each supplied presentation gives actual closed
approximators at every stage, without selecting a putative tangent first. -/
theorem exists_closedTangentSourceRows {L : ℝ}
    (F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (P : ∀ n, ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) L (F n)) : Nonempty (ClosedTangentSourceRows F P) := by
  classical
  have hchoice (k : ℕ) : ∃ j : ℕ, ∃ hd : k ≤ (P k).depth j,
      L ≤ pointedNashEntropy ((P k).metric j)
        (heatKernelOverOfLocallySmooth ((P k).metric j) ordConnected_Icc
          ((P k).ricciFlow j).locallySmooth) (0 - 1) 0 ((P k).pole j) ∧
      fDistance ((closedPresentationRow (P k) j).restrict
        (closedPresentationRow_window (P k) hd))
        ((F k).restrict (closedPresentationIntegerWindow_subset k)) ∅ <
          closedPresentationDiagonalError k := by
    have hW := closedPresentationIntegerWindow_subset k
    have H := (P k).converges (-((k : ℝ) + 1)) 0 hW
    have hdepth := (P k).depth_tendsto.eventually (eventually_ge_atTop k)
    have hjgood : ∀ᶠ j in atTop, ∃ hd : k ≤ (P k).depth j,
        L ≤ pointedNashEntropy ((P k).metric j)
          (heatKernelOverOfLocallySmooth ((P k).metric j) ordConnected_Icc
            ((P k).ricciFlow j).locallySmooth) (0 - 1) 0 ((P k).pole j) ∧
        fDistance ((closedPresentationRow (P k) j).restrict
          (closedPresentationRow_window (P k) hd))
          ((F k).restrict hW) ∅ < closedPresentationDiagonalError k := by
      filter_upwards [H.2.1, H.2.2.eventually_lt_const (closedPresentationDiagonalError_pos k),
        (P k).entropy, hdepth] with j hjdom hjsmall hjentropy hjdepth
      refine ⟨hjdepth, hjentropy, ?_⟩
      have hdj := fDistance_restrict_le_fDistanceWithin (J := ∅)
        (varyingFamily (fun j => closedPresentationRow (P k) j) (F k))
        (P k).comparison j hjdom.1 hW H.1
      simpa only [empty_inter] using! hdj.trans_lt hjsmall
    exact hjgood.exists
  choose j hd hent hdist using hchoice
  exact ⟨{inner := j, depth_le := hd, entropy := hent, distance := hdist}⟩


/-- Depth escapes along the original outer index, before any subsequence
or limiting pair is chosen. -/
theorem ClosedTangentSourceRows.depth_tendsto {L : ℝ}
    {F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))}
    {P : ∀ n, ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) L (F n)} (D : ClosedTangentSourceRows F P) :
    Tendsto (fun k => (P k).depth (D.inner k)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop k] with n hn
  exact hn.trans (D.depth_le n)

/-- The selected genuine row approximates its original outer member on
every prescribed compact interval; there is still no limiting pair input. -/
theorem ClosedTangentSourceRows.local_distance {L : ℝ}
    {F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))}
    {P : ∀ n, ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) L (F n)} (D : ClosedTangentSourceRows F P)
    (a b : ℝ) (hab : Icc a b ⊆ Iic (0 : ℝ)) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ h : Icc a b ⊆
        (closedPoleSlab ((P k).depth (D.inner k)) 0 (le_refl 0)).carrier,
      fDistance ((closedPresentationRow (P k) (D.inner k)).restrict h)
        ((F k).restrict hab) ∅ < ε := by
  filter_upwards [closedPresentationIntegerWindow_eventually a b hab,
    closedPresentationDiagonalError_tendsto.eventually_lt_const hε] with k hW hsmall
  let hrow := closedPresentationRow_window (P k) (D.depth_le k)
  refine ⟨hW.trans hrow, ?_⟩
  have hsub := fDistance_restrict_le_of_subset
    (closedPresentationRow (P k) (D.inner k)) (F k) hrow
    (closedPresentationIntegerWindow_subset k) hW measurableSet_Icc ∅
  simp only [empty_inter] at hsub
  exact hsub.trans_lt ((D.distance k).trans hsmall)

end RicciFlow.VolumeDichotomy
