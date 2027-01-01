/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSourceCompactness

/-! # Preserving supplied diagonal closed-row provenance

A supplied row selector D can present any already selected outer limit.
Only the presentation is replaced. The outer subsequence, target and original
source comparison remain unchanged; no compactness argument is duplicated.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- A limit whose closed presentation consists literally of the supplied
inner rows on its selected original outer subsequence. -/
structure ClosedTangentSourceLimitWithRows {L : ℝ}
    (F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (P : ∀ n, ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) L (F n)) (D : ClosedTangentSourceRows F P)
    extends ClosedTangentSourceLimit (E := E) (N := N) F L where
  depth_eq : ∀ n, presentation.depth n = (P (seq n)).depth (D.inner (seq n))
  metric_eq : ∀ n, presentation.metric n = (P (seq n)).metric (D.inner (seq n))
  ricciFlow_heq : ∀ n, HEq (presentation.ricciFlow n)
    ((P (seq n)).ricciFlow (D.inner (seq n)))
  pole_eq : ∀ n, presentation.pole n = (P (seq n)).pole (D.inner (seq n))
  row_heq : ∀ n, HEq (closedPresentationRow presentation n)
    (closedPresentationRow (P (seq n)) (D.inner (seq n)))
  presentation_complete : ∀ t, CompleteSpace (presentation.comparison.Space t)
  presentation_separable : ∀ t, SeparableSpace (presentation.comparison.Space t)

/-- Replace only the target presentation by the literal supplied rows.
The original outer subsequence, target and source comparison are retained.
The lower bound L is the unit-pole Nash anchor of this presentation. -/
def ClosedTangentSourceLimit.withRows {L : ℝ}
    {F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))}
    {P : ∀ n, ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) L (F n)}
    (X : ClosedTangentSourceLimit (E := E) (N := N) F L)
    (D : ClosedTangentSourceRows F P) : ClosedTangentSourceLimitWithRows F P D := by
  classical
  let d := fun k => (P k).depth (D.inner k)
  let g := fun k => (P k).metric (D.inner k)
  let hg := fun k => (P k).ricciFlow (D.inner k)
  let p := fun k => (P k).pole (D.inner k)
  let A := fun k => closedPoleHeatPair (le_refl 0) (d k) (g k) (hg k) (p k)
  have hlocal : ∀ a b : ℝ, ∀ hab : Icc a b ⊆ Iic (0 : ℝ), ∀ ε : ℝ≥0∞, 0 < ε →
      ∀ᶠ n in atTop, ∃ h : Icc a b ⊆
          (closedPoleSlab (d (X.seq n)) 0 (le_refl 0)).carrier,
        fDistance ((A (X.seq n)).restrict h) (X.limit.restrict hab)
          (∅ ∩ Icc a b) < ε := by
    intro a b hab ε hε
    obtain ⟨r, _, hr, hre⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hr0 : 0 < r := ENNReal.ofReal_pos.mp hr
    let δ : ℝ≥0∞ := ENNReal.ofReal (r / 2)
    have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (half_pos hr0)
    have hsum : δ + δ < ε := calc
      δ + δ = ENNReal.ofReal r := by
        dsimp [δ]
        rw [← ENNReal.ofReal_add (half_pos hr0).le (half_pos hr0).le, add_halves]
      _ < ε := hre
    have H := X.converges a b hab
    filter_upwards [X.strict.tendsto_atTop.eventually (D.local_distance a b hab δ hδ),
      H.2.1, H.2.2.eventually_lt_const hδ] with n hn hdom hsmall
    obtain ⟨hrow, hnear⟩ := hn
    have hd := fDistance_restrict_le_fDistanceWithin (J := ∅)
      (varyingFamily (fun n => F (X.seq n)) X.limit) X.comparison n hdom.1 hab H.1
    simp only [empty_inter] at hd hsmall ⊢
    have hnear' : fDistance ((A (X.seq n)).restrict hrow)
        ((F (X.seq n)).restrict hab) ∅ < δ := hnear
    exact ⟨hrow, (fDistance_triangle _ ((F (X.seq n)).restrict hab) _ ∅).trans_lt
      ((ENNReal.add_lt_add hnear' (hd.trans_lt hsmall)).trans hsum)⟩
  let H := exists_convergesWithinOnCompacts
    (varyingFamily (fun n => A (X.seq n)) X.limit) ordConnected_Iic ∅ hlocal
  let C := Classical.choose H
  have hC := Classical.choose_spec H
  let S : ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) L X.limit := {
    depth := d ∘ X.seq
    depth_tendsto := D.depth_tendsto.comp X.strict.tendsto_atTop
    metric := g ∘ X.seq
    ricciFlow := fun n => hg (X.seq n)
    pole := p ∘ X.seq
    comparison := C
    converges := hC.2.2.2
    entropy := Eventually.of_forall (fun n => D.entropy (X.seq n)) }
  exact {
    toClosedTangentSourceLimit := { X with presentation := S }
    depth_eq := fun _ => rfl
    metric_eq := fun _ => rfl
    ricciFlow_heq := fun _ => HEq.rfl
    pole_eq := fun _ => rfl
    row_heq := fun _ => HEq.rfl
    presentation_complete := hC.1
    presentation_separable := hC.2.1 }

/-- Row provenance does not select a new original outer subsequence. -/
theorem ClosedTangentSourceLimit.withRows_seq {L : ℝ}
    {F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))}
    {P : ∀ n, ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) L (F n)}
    (X : ClosedTangentSourceLimit (E := E) (N := N) F L)
    (D : ClosedTangentSourceRows F P) : (X.withRows D).seq = X.seq := rfl

/-- Row provenance does not select a new tangent target. -/
theorem ClosedTangentSourceLimit.withRows_limit {L : ℝ}
    {F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))}
    {P : ∀ n, ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) L (F n)}
    (X : ClosedTangentSourceLimit (E := E) (N := N) F L)
    (D : ClosedTangentSourceRows F P) : (X.withRows D).limit = X.limit := rfl

/-- The comparison of the original outer family is retained exactly. -/
theorem ClosedTangentSourceLimit.withRows_comparison {L : ℝ}
    {F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))}
    {P : ∀ n, ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) L (F n)}
    (X : ClosedTangentSourceLimit (E := E) (N := N) F L)
    (D : ClosedTangentSourceRows F P) : (X.withRows D).comparison = X.comparison := rfl

/-- Supplied diagonal rows can be fixed before the outer compactness
selection and retained literally in the resulting closed presentation. -/
theorem exists_closedTangentSourceLimit_with_rows {L : ℝ}
    (F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (P : ∀ n, ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) L (F n)) (D : ClosedTangentSourceRows F P) :
    Nonempty (ClosedTangentSourceLimitWithRows F P D) := by
  obtain ⟨X⟩ := exists_closedTangentSourceLimit F P
  exact ⟨X.withRows D⟩

end RicciFlow.VolumeDichotomy
