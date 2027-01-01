/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentRowPredicateComparison
import RicciFlow.VolumeDichotomy.ClosedTangentSelfsimilarAllPoleScaleFamily
import RicciFlow.VolumeDichotomy.ClosedTangentPresentedExistence

/-! # The actual selfsimilar tangent and its closed-row comparison witnesses -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Intersect the two eventual row predicates before diagonal selection.
The resulting presentation retains the actual native all-poles Nash bound
and the almost-selfsimilarity test on the very same metrics and kernels. -/
theorem exists_closedTangentSourceLimit_with_selfsimilar_all_pole_rows_and_closed_comparison {L : ℝ}
    (F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (P : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F k))
    (hN : ∀ k, (P k).AllPoleNashLower L)
    (ε : ℕ → ℝ)
    (hs : ∀ k, ∀ᶠ i in atTop, (P k).rowAlmostSelfsimilar i 0 ((P k).pole i) (ε k) 1) :
    ∃ X : ClosedTangentSourceLimit (E := E) (N := N) F L,
      (∀ t, CompleteSpace (X.presentation.comparison.Space t)) ∧
        (∀ t, SeparableSpace (X.presentation.comparison.Space t)) ∧
          X.presentation.AllPoleNashLower L ∧
        ∀ n, X.presentation.rowAlmostSelfsimilar n 0 (X.presentation.pole n) (ε (X.seq n)) 1 := by
  let test := fun (k d : ℕ) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
      (hg : IsRicciFlowOn g (closedPoleSlab d 0 (le_refl 0)).carrier) (p : N) =>
    (∀ s ∈ (closedPoleSlab d 0 (le_refl 0)).carrier,
      ∀ t ∈ (closedPoleSlab d 0 (le_refl 0)).carrier, s < t → ∀ x : N,
        L ≤ pointedNashEntropy g
          (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth) s t x) ∧
    IsAlmostSelfsimilar
      ({ base.metric := g } : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab d 0 (le_refl 0)))
      (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth) 0 (ε k) 1 p
  have htest (k : ℕ) : ∀ᶠ i in atTop, test k ((P k).depth i) ((P k).metric i)
      ((P k).ricciFlow i) ((P k).pole i) := by
    filter_upwards [hN k, hs k] with i hi hgood
    exact ⟨hi, hgood⟩
  obtain ⟨X, hC, hsep, hX⟩ :=
    exists_closedTangentSourceLimit_with_row_predicate_and_closed_comparison F P test htest
  exact ⟨X, hC, hsep, Eventually.of_forall (fun n => (hX n).1), fun n => (hX n).2⟩


/-- Actual tangent data with completeness and separability for its own
closed-row comparison, in addition to the original outer comparison. -/
structure ClosedInteriorPresentedTangentWithClosedComparison {h b : ℝ}
    (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h) (hb : b < h)
    (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩) (L : ℝ)
    extends ClosedInteriorPresentedTangent (E := E) (N := N) Q full hb z L where
  closedComparison_complete : ∀ t, CompleteSpace (presentation.comparison.Space t)
  closedComparison_separable : ∀ t, SeparableSpace (presentation.comparison.Space t)

/-- Package an already supplied source limit along arbitrary supplied scales.
The original outer comparison and the actual closed-row comparison are both
retained, with their respective complete/separable witnesses. -/
def ClosedTangentSourceLimit.toInteriorPresentedWithClosedComparison
    {h b L : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {full : Q.times = Iic h} {hb : b < h}
    {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
    {scale : ℕ → ℝ≥0} [∀ n, NeZero (scale n)]
    (X : ClosedTangentSourceLimit (E := E) (N := N)
      (fun n => closedTangentSourcePair (closedLimitInteriorPast Q full hb) z (scale n)) L)
    (hstrict : StrictMono (fun n => (scale (X.seq n) : ℝ)))
    (hdiv : Tendsto (fun n => (scale (X.seq n) : ℝ)) atTop atTop)
    (hPC : ∀ t, CompleteSpace (X.presentation.comparison.Space t))
    (hPS : ∀ t, SeparableSpace (X.presentation.comparison.Space t)) :
    ClosedInteriorPresentedTangentWithClosedComparison (E := E) (N := N) Q full hb z L := by
  let selected := fun n => scale (X.seq n)
  let : ∀ n, NeZero (selected n) := fun n => inferInstanceAs (NeZero (scale (X.seq n)))
  let base : ClosedInteriorPresentedTangent (E := E) (N := N) Q full hb z L := {
    scale := selected
    scale_strict := hstrict
    scale_tendsto := hdiv
    tangent := X.limit
    all_times := X.all_times
    future_continuous := X.future_continuous
    bounds := X.bounds
    pole := X.pole
    isTangent := isTangentFlowAlong_of_closedTangentSource_convergence
      (closedLimitInteriorPast Q full hb) z X.limit X.pole selected X.comparison X.converges
    presentation := X.presentation
    comparison := X.comparison
    complete := X.complete
    separable := X.separable
    converges := X.converges }
  exact {
    toClosedInteriorPresentedTangent := base
    closedComparison_complete := hPC
    closedComparison_separable := hPS }

namespace ClosedNoncollapsedLimitPresentation
variable {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)

/-- At the original pole, construct a tangent and its closed presentation with
the all-poles Nash bound and the unit-scale Bamler defects bounded by a
subsequence of the prescribed tolerances, on the same closed rows. The same
tangent retains the outer metric-flow convergence.
Passing these defects to an exact shrinking equation on the regular locus
is a subsequent argument. The actual closed-row comparison retains its own
complete and separable spaces. -/
theorem exists_presented_tangent_with_selfsimilar_all_pole_rows_and_closed_comparison
    (hN : P.AllPoleNashLower L)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (full : Q.times = Iic h) {b : ℝ} (hb : b < h)
    (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩)
    (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1) (hzero : Tendsto ε atTop (𝓝 0)) :
    ∃ (X : ClosedInteriorPresentedTangentWithClosedComparison
        (E := E) (N := N) Q full hb z L) (κ : ℕ → ℕ),
      StrictMono κ ∧ Tendsto (ε ∘ κ) atTop (𝓝 0) ∧
        X.presentation.AllPoleNashLower L ∧
          ∀ n, X.presentation.rowAlmostSelfsimilar n 0 (X.presentation.pole n) (ε (κ n)) 1 := by
  classical
  let B := closedInteriorBasedPole Q full hb z
  have hB : (B : ℝ) < h := by
    simpa only [B, closedInteriorBasedPole, closedLimitInteriorPole, add_zero] using hb
  have hd : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hd.eventually (eventually_gt_atTop (-(B : ℝ))))
  let s (i : ℕ) := i + k
  have hs : StrictMono s := fun _ _ h => Nat.add_lt_add_right h k
  let R := P.subsequence s hs.tendsto_atTop
  have hmem (i : ℕ) : (B : ℝ) ∈ (closedPoleSlab (R.depth i) h hh).carrier := by
    refine ⟨?_, hB.le⟩
    have hi := hk (i+k) (Nat.le_add_left k i)
    change -((P.depth (i+k) : ℝ) + 1) ≤ (B : ℝ)
    linarith
  obtain ⟨e, he, hgood⟩ :=
    R.exists_dyadic_selfsimilar_all_pole_presentations
      (hs.tendsto_atTop.eventually hN) hH B z hB hmem ε hε
  let scale (i : ℕ) := (2 : ℝ≥0) ^ e i
  let : ∀ i, NeZero (scale i) := fun i => inferInstanceAs (NeZero ((2 : ℝ≥0) ^ e i))
  let G := closedLimitInteriorPast Q full hb
  let F (i : ℕ) := closedTangentSourcePair G z (scale i)
  have prs (i : ℕ) : ∃ S : ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) L (F i), S.AllPoleNashLower L ∧
        ∀ᶠ j in atTop, S.rowAlmostSelfsimilar j 0 (S.pole j) (ε i) 1 := by
    obtain ⟨S, hNS, hS⟩ := hgood i
    let a := closedInteriorNormalizedPastPairIsometry Q full hb z (scale i)
    let a' : AEIsometry (F i) (normalizedPastPair Q B z (scale i)) :=
      { toAEFlowIsometry := a.toAEFlowIsometry, map_probability := a.map_probability }
    exact ⟨S.of_pair_isometry a'.symm, hNS, hS⟩
  choose S hNS hS using prs
  obtain ⟨Y, hPC, hPS, hNY, hy⟩ :=
    exists_closedTangentSourceLimit_with_selfsimilar_all_pole_rows_and_closed_comparison
      F S hNS ε hS
  let sc := scale ∘ Y.seq
  have hs' : StrictMono (fun n => (sc n : ℝ)) := by
    intro i j hij
    change (2 : ℝ) ^ e (Y.seq i) < (2 : ℝ) ^ e (Y.seq j)
    exact pow_lt_pow_right₀ (by norm_num) (he (Y.strict hij))
  have hdiv : Tendsto (fun n => (sc n : ℝ)) atTop atTop := by
    simpa only [sc, scale, Function.comp_def, NNReal.coe_pow, NNReal.coe_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).comp
        (he.comp Y.strict).tendsto_atTop
  let X := Y.toInteriorPresentedWithClosedComparison
    (Q := Q) (full := full) (hb := hb) (z := z) (scale := scale) hs' hdiv hPC hPS
  exact ⟨X, Y.seq, Y.strict, hzero.comp Y.strict.tendsto_atTop, hNY, hy⟩


end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
