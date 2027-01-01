/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSelectedTangentOriginalZeroAgeEntropy

/-! # Intrinsic zero-age entropy equals the native tangent entropy at every interior pole -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L₀ : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)

/-- A single diagonal of the original closed presentation realizes the intrinsic zero-age
entropy as the mean of the distinguished unit-age potential minus two. The time window
and physical indices are selected explicitly even for poles outside early source slabs. -/
theorem exists_presented_tangent_with_native_entropy
    (dim : Module.finrank ℝ E = 4)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (full : Q.times = Iic h) (hterminal : Q.HasSingletonSlice h)
    {b : ℝ} (hb : b < h)
    (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩) :
    ∃ (s : ℕ → ℕ) (hs : StrictMono s)
      (hmem : ∀ i, b ∈ (closedPoleSlab (P.depth (s i)) h hh).carrier),
    let R := P.subsequence s hs.tendsto_atTop
    let B := closedInteriorBasedPole Q full hb z
    let times : ∀ o, (B : ℝ) ∈ (R.poleRows o).times := fun o => match o with
      | none => B.property
      | some i => by
          change (B : ℝ) ∈ (closedPoleSlab (P.depth (s i)) h hh).carrier
          simpa only [B, closedInteriorBasedPole, closedLimitInteriorPole, add_zero] using hmem i
    ∃ xs : ∀ o, (R.poleRows o).flow.Slice ⟨B, times o⟩, xs none = z ∧
      R.comparison.PointConvergesWithinIn (fun o => ⟨B, times o⟩) xs ∅
        (Iic h ∩ Iio (B : ℝ)) ∧
      ∃ budget : ℝ, 0 < budget ∧ ∀ (ε : ℕ → ℝ), (∀ k, ε k ∈ Ioo (0 : ℝ) 1) → Tendsto ε atTop (𝓝 0) →
      ∃ (X : ClosedInteriorPresentedTangentWithClosedComparison
          (E := E) (N := N) Q full hb z (-budget)) (κ index : ℕ → ℕ),
        StrictMono κ ∧ Tendsto (ε ∘ κ) atTop (𝓝 0) ∧ StrictMono index ∧
          StrictMono (s ∘ index) ∧
          (∀ n, X.presentation.rowAlmostSelfsimilar n 0 (X.presentation.pole n)
            (ε (κ n)) 1) ∧
          Tendsto X.presentation.unitNashAnchor atTop
            (𝓝 (⨆ r, ambientPointedNashBefore Q full (closedLimitInteriorPole Q full hb z) r)) ∧
          (let τ : X.tangent.times := ⟨-1, X.all_times.ge (by norm_num)⟩
           (⨆ r, ambientPointedNashBefore Q full (closedLimitInteriorPole Q full hb z) r) =
             (∫ y, distinguishedUnitPotential 4 X.all_times y
               ∂(X.tangent.conjugate.probability τ)) - 2) ∧
          ∀ n, MapsTo (fun t : ℝ => b + t / (X.scale n : ℝ) ^ 2)
              (closedPoleSlab (X.presentation.depth n) 0 (le_refl 0)).carrier
              (closedPoleSlab (P.depth (s (index n))) h hh).carrier ∧
            X.presentation.metric n = rescaledMetricFamily (P.metric (s (index n)))
              ((X.scale n : ℝ) ^ 2)
              (@sq_scale_pos (X.scale n) (X.toClosedInteriorPresentedTangent.scale_nonzero n)) b ∧
            X.presentation.pole n = (xs (some (index n))).val := by
  have hd : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hd.eventually (eventually_gt_atTop (-b)))
  let s (i : ℕ) := i + k
  have hs : StrictMono s := fun _ _ h => Nat.add_lt_add_right h k
  have hmem (i : ℕ) : b ∈ (closedPoleSlab (P.depth (s i)) h hh).carrier := by
    refine ⟨?_, hb.le⟩
    have hi := hk (i+k) (Nat.le_add_left k i)
    change -((P.depth (i+k) : ℝ) + 1) ≤ b
    linarith
  refine ⟨s, hs, hmem, ?_⟩
  intro R B times
  obtain ⟨xs, hxs, hpoint, budget, hbudget, applyTolerance⟩ :=
    R.exists_presented_tangent_with_original_zero_age_entropy
      dim h17 hthree hH full hterminal hb z hmem
  refine ⟨xs, hxs, hpoint, budget, hbudget, ?_⟩
  intro ε hε hzero
  obtain ⟨X, κ, index, hκ, hεzero, hindex, hASS, anchors, hrows⟩ :=
    applyTolerance ε hε hzero
  have orig : (⟨⟨B,times none⟩,xs none⟩ : Q.flow.SpaceTime) =
      closedLimitInteriorPole Q full hb z := by
    rw [hxs]
    rfl
  change Tendsto X.presentation.unitNashAnchor atTop
    (𝓝 (⨆ r, ambientPointedNashBefore Q full ⟨⟨B,times none⟩,xs none⟩ r)) at anchors
  rw [orig] at anchors
  have tc : X.tangent.flow.IsHConcentrated (bamlerHn 4) := by
    simpa only [dim] using (X.bounds _ Subset.rfl).concentrated
  have mean := (X.presentation.unitNashAnchor_limit_eq_distinguished_mean dim X.all_times
    X.pole tc h17 hthree anchors).2.1
  refine ⟨X, κ, index, hκ, hεzero, hindex, hs.comp hindex, hASS, anchors, ?_, hrows⟩
  norm_num only [dim,Nat.cast_ofNat] at mean
  exact mean

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
