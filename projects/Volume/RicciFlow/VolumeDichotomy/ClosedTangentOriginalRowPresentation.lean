/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScaleFamilyProvenance
import RicciFlow.VolumeDichotomy.ClosedTangentRowSelectionProvenance
import RicciFlow.VolumeDichotomy.ClosedTangentSelfsimilarClosedComparison

/-! # One actual tangent with its literal original closed rows

The common original poles are chosen before all scales and tolerances. The
closed presentation below belongs to the same selected tangent as the outer
comparison. Its metrics, poles and entire clocks retain their original row
indices. An exact soliton equation and CMZ comparisons are subsequent inputs.
The analytic passage in Bamler III, arXiv v2, Thm_limit_from_selfsimilar, is
not asserted by this construction.
-/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)

/-- On a source tail admitting the prescribed original pole time, construct
one tangent, its closed presentation and a strict original source subsequence.
The source poles converge in the original comparison; the literal closed rows
satisfy both the all-poles entropy floor and the prescribed unit tests. -/
theorem exists_presented_tangent_with_original_rows_on_admitted_source
    (hN : P.AllPoleNashLower L)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (full : Q.times = Iic h) {b : ℝ} (hb : b < h)
    (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩)
    (hmem : ∀ i, b ∈ (closedPoleSlab (P.depth i) h hh).carrier) :
    let B := closedInteriorBasedPole Q full hb z
    let times : ∀ o, (B : ℝ) ∈ (P.poleRows o).times := fun o => match o with
      | none => B.property
      | some i => by
          change (B : ℝ) ∈ (closedPoleSlab (P.depth i) h hh).carrier
          simpa only [B, closedInteriorBasedPole, closedLimitInteriorPole, add_zero] using hmem i
    ∃ xs : ∀ o, (P.poleRows o).flow.Slice ⟨B, times o⟩, xs none = z ∧
      P.comparison.PointConvergesWithinIn (fun o => ⟨B, times o⟩) xs ∅ (Iic h ∩ Iio (B : ℝ)) ∧
      ∀ (ε : ℕ → ℝ), (∀ k, ε k ∈ Ioo (0 : ℝ) 1) → Tendsto ε atTop (𝓝 0) →
      ∃ (X : ClosedInteriorPresentedTangentWithClosedComparison
          (E := E) (N := N) Q full hb z L) (κ index : ℕ → ℕ),
        StrictMono κ ∧ Tendsto (ε ∘ κ) atTop (𝓝 0) ∧ StrictMono index ∧
          X.presentation.AllPoleNashLower L ∧
          (∀ n, X.presentation.rowAlmostSelfsimilar n 0 (X.presentation.pole n)
            (ε (κ n)) 1) ∧
          ∀ n, MapsTo (fun t : ℝ => b + t / (X.scale n : ℝ) ^ 2)
              (closedPoleSlab (X.presentation.depth n) 0 (le_refl 0)).carrier
              (closedPoleSlab (P.depth (index n)) h hh).carrier ∧
            X.presentation.metric n = rescaledMetricFamily (P.metric (index n))
              ((X.scale n : ℝ) ^ 2)
              (@sq_scale_pos (X.scale n) (X.toClosedInteriorPresentedTangent.scale_nonzero n)) b ∧
            X.presentation.pole n = (xs (some (index n))).val := by
  classical
  intro B times
  have hB : (B : ℝ) < h := by
    simpa only [B, closedInteriorBasedPole, closedLimitInteriorPole, add_zero] using hb
  have hclock : (B : ℝ) = b := by
    simp only [B, closedInteriorBasedPole, closedLimitInteriorPole, add_zero]
  have hmemB (i : ℕ) : (B : ℝ) ∈ (closedPoleSlab (P.depth i) h hh).carrier := by
    simpa only [hclock] using hmem i
  obtain ⟨xs, hxs, hpoint, comp⟩ :=
    exists_rebasedClosed_poles_with_original_comparison P hH B z hmemB
  refine ⟨xs, hxs, hpoint, ?_⟩
  intro ε hε hzero
  have comp' (c : ℝ≥0) [NeZero c] := (comp c).imp (fun _ H => H.2.2)
  obtain ⟨e, he, index, hindex, S, hNS, hS, hrows⟩ :=
    P.exists_dyadic_selfsimilar_original_rows_of_common_poles hN B z hB hmemB
      (fun i => xs (some i)) comp' ε hε
  let scale (i : ℕ) := (2 : ℝ≥0) ^ e i
  let : ∀ i, NeZero (scale i) := fun i => inferInstanceAs (NeZero ((2 : ℝ≥0) ^ e i))
  let G := closedLimitInteriorPast Q full hb
  let F (i : ℕ) := closedTangentSourcePair G z (scale i)
  let a (i : ℕ) : AEIsometry (F i) (normalizedPastPair Q B z (scale i)) :=
    let iso := closedInteriorNormalizedPastPairIsometry Q full hb z (scale i)
    { toAEFlowIsometry := iso.toAEFlowIsometry, map_probability := iso.map_probability }
  let T (i : ℕ) := (S i).of_pair_isometry (a i).symm
  let test := fun (k d : ℕ) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
      (hg : IsRicciFlowOn g (closedPoleSlab d 0 (le_refl 0)).carrier) (p : N) =>
    (∀ s ∈ (closedPoleSlab d 0 (le_refl 0)).carrier,
      ∀ t ∈ (closedPoleSlab d 0 (le_refl 0)).carrier, s < t → ∀ x : N,
        L ≤ pointedNashEntropy g
          (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth) s t x) ∧
    IsAlmostSelfsimilar
      ({ base.metric := g } : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab d 0 (le_refl 0)))
      (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth) 0 (ε k) 1 p
  have htest (k : ℕ) : ∀ᶠ i in atTop, test k ((T k).depth i) ((T k).metric i)
      ((T k).ricciFlow i) ((T k).pole i) := by
    filter_upwards [hNS k, hS k] with i hi hs
    exact ⟨hi, hs⟩
  obtain ⟨D, Y, hindices, hy⟩ := exists_closedTangentSourceLimit_with_strict_original_rows
    F T test htest index hindex
  let sc := scale ∘ Y.seq
  have hs' : StrictMono (fun n => (sc n : ℝ)) := by
    intro i j hij
    change (2 : ℝ) ^ e (Y.seq i) < (2 : ℝ) ^ e (Y.seq j)
    exact pow_lt_pow_right₀ (by norm_num) (he (Y.strict hij))
  have hdiv : Tendsto (fun n => (sc n : ℝ)) atTop atTop := by
    simpa only [sc, scale, Function.comp_def, NNReal.coe_pow, NNReal.coe_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).comp
        (he.comp Y.strict).tendsto_atTop
  let X := Y.toClosedTangentSourceLimit.toInteriorPresentedWithClosedComparison
    (Q := Q) (full := full) (hb := hb) (z := z) (scale := scale) hs' hdiv
    Y.presentation_complete Y.presentation_separable
  refine ⟨X, Y.seq, (fun n => index (Y.seq n) (D.inner (Y.seq n))), Y.strict,
    hzero.comp Y.strict.tendsto_atTop, hindices,
    Eventually.of_forall (fun n => (hy n).1), (fun n => (hy n).2), ?_⟩
  intro n
  obtain ⟨hw, hd, hm, hp⟩ := hrows (Y.seq n) (D.inner (Y.seq n))
  have hdepth : X.presentation.depth n = D.inner (Y.seq n) :=
    (Y.depth_eq n).trans hd
  have hscale : X.scale n = scale (Y.seq n) := rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hdepth, hclock, hscale, scale] using hw
  · change Y.presentation.metric n = rescaledMetricFamily
      (P.metric (index (Y.seq n) (D.inner (Y.seq n)))) ((scale (Y.seq n) : ℝ) ^ 2)
      (sq_scale_pos (c := scale (Y.seq n))) b
    simpa only [hclock, scale] using (Y.metric_eq n).trans hm
  · exact (Y.pole_eq n).trans hp

/-- At any prescribed interior pole, first choose one original source tail
and one convergent pole family. Every later tolerance schedule admits an
actual tangent whose closed presentation uses a strict subsequence of those
same original rows, with the literal original clocks, metrics and poles. -/
theorem exists_presented_tangent_with_original_rows
    (hN : P.AllPoleNashLower L)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (full : Q.times = Iic h) {b : ℝ} (hb : b < h)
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
      ∀ (ε : ℕ → ℝ), (∀ k, ε k ∈ Ioo (0 : ℝ) 1) → Tendsto ε atTop (𝓝 0) →
      ∃ (X : ClosedInteriorPresentedTangentWithClosedComparison
          (E := E) (N := N) Q full hb z L) (κ index : ℕ → ℕ),
        StrictMono κ ∧ Tendsto (ε ∘ κ) atTop (𝓝 0) ∧ StrictMono index ∧
          StrictMono (s ∘ index) ∧ X.presentation.AllPoleNashLower L ∧
          (∀ n, X.presentation.rowAlmostSelfsimilar n 0 (X.presentation.pole n)
            (ε (κ n)) 1) ∧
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
  obtain ⟨xs, hxs, hpoint, applyTolerance⟩ :=
    R.exists_presented_tangent_with_original_rows_on_admitted_source
      (hs.tendsto_atTop.eventually hN) hH full hb z hmem
  refine ⟨xs, hxs, hpoint, ?_⟩
  intro ε hε hzero
  obtain ⟨X, κ, index, hκ, hεzero, hindex, hNX, hASS, hrows⟩ :=
    applyTolerance ε hε hzero
  exact ⟨X, κ, index, hκ, hεzero, hindex, hs.comp hindex, hNX, hASS, hrows⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
