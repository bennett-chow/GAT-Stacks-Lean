/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSourceRowsOnPrescribedComparisons
import RicciFlow.VolumeDichotomy.ClosedOriginalCalibratedTangentStages

/-! # A calibrated closed-source tangent retaining tests on the original closed rows -/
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

/-- On the actual closed-source diagonal, any countable family of tests valid eventually
at each fixed scale can be imposed together with the native selfsimilarity tolerances
and the original zero-age entropy. Each test may inspect the original row number and
hence its prescribed maps, kernel and pole. The chosen rows still have the explicit
affine clock and the original rescaled metric and pole. -/
theorem exists_calibrated_tangent_retaining_original_row_tests
    (dim : Module.finrank ℝ E = 4)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (full : Q.times = Iic h) (hterminal : Q.HasSingletonSlice h)
    {b : ℝ} (hb : b < h)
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
      ∃ budget : ℝ, 0 < budget ∧ ∀ (ε : ℕ → ℝ), (∀ k, ε k ∈ Ioo (0 : ℝ) 1) → Tendsto ε atTop (𝓝 0) →
      ∀ test : ℕ → ℝ≥0 → ℕ → Prop, (∀ m c, ∀ᶠ i in atTop, test m c i) →
      ∃ (X : ClosedInteriorPresentedTangentWithClosedComparison
          (E := E) (N := N) Q full hb z (-budget)) (κ index : ℕ → ℕ),
        StrictMono κ ∧ Tendsto (ε ∘ κ) atTop (𝓝 0) ∧ StrictMono index ∧
          (∀ n, X.presentation.rowAlmostSelfsimilar n 0 (X.presentation.pole n)
            (ε (κ n)) 1) ∧
          Tendsto X.presentation.unitNashAnchor atTop
            (𝓝 (⨆ r, ambientPointedNashBefore Q full ⟨⟨B,times none⟩,xs none⟩ r)) ∧
          (∀ n m, m ≤ κ n → test m (X.scale n) (index n)) ∧
          ∀ n, MapsTo (fun t : ℝ => b + t / (X.scale n : ℝ) ^ 2)
              (closedPoleSlab (X.presentation.depth n) 0 (le_refl 0)).carrier
              (closedPoleSlab (P.depth (index n)) h hh).carrier ∧
            X.presentation.metric n = rescaledMetricFamily (P.metric (index n))
              ((X.scale n : ℝ) ^ 2)
              (@sq_scale_pos (X.scale n) (X.toClosedInteriorPresentedTangent.scale_nonzero n)) b ∧
            X.presentation.pole n = (xs (some (index n))).val := by
  classical
  intro B times
  obtain ⟨xs, hxs, hpoint, budget, hbudget, stages⟩ :=
    P.exists_original_calibrated_tangent_stages dim h17 hthree hH full hterminal hb z hmem
  refine ⟨xs, hxs, hpoint, budget, hbudget, ?_⟩
  intro ε hε hzero test late
  obtain ⟨C⟩ := stages ε hε hzero
  let scale k := (2 : ℝ≥0)^C.exponent k
  let : ∀ i, NeZero (scale i) := fun i => inferInstanceAs (NeZero ((2 : ℝ≥0)^C.exponent i))
  let F k := closedTangentSourcePair (closedLimitInteriorPast Q full hb) z (scale k)
  obtain ⟨outer⟩ := exists_closedTangentSourceLimit F C.stage
  obtain ⟨D, _, _, _, hindices, good, anchors, retained⟩ :=
    outer.exists_calibrated_rows_with_prescribed_tests C.stage C.row C.strict ε C.anchor _
      (fun k => (hε k).1) hzero C.zeroAge C.similar C.atScale
      (fun m k j => test m (scale k) (C.row k j))
      (fun k m _ => (C.strict k).tendsto_atTop.eventually (late m (scale k)))
  let Y := outer.withRows D
  let sc := scale ∘ Y.seq
  have hs' : StrictMono (fun n => (sc n : ℝ)) := by
    intro i j hij
    change (2 : ℝ) ^ C.exponent (Y.seq i) < (2 : ℝ) ^ C.exponent (Y.seq j)
    exact pow_lt_pow_right₀ (by norm_num) (C.growing (Y.strict hij))
  have hdiv : Tendsto (fun n => (sc n : ℝ)) atTop atTop := by
    simpa only [sc, scale, Function.comp_def, NNReal.coe_pow, NNReal.coe_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).comp
        (C.growing.comp Y.strict).tendsto_atTop
  let X := Y.toClosedTangentSourceLimit.toInteriorPresentedWithClosedComparison
    (Q := Q) (full := full) (hb := hb) (z := z) (scale := scale) hs' hdiv
    Y.presentation_complete Y.presentation_separable
  refine ⟨X, Y.seq, (fun n => C.row (Y.seq n) (D.inner (Y.seq n))), Y.strict,
    hzero.comp Y.strict.tendsto_atTop, hindices, good, anchors, retained, ?_⟩
  intro n
  obtain ⟨window, metric, pole⟩ := C.physical (Y.seq n) (D.inner (Y.seq n))
  change MapsTo _ (closedPoleSlab (Y.presentation.depth n) 0 (le_refl 0)).carrier _ ∧ _
  rw [Y.depth_eq]
  exact ⟨window, (Y.metric_eq n).trans metric, (Y.pole_eq n).trans pole⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
