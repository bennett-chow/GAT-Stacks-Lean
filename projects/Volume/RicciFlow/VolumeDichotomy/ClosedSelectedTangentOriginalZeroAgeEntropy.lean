/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalFullRowNashLimits
import RicciFlow.VolumeDichotomy.ClosedTangentEntropyOriginalClock
import RicciFlow.VolumeDichotomy.ClosedTangentPoleEntropyExistence
import RicciFlow.VolumeDichotomy.ClosedOriginalTangentScalarBracketIdentification

/-! # One good tangent with the original pole's actual zero-age entropy
Bamler III, arXiv v2, `Thm_Nash_on_tangent_cones`. The fixed-age comparison is imposed
before choosing the physical inner row. Both the soliton defect and the entropy error
then vanish on the same strictly increasing sequence of original closed rows.
-/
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

/-- The prescribed tangent has vanishing selfsimilarity defects and its actual unit
anchors converge to the original pole's zero-age entropy. The physical origins, clock,
pole sequence and comparison maps of the selected tangent are retained. -/
theorem exists_presented_tangent_with_original_zero_age_entropy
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
      ∃ (X : ClosedInteriorPresentedTangentWithClosedComparison
          (E := E) (N := N) Q full hb z (-budget)) (κ index : ℕ → ℕ),
        StrictMono κ ∧ Tendsto (ε ∘ κ) atTop (𝓝 0) ∧ StrictMono index ∧
          (∀ n, X.presentation.rowAlmostSelfsimilar n 0 (X.presentation.pole n)
            (ε (κ n)) 1) ∧
          Tendsto X.presentation.unitNashAnchor atTop
            (𝓝 (⨆ r, ambientPointedNashBefore Q full ⟨⟨B,times none⟩,xs none⟩ r)) ∧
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
  let points : ∀ o, (P.poleRows o).flow.SpaceTime :=
    fun o => ⟨⟨B, times o⟩, xs o⟩
  have hpoint' : P.comparison.PointConvergesWithin
      (fun o => (points o).time) (fun o => (points o).point) ∅ := by
    apply hpoint.pointConvergesWithin
    change Q.times ∩ Iio (B : ℝ) ⊆ Iic h ∩ Iio (B : ℝ)
    intro t ht
    exact ⟨full ▸ ht.1, ht.2⟩
  obtain ⟨budget, hbudget, hfloor⟩ := P.exists_original_convergent_row_small_age_nash_floor
    full hH hterminal points hpoint' hB
  refine ⟨xs, hxs, hpoint, budget, hbudget, ?_⟩
  intro ε hε hzero
  have conc : Q.flow.IsHConcentrated (bamlerHn 4) := dim ▸ hH
  obtain ⟨α,hα,physical⟩ := P.exists_full_row_entropy_limits_at_original_poles
    dim full hterminal conc h17 hthree
  let R := P.subsequence α hα.tendsto_atTop
  obtain ⟨e,he,index,hindex,S,hS,hrows⟩ :=
    R.exists_half_dyadic_selfsimilar_original_rows_of_pole_entropy B z hB (fun i => hmemB (α i))
      (fun i => xs (some (α i))) (hα.tendsto_atTop.eventually hfloor) (fun c _ => by
        obtain ⟨C,_,_,cv⟩ := comp c
        exact ⟨varyingReindex C α,cv.varyingSubsequence hα.tendsto_atTop⟩) ε hε
  let scale (i : ℕ) := (2 : ℝ≥0) ^ e i
  let : ∀ i, NeZero (scale i) := fun i => inferInstanceAs (NeZero ((2 : ℝ≥0) ^ e i))
  let G := closedLimitInteriorPast Q full hb
  let F (i : ℕ) := closedTangentSourcePair G z (scale i)
  let a (i : ℕ) : AEIsometry (F i) (normalizedPastPair Q B z (scale i)) :=
    let iso := closedInteriorNormalizedPastPairIsometry Q full hb z (scale i)
    { toAEFlowIsometry := iso.toAEFlowIsometry, map_probability := iso.map_probability }
  let T (i : ℕ) := (S i).of_pair_isometry (a i).symm
  let orig := points none
  let age (k : ℕ) : Iio (orig.time : ℝ) :=
    ⟨(B : ℝ) - 1 / (scale k : ℝ) ^ 2,sub_lt_self _ (one_div_pos.mpr (sq_pos_of_pos
      (NNReal.coe_pos.mpr (NeZero.pos (scale k)))))⟩
  let A := ambientPointedNashBefore Q full orig
  have fixed (k : ℕ) : Tendsto (T k).unitNashAnchor atTop (𝓝 (A (age k))) := by
    have cv := (physical points ∅ hpoint' hB (age k)).comp (hindex k).tendsto_atTop
    apply cv.congr'
    apply Eventually.of_forall
    intro j
    obtain ⟨clock,depth,metric,pole⟩ := hrows k j
    have window : MapsTo (fun t : ℝ => (B : ℝ) + t / (scale k : ℝ) ^ 2)
        (closedPoleSlab ((T k).depth j) 0 (le_refl 0)).carrier
        (closedPoleSlab (P.depth (α (index k j))) h hh).carrier := by
      change MapsTo _ (closedPoleSlab ((S k).depth j) 0 (le_refl 0)).carrier _
      rwa [depth]
    exact (P.unitNashAnchor_eq_original_on_rescaled_row (T k) (α (index k j)) j B
      (scale k) (NNReal.coe_pos.mpr (NeZero.pos _)) _ window metric pole).symm
  let test := fun (k d : ℕ) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
      (hg : IsRicciFlowOn g (closedPoleSlab d 0 (le_refl 0)).carrier) (p : N) =>
    IsAlmostSelfsimilar
      ({ base.metric := g } : DifferentialGeometry.PDE.RicciFlow.SolutionOn
        (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab d 0 (le_refl 0)))
      (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth) 0 (ε k) 1 p ∧
      dist (pointedNashEntropy g (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth)
        (-1) 0 p) (A (age k)) < ε k
  have htest (k : ℕ) : ∀ᶠ i in atTop, test k ((T k).depth i) ((T k).metric i)
      ((T k).ricciFlow i) ((T k).pole i) := by
    exact (hS k).and (Metric.tendsto_nhds.mp (fixed k) _ (hε k).1)
  obtain ⟨D, Y, hindices, hy⟩ := exists_closedTangentSourceLimit_with_strict_original_rows
    F T test htest (fun k => α ∘ index k) (fun k => hα.comp (hindex k))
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
  have natScale : Tendsto (fun k => (scale k : ℝ)) atTop atTop := by
    simpa only [scale,Function.comp_def,NNReal.coe_pow,NNReal.coe_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).comp he.tendsto_atTop
  have clockLimit : Tendsto age atTop atTop :=
    tangent_unit_clock_tendsto_zero_age (fun k => (scale k : ℝ))
      (fun k => NNReal.coe_pos.mpr (NeZero.pos _)) natScale
  have goalEntropy := (P.original_ambient_nash_has_zero_age_limit dim full hterminal conc
    h17 hthree orig hB).2.2.2
  have limA := (goalEntropy.comp clockLimit).comp Y.strict.tendsto_atTop
  have err : Tendsto (fun n => dist (X.presentation.unitNashAnchor n) (A (age (Y.seq n))))
      atTop (𝓝 0) := squeeze_zero (fun _ => dist_nonneg) (fun n => (hy n).2.le)
        (hzero.comp Y.strict.tendsto_atTop)
  have anchors := (Metric.tendsto_nhds.mp limA)
  have finalEntropy : Tendsto X.presentation.unitNashAnchor atTop (𝓝 (⨆ r, A r)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ pos
    filter_upwards [err.eventually_lt_const (half_pos pos),anchors _ (half_pos pos)]
      with n first last
    change dist (A (age (Y.seq n))) (⨆ r, A r) < δ / 2 at last
    exact (dist_triangle _ (A (age (Y.seq n))) _).trans_lt (by linarith)
  refine ⟨X, Y.seq, (fun n => α (index (Y.seq n) (D.inner (Y.seq n)))), Y.strict,
    hzero.comp Y.strict.tendsto_atTop, hindices, (fun n => (hy n).1), finalEntropy, ?_⟩
  intro n
  obtain ⟨hw, hd, hm, hp⟩ := hrows (Y.seq n) (D.inner (Y.seq n))
  have hdepth : X.presentation.depth n = D.inner (Y.seq n) :=
    (Y.depth_eq n).trans hd
  have hscale : X.scale n = scale (Y.seq n) := rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa only [R,subsequence,Function.comp_def,hdepth,hclock,hscale,scale] using hw
  · change Y.presentation.metric n = rescaledMetricFamily
      (P.metric (α (index (Y.seq n) (D.inner (Y.seq n))))) ((scale (Y.seq n) : ℝ) ^ 2)
      (sq_scale_pos (c := scale (Y.seq n))) b
    simpa only [R,subsequence,hclock,scale] using (Y.metric_eq n).trans hm
  · exact (Y.pole_eq n).trans hp

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
