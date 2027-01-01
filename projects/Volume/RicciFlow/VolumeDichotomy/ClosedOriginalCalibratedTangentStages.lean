/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalFullRowNashLimits
import RicciFlow.VolumeDichotomy.ClosedTangentEntropyOriginalClock
import RicciFlow.VolumeDichotomy.ClosedTangentPoleEntropyExistence
import RicciFlow.VolumeDichotomy.ClosedOriginalTangentScalarBracketIdentification

/-! # The original closed presentations at all entropy-calibrated tangent scales -/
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

/-- The actual closed flow at every chosen tangent scale, before any scale's
regular chart atlas or comparison tests are chosen. -/
structure OriginalCalibratedTangentStages (full : Q.times = Iic h)
    {b : ℝ} (hb : b < h) (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩)
    (budget : ℝ) (ε : ℕ → ℝ) (poles : ℕ → N) (W : ℝ) where
  exponent : ℕ → ℕ
  growing : StrictMono exponent
  row : ℕ → ℕ → ℕ
  strict : ∀ k, StrictMono (row k)
  stage : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) (-budget)
    (closedTangentSourcePair (closedLimitInteriorPast Q full hb) z ((2 : ℝ≥0)^exponent k))
  similar : ∀ k, ∀ᶠ i in atTop, (stage k).rowAlmostSelfsimilar i 0 ((stage k).pole i) (ε k) 1
  anchor : ℕ → ℝ
  atScale : ∀ k, Tendsto (stage k).unitNashAnchor atTop (𝓝 (anchor k))
  zeroAge : Tendsto anchor atTop (𝓝 W)
  physical : ∀ k i,
    MapsTo (fun t : ℝ => b + t / (((2 : ℝ≥0)^exponent k : ℝ≥0) : ℝ)^2)
      (closedPoleSlab ((stage k).depth i) 0 (le_refl 0)).carrier
      (closedPoleSlab (P.depth (row k i)) h hh).carrier ∧
    (stage k).metric i = rescaledMetricFamily (P.metric (row k i))
      ((((2 : ℝ≥0)^exponent k : ℝ≥0) : ℝ)^2) (sq_scale_pos (c := (2 : ℝ≥0)^exponent k)) b ∧
    (stage k).pole i = poles (row k i)

/-- The convergent original pole rows supply the closed presentation at each
scale. The entropy budget precedes the tolerance sequence; the presentations
precede all chart tests. The limiting entropy is the original pole's value. -/
theorem exists_original_calibrated_tangent_stages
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
        Nonempty (P.OriginalCalibratedTangentStages full hb z budget ε
          (fun i => (xs (some i)).val)
          (⨆ r, ambientPointedNashBefore Q full ⟨⟨B,times none⟩,xs none⟩ r)) := by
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
  intro ε hε _hzero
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
  have natScale : Tendsto (fun k => (scale k : ℝ)) atTop atTop := by
    simpa only [scale,Function.comp_def,NNReal.coe_pow,NNReal.coe_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).comp he.tendsto_atTop
  have clockLimit : Tendsto age atTop atTop :=
    tangent_unit_clock_tendsto_zero_age (fun k => (scale k : ℝ))
      (fun k => NNReal.coe_pos.mpr (NeZero.pos _)) natScale
  have goalEntropy := (P.original_ambient_nash_has_zero_age_limit dim full hterminal conc
    h17 hthree orig hB).2.2.2
  refine ⟨{
    exponent := e, growing := he, row := fun k j => α (index k j),
    strict := fun k => hα.comp (hindex k), stage := T, similar := hS, anchor := fun k => A (age k),
    atScale := fixed, zeroAge := goalEntropy.comp clockLimit, physical := ?_ }⟩
  intro k j
  obtain ⟨clock, depth, metric, pole⟩ := hrows k j
  have window : MapsTo (fun t : ℝ => (B : ℝ) + t / (scale k : ℝ)^2)
      (closedPoleSlab ((T k).depth j) 0 (le_refl 0)).carrier
      (closedPoleSlab (P.depth (α (index k j))) h hh).carrier := by
    change MapsTo _ (closedPoleSlab ((S k).depth j) 0 (le_refl 0)).carrier _
    rwa [depth]
  refine ⟨?_, ?_, pole⟩
  · exact (congrArg (fun a : ℝ => MapsTo (fun t : ℝ => a + t / (scale k : ℝ)^2)
      (closedPoleSlab ((T k).depth j) 0 (le_refl 0)).carrier
      (closedPoleSlab (P.depth (α (index k j))) h hh).carrier) hclock).mp window
  · exact metric.trans (congrArg (rescaledMetricFamily (P.metric (α (index k j)))
      ((scale k : ℝ)^2) (sq_scale_pos (c := scale k))) hclock)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
