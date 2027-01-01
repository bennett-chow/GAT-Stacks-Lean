/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentPoleEntropyScales
import RicciFlow.VolumeDichotomy.ClosedTangentPoleEntropyPresentation
import RicciFlow.VolumeDichotomy.ClosedTangentOriginalRowPresentation
import RicciFlow.VolumeDichotomy.ClosedOriginalPointNashUniform

/-! # A selected tangent from the original moving-point entropy floor

The source entropy hypothesis is needed only on the actual convergent
original poles and at ages at most one quarter. The physical producer of
this floor uses the original presentation's unit entropy anchor. All-poles
entropy for either the source or the selected presentation is not inferred.
-/
noncomputable section
open Set Filter DifferentialGeometry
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

/-- The single small-age floor on the given common poles works at every
chosen good dyadic scale, with exact original rows and a unit-pole floor. -/
theorem exists_half_dyadic_selfsimilar_original_rows_of_pole_entropy
    (b : Q.times) (z : Q.flow.Slice b) (hb : (b : ℝ) < h)
    (hmem : ∀ i, (b : ℝ) ∈ (closedPoleSlab (P.depth i) h hh).carrier)
    (x : ∀ i, (P.poleRows (some i)).flow.Slice ⟨b, hmem i⟩) {Y : ℝ}
    (hN : ∀ᶠ i in atTop, ∀ ρ ∈ Ioc (0 : ℝ) (1 / 2),
      -Y ≤ pointedNashEntropy (P.metric i)
        (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
          (P.ricciFlow i).locallySmooth) ((b : ℝ) - ρ ^ 2) b (x i).val)
    (hcomp : ∀ (c : ℝ≥0) [NeZero c],
      let X := fun i => (P.poleRows (some i)).flow.rescaledPointedPair
        ⟨b, hmem i⟩ (x i) c
      let T := normalizedPastPair Q b z c
      ∃ C : Correspondence.{u, u} (fun o => (varyingFamily X T o).flow) (Iic 0),
        ConvergesWithinOnCompacts (varyingFamily X T) C ∅)
    (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ ∃ index : ℕ → ℕ → ℕ,
      (∀ k, StrictMono (index k)) ∧
      ∃ S : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N)
          (le_refl 0) (-Y) (normalizedPastPair Q b z ((2 : ℝ≥0) ^ e k)),
        (∀ k, ∀ᶠ j in atTop,
          (S k).rowAlmostSelfsimilar j 0 ((S k).pole j) (ε k) 1) ∧
        ∀ k j, MapsTo (fun t : ℝ => (b : ℝ) + t / (((2 : ℝ≥0) ^ e k : ℝ≥0) : ℝ) ^ 2)
            (closedPoleSlab j 0 (le_refl 0)).carrier
            (closedPoleSlab (P.depth (index k j)) h hh).carrier ∧ (S k).depth j = j ∧
          (S k).metric j = rescaledMetricFamily (P.metric (index k j))
            ((((2 : ℝ≥0) ^ e k : ℝ≥0) : ℝ) ^ 2)
            (sq_scale_pos (c := (2 : ℝ≥0) ^ e k)) b ∧
          (S k).pole j = (x (index k j)).val := by
  classical
  have hanch : ∀ᶠ i in atTop, -Y ≤ pointedNashEntropy (P.metric i)
      (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
        (P.ricciFlow i).locallySmooth) ((b : ℝ) - (1 / 2 : ℝ) ^ 2) b (x i).val := by
    filter_upwards [hN] with i hi
    exact hi (1 / 2) (by constructor <;> norm_num)
  obtain ⟨e, he, row, hrow, good⟩ := P.exists_selfsimilar_scale_rows_at_base_radius
    hb.le (by norm_num : (0 : ℝ) < 1 / 2) (fun i => (x i).val) hanch
    (σ := 1 / 2) (by constructor <;> norm_num) hε
  have packages (k : ℕ) :
      ∃ S : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) (-Y)
          (normalizedPastPair Q b z ((2 : ℝ≥0) ^ (e k + 1))),
        ∃ index : ℕ → ℕ, StrictMono index ∧
        (∀ j, MapsTo
            (fun t : ℝ => (b : ℝ) + t / (((2 : ℝ≥0) ^ (e k + 1) : ℝ≥0) : ℝ) ^ 2)
            (closedPoleSlab j 0 (le_refl 0)).carrier
            (closedPoleSlab (P.depth (index j)) h hh).carrier ∧ S.depth j = j ∧
          S.metric j = rescaledMetricFamily (P.metric (index j))
            ((((2 : ℝ≥0) ^ (e k + 1) : ℝ≥0) : ℝ) ^ 2)
            (sq_scale_pos (c := (2 : ℝ≥0) ^ (e k + 1))) b ∧
          S.pole j = (x (index j)).val) ∧
        ∀ᶠ j in atTop, S.rowAlmostSelfsimilar j 0 (S.pole j) (ε k) 1 := by
    let c : ℝ≥0 := (2 : ℝ≥0) ^ (e k + 1)
    let R := P.subsequence (row k) (hrow k).tendsto_atTop
    have hr : (1 / 2 : ℝ) ^ e k * (1 / 2) = (c : ℝ)⁻¹ := by
      dsimp only [c]
      rw [NNReal.coe_pow, NNReal.coe_ofNat, ← inv_pow, ← pow_succ]
      norm_num
    have hsmall : (c : ℝ)⁻¹ ∈ Ioc (0 : ℝ) (1 / 2) := by
      rw [← hr]
      constructor
      · positivity
      · have hp : (1 / 2 : ℝ) ^ e k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
    have hfloor : ∀ᶠ i in atTop, -Y ≤ pointedNashEntropy (P.metric i)
        (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
          (P.ricciFlow i).locallySmooth) ((b : ℝ) - 1 / (c : ℝ) ^ 2) b (x i).val := by
      filter_upwards [hN] with i hi
      simpa only [one_div, inv_pow] using hi (c : ℝ)⁻¹ hsmall
    have hs : ∀ᶠ i in atTop,
        R.rowAlmostSelfsimilar i b (x (row k i)).val (ε k) (c : ℝ)⁻¹ := by
      apply Eventually.of_forall
      intro i
      simpa only [R, subsequence, rowAlmostSelfsimilar, ← hr] using good k i
    obtain ⟨C, hC⟩ := hcomp c
    obtain ⟨S, σ, hσ, hrows, hgood⟩ :=
      exists_rebased_selfsimilar_closed_presentation_of_pole_entropy_with_original_rows
        R hb (fun i => hmem (row k i)) (fun i => x (row k i)) c
        ((hrow k).tendsto_atTop.eventually hfloor) hs (normalizedPastPair Q b z c)
        (varyingReindex C (row k)) (hC.varyingSubsequence (hrow k).tendsto_atTop)
    exact ⟨S, row k ∘ σ, (hrow k).comp hσ, hrows, hgood⟩
  choose S index hindex rows hgood using packages
  exact ⟨fun k => e k + 1, fun _ _ hij => Nat.add_lt_add_right (he hij) 1,
    index, hindex, S, hgood, rows⟩

/-- From the original unit-entropy presentation and actual common poles,
construct one good tangent with literal original rows. Its chosen-pole floor
is selected before every tolerance schedule, without an all-poles premise. -/
theorem exists_presented_tangent_of_pole_entropy_on_admitted_source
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
  have comp' (c : ℝ≥0) [NeZero c] := (comp c).imp (fun _ H => H.2.2)
  obtain ⟨e, he, index, hindex, S, hS, hrows⟩ :=
    P.exists_half_dyadic_selfsimilar_original_rows_of_pole_entropy B z hB hmemB
      (fun i => xs (some i)) hfloor comp' ε hε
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
    IsAlmostSelfsimilar
      ({ base.metric := g } : DifferentialGeometry.PDE.RicciFlow.SolutionOn
        (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab d 0 (le_refl 0)))
      (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth) 0 (ε k) 1 p
  have htest (k : ℕ) : ∀ᶠ i in atTop, test k ((T k).depth i) ((T k).metric i)
      ((T k).ricciFlow i) ((T k).pole i) := by
    filter_upwards [hS k] with i hs
    exact hs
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
    hzero.comp Y.strict.tendsto_atTop, hindices, (fun n => hy n), ?_⟩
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


/-- The original unit entropy anchor suffices for one selected good tangent.
The source tail, common original poles and their positive entropy budget are
chosen before every tolerance schedule. All original rows and clocks remain
literal, and the selected scales are explicitly divergent. -/
theorem exists_presented_tangent_with_original_rows_of_unit_entropy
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
    R.exists_presented_tangent_of_pole_entropy_on_admitted_source
      hH full hterminal hb z hmem
  refine ⟨xs, hxs, hpoint, budget, hbudget, ?_⟩
  intro ε hε hzero
  obtain ⟨X, κ, index, hκ, hεzero, hindex, hASS, hrows⟩ :=
    applyTolerance ε hε hzero
  exact ⟨X, κ, index, hκ, hεzero, hindex, hs.comp hindex, hASS, hrows⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
