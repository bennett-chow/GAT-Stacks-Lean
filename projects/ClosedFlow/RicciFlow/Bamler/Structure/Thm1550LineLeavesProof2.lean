/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineLeavesProof1
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable

/-! # Theorem 15.50 (v) line leaves: lag measurability over one regular chart

Bamler III, arXiv:2009.03243v2, proof of Theorem 15.50 (v), TeX lines 5398–5430. This file
proves `Elc1550LagMeasurableStatement` (`Thm1550LineLeavesProof1.lean`) over one named child,
`Elc1550ChartPieceMeasurableStatement`: the slice integral restricted to a Borel piece of
space-time contained in one regular chart image is a.e. strongly measurable in the lag.

* `elc1550L2_exists_partition`: the regular part before `T ∈ I` is the disjoint union of
  countably many Borel pieces, each empty or inside one chart image
  `φ(M' × {s ∈ openTimes φ | s < T})` (`ℛ` is second countable,
  `secondCountableTopology_regularPart_of_ordConnected`; `disjointed`).
* `elc1550L2_hasSum`: on each slice, the truncated slice integral is the sum of the piece
  integrals (`hasSum_integral_iUnion`; the integrand is bounded by `elc1550A_integrand_abs_le`).
* `elc1550LagMeasurable_of_chartPiece`: the partial sums converge pointwise on `(τ/2, τ]`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Function
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The image `φ(M' × {s ∈ openTimes φ | s < T})` of a regular chart before time `T`. -/
def elc1550L2ChartImage {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart) (T : ℝ) :
    Set F.SpaceTime :=
  φ.toSpaceTime '' {q | (q.2 : ℝ) ∈ φ.openTimes ∧ (q.2 : ℝ) < T}

/-- **The truncated slice integral over a piece `A` of space-time**: as `elc1550TruncSlice`,
integrating over `{y | (𝔱(z) - σ, y) ∈ A}` instead of the regular slice. -/
def elc1550L2Piece {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ) (w : F.SpaceTime → ℝ)
    (δ : ℝ) (z : F.SpaceTime) (A : Set F.SpaceTime) (σ : ℝ) : ℝ :=
  open scoped Classical in
  if h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I then
    ∫ y in {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A},
        (-Real.log (F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) -
            (n : ℝ) / 2 * Real.log (4 * Real.pi * σ)) *
          elc1550LevelCut δ
            ((4 * Real.pi * σ) ^ ((n : ℝ) / 2) * F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) *
          w ⟨⟨_, h.2⟩, y⟩
      ∂F.kernel ⟨_, h.2⟩ z.time (show (z.time : ℝ) - σ ≤ z.time from sub_le_self _ h.1.le)
        z.point
  else 0

/-- **Child (Tonelli in one regular chart).** With the data of `Elc1550LagMeasurableStatement`,
for a regular chart `φ` and a Borel set `A ⊆ φ(M' × {s ∈ openTimes φ | s < 𝔱(z)})`, the piece
integral `σ ↦ elc1550L2Piece F n w δ z A σ` is a.e. strongly measurable on `(τ/2, τ]`.

*Why true.* Write `s = 𝔱(z) - σ`. The slice map `φ_s` is a measurable embedding
(`RegularChart.measurableEmbedding_slice`) and `φ_s^* ν_{z;s} = K(z; φ(·, s)) dg'_s`
(`comap_kernel_eq_withDensity_regularPartHeatKernel`), so the piece integral is
`∫_{M'} 1_A(φ(p, s)) G(σ, K) w K(z; φ(p, s)) dg'_s(p)`. With a fixed reference metric `q`,
`dg'_s = ρ(s, ·) dq` (`riemannianVolumeMeasure_eq_withDensity`), `ρ` jointly continuous on the
open time set (the chart metrics form a smooth Ricci flow), `K` jointly continuous there
(`contMDiffOn_regularPartHeatKernel`), `w` chart-continuous, and `(p, s) ↦ 1_A(φ(p, s))` Borel
(`φ` continuous, `A` Borel, `M'` second countable). The integrand is jointly measurable and
`|G w| ≤ elc1550ABound` with `∫ K ρ dq ≤ 1`, so `s ↦ ∫ … dq` is measurable
(`StronglyMeasurable.integral_prod_right`). -/
def Elc1550ChartPieceMeasurableStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → I.Nontrivial →
    (∀ t ∈ I, ∃ s ∈ I, s < t) →
    ∀ (n : ℕ) (w : F.SpaceTime → ℝ), (∀ y, |w y| ≤ 1) →
    (∀ s : I, Measurable (fun y : F.Slice s => w ⟨s, y⟩)) →
    ∀ z : F.SpaceTime, Elc1550ChartContinuousBefore F z.time w →
    ∀ δ : ℝ, 0 < δ → ∀ τ Kmax : ℝ, 0 < τ →
      (∀ y : F.SpaceTime, y ∈ F.regularPart → (z.time : ℝ) - τ ≤ y.time →
        (y.time : ℝ) ≤ (z.time : ℝ) - τ / 2 → F.regularPartHeatKernel z y ≤ Kmax) →
      ∀ (φ : F.RegularChart) (A : Set F.SpaceTime), MeasurableSet[borel F.SpaceTime] A →
        A ⊆ elc1550L2ChartImage φ z.time →
        AEStronglyMeasurable (fun σ => elc1550L2Piece F n w δ z A σ)
          (volume.restrict (Ioc (τ / 2) τ))

/-! ## The countable chart partition -/

theorem elc1550L2_isOpen_chartImage {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) {T : ℝ} (hT : T ∈ I) :
    IsOpen (elc1550L2ChartImage φ T) := by
  refine φ.isOpenEmbedding_toSpaceTime.isOpenMap _ ?_
  have hO := isOpen_openTimes_inter_Iio hI hIl φ T hT
  exact hO.preimage (continuous_subtype_val.comp continuous_snd)

theorem elc1550L2_chartImage_subset {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart)
    (T : ℝ) : elc1550L2ChartImage φ T ⊆ {y | y ∈ F.regularPart ∧ (y.time : ℝ) < T} := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨⟨φ, hq.1.2, q, rfl⟩, hq.2⟩

theorem elc1550L2_mem_chartImage {I : Set ℝ} {F : MetricFlow.{u} I} {T : ℝ} {y : F.SpaceTime}
    (hy : y ∈ F.regularPart) (hyT : (y.time : ℝ) < T) :
    ∃ φ : F.RegularChart, y ∈ elc1550L2ChartImage φ T := by
  obtain ⟨φ, hφ, q, rfl⟩ := hy
  exact ⟨φ, q, ⟨⟨q.2.2, hφ⟩, hyT⟩, rfl⟩

/-- **A countable Borel partition of `ℛ` before `T` subordinate to regular charts.** -/
theorem elc1550L2_exists_partition {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected)
    (hIn : I.Nontrivial) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {T : ℝ} (hT : T ∈ I) :
    ∃ A : ℕ → Set F.SpaceTime, (∀ j, MeasurableSet[borel F.SpaceTime] (A j)) ∧
      Pairwise (Disjoint on A) ∧
      (∀ j, A j = ∅ ∨ ∃ φ : F.RegularChart, A j ⊆ elc1550L2ChartImage φ T) ∧
      ⋃ j, A j = {y | y ∈ F.regularPart ∧ (y.time : ℝ) < T} := by
  let mST : MeasurableSpace F.SpaceTime := borel F.SpaceTime
  have bST : BorelSpace F.SpaceTime := ⟨rfl⟩
  have scR : SecondCountableTopology F.regularPart :=
    secondCountableTopology_regularPart_of_ordConnected hI hIn
  obtain ⟨S, hS, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun φ : F.RegularChart => (Subtype.val : F.regularPart → F.SpaceTime) ⁻¹'
      elc1550L2ChartImage φ T)
    (fun φ => (elc1550L2_isOpen_chartImage hI hIl φ hT).preimage continuous_subtype_val)
  -- every point of `ℛ` before `T` lies in a chart of `S`
  have hcov : ∀ y : F.SpaceTime, y ∈ F.regularPart → (y.time : ℝ) < T →
      ∃ φ ∈ S, y ∈ elc1550L2ChartImage φ T := by
    intro y hy hyT
    obtain ⟨φ, hφ⟩ := elc1550L2_mem_chartImage hy hyT
    have hmem : (⟨y, hy⟩ : F.regularPart) ∈ ⋃ φ, (Subtype.val : F.regularPart → F.SpaceTime) ⁻¹'
        elc1550L2ChartImage φ T := mem_iUnion.2 ⟨φ, hφ⟩
    rw [← hSU] at hmem
    obtain ⟨φ', hφ'⟩ := mem_iUnion₂.1 hmem
    exact ⟨φ', hφ'.1, hφ'.2⟩
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · refine ⟨fun _ => ∅, fun _ => MeasurableSet.empty, fun _ _ _ => disjoint_bot_left,
      fun _ => Or.inl rfl, ?_⟩
    rw [iUnion_empty]
    refine (eq_empty_of_forall_notMem fun y hy => ?_).symm
    obtain ⟨φ, hφS, -⟩ := hcov y hy.1 hy.2
    rw [hS0] at hφS
    exact hφS
  obtain ⟨f, hf⟩ := hS.exists_eq_range hSne
  set U : ℕ → Set F.SpaceTime := fun j => elc1550L2ChartImage (f j) T with hUdef
  refine ⟨disjointed U, fun j => MeasurableSet.disjointed (fun i =>
      (elc1550L2_isOpen_chartImage hI hIl (f i) hT).measurableSet) j,
    disjoint_disjointed U, fun j => Or.inr ⟨f j, disjointed_le U j⟩, ?_⟩
  rw [iUnion_disjointed]
  refine Subset.antisymm (iUnion_subset fun j => elc1550L2_chartImage_subset (f j) T) ?_
  intro y hy
  obtain ⟨φ, hφS, hyφ⟩ := hcov y hy.1 hy.2
  rw [hf] at hφS
  obtain ⟨j, rfl⟩ := hφS
  exact mem_iUnion.2 ⟨j, hyφ⟩

/-! ## The slice integral is the sum of the piece integrals -/

/-- **On each slice, the truncated slice integral is the sum of the piece integrals** of a
countable Borel partition of `ℛ` before `𝔱(z)`. -/
theorem elc1550L2_hasSum {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (n : ℕ) (w : F.SpaceTime → ℝ) (hw : ∀ y, |w y| ≤ 1)
    (hwm : ∀ s : I, Measurable (fun y : F.Slice s => w ⟨s, y⟩)) (z : F.SpaceTime) {δ : ℝ}
    (hδ : 0 < δ) {τ Kmax : ℝ} (hτ : 0 < τ)
    (hK : ∀ y : F.SpaceTime, y ∈ F.regularPart → (z.time : ℝ) - τ ≤ y.time →
      (y.time : ℝ) ≤ (z.time : ℝ) - τ / 2 → F.regularPartHeatKernel z y ≤ Kmax)
    (A : ℕ → Set F.SpaceTime) (hAm : ∀ j, MeasurableSet[borel F.SpaceTime] (A j))
    (hAd : Pairwise (Disjoint on A))
    (hAU : ⋃ j, A j = {y | y ∈ F.regularPart ∧ (y.time : ℝ) < z.time})
    {σ : ℝ} (hσ : σ ∈ Icc (τ / 2) τ) :
    HasSum (fun j => elc1550L2Piece F n w δ z (A j) σ) (elc1550TruncSlice F n w δ z σ) := by
  let mST : MeasurableSpace F.SpaceTime := borel F.SpaceTime
  have bST : BorelSpace F.SpaceTime := ⟨rfl⟩
  unfold elc1550L2Piece elc1550TruncSlice
  split_ifs with h
  · have hsT : (z.time : ℝ) - σ < z.time := by linarith [h.1]
    have hacc : IsLeftAccumulationTime I (z.time - σ) :=
      isLeftAccumulationTime_of_leftOpen hI hIl h.2
    have hinc := F.continuous_sliceInclusion ⟨_, h.2⟩ hacc
    have hB : ∀ j, MeasurableSet {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A j} :=
      fun j => hinc.measurable (hAm j)
    have hBd : Pairwise (Disjoint on fun j =>
        {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A j}) :=
      fun i j hij => (hAd hij).preimage _
    have hU : regularSlice F ⟨_, h.2⟩ =
        ⋃ j, {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A j} := by
      ext y
      change _ ∈ F.regularPart ↔ y ∈ ⋃ j, _
      rw [mem_iUnion]
      change _ ↔ ∃ j, (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A j
      rw [← mem_iUnion, hAU]
      exact ⟨fun hy => ⟨hy, hsT⟩, fun hy => hy.1⟩
    rw [hU]
    refine hasSum_integral_iUnion hB hBd ?_
    rw [← hU]
    have hKm := elc1550F_measurable_regularPartHeatKernel hI hIl z ⟨_, h.2⟩ hsT
    have hψc : Continuous (fun a => elc1550LevelCut δ a) :=
      Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const δ)
    have hfm : Measurable (fun y : F.Slice ⟨_, h.2⟩ =>
        (-Real.log (F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) -
            (n : ℝ) / 2 * Real.log (4 * Real.pi * σ)) *
          elc1550LevelCut δ
            ((4 * Real.pi * σ) ^ ((n : ℝ) / 2) * F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) *
          w ⟨⟨_, h.2⟩, y⟩) :=
      ((hKm.log.neg.sub measurable_const).mul
        (hψc.measurable.comp (measurable_const.mul hKm))).mul (hwm ⟨_, h.2⟩)
    refine Integrable.of_bound hfm.aestronglyMeasurable (elc1550ABound n δ τ Kmax)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    refine elc1550A_integrand_abs_le hδ hτ hσ (hw _) fun hpos => ?_
    by_contra hcon
    have hmem : (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ F.regularPart ∧
        ((⟨⟨_, h.2⟩, y⟩ : F.SpaceTime).time : ℝ) < z.time := by
      by_contra hn
      rw [regularPartHeatKernel_of_not_mem hn] at hpos
      exact lt_irrefl _ hpos
    exact hcon (hK _ hmem.1 (by change (z.time : ℝ) - τ ≤ (z.time : ℝ) - σ; linarith [hσ.2])
      (by change (z.time : ℝ) - σ ≤ (z.time : ℝ) - τ / 2; linarith [hσ.1]))
  · exact hasSum_zero

/-! ## The proof -/

/-- **`Elc1550LagMeasurableStatement` over the one-chart piece child.** -/
theorem elc1550LagMeasurable_of_chartPiece (hP : Elc1550ChartPieceMeasurableStatement.{u}) :
    Elc1550LagMeasurableStatement.{u} := by
  intro I F hI hIn hIl n w hw hwm z hwc δ hδ τ Kmax hτ hK
  obtain ⟨A, hAm, hAd, hAc, hAU⟩ := elc1550L2_exists_partition (F := F) hI hIn hIl z.time.2
  have hpiece : ∀ j, AEStronglyMeasurable (fun σ => elc1550L2Piece F n w δ z (A j) σ)
      (volume.restrict (Ioc (τ / 2) τ)) := by
    intro j
    rcases hAc j with h0 | ⟨φ, hφ⟩
    · have hz : (fun σ => elc1550L2Piece F n w δ z (A j) σ) = fun _ => 0 := by
        funext σ
        unfold elc1550L2Piece
        split_ifs with h
        · rw [h0]
          simp
        · rfl
      rw [hz]
      exact aestronglyMeasurable_const
    · exact hP F hI hIn hIl n w hw hwm z hwc δ hδ τ Kmax hτ hK φ (A j) (hAm j) hφ
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N σ => ∑ j ∈ Finset.range N, elc1550L2Piece F n w δ z (A j) σ)
    (fun N => (Finset.range N).aestronglyMeasurable_fun_sum fun j _ => hpiece j) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun σ hσ => (elc1550L2_hasSum F hI hIl n w hw hwm z hδ hτ hK A
    hAm hAd hAU ⟨hσ.1.le, hσ.2⟩).tendsto_sum_nat

/-! ## The two lag-measurability leaves over the one-chart child -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Thm1550LineTruncSliceMeasurableStatement` over the one-chart piece child.** -/
theorem thm1550LineTruncSliceMeasurable_of_chartPiece
    (hP : Elc1550ChartPieceMeasurableStatement.{u}) (k : ℕ) :
    Thm1550LineTruncSliceMeasurableStatement.{u} E k :=
  thm1550LineTruncSliceMeasurable_of_lag (elc1550LagMeasurable_of_chartPiece hP) k

/-- **`Thm1550LineDeltaSliceMeasurableStatement` over the one-chart piece child.** -/
theorem thm1550LineDeltaSliceMeasurable_of_chartPiece
    (hP : Elc1550ChartPieceMeasurableStatement.{u}) (k : ℕ) :
    Thm1550LineDeltaSliceMeasurableStatement.{u} E k :=
  thm1550LineDeltaSliceMeasurable_of_lag (elc1550LagMeasurable_of_chartPiece hP) k

end RicciFlow.Bamler.Structure
