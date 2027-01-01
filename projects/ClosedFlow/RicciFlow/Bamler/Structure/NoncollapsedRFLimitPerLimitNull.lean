/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSubseqSmooth
import RicciFlow.Bamler.Structure.LimitNashKernelFloor
import RicciFlow.Bamler.Structure.LimitNashLocalGaussian

/-! # Per-limit null conditions: `ℛ*(κ) ⊆ ℛ*` without the global null statement

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`. The closure
`noncollapsedRFLimitSubseqSmoothSubset_of_children` (`NoncollapsedRFLimitSubseqSmooth.lean`)
takes `LimitNashSmallScaleRegularStatement`, which was closed over the GLOBAL
`Box210NullEveryStatement`; that statement is in turn closed over
`NoncollapsedRFLimitSubseqSmoothSubsetStatement`, a loop at the level of `Prop`s.

This file cuts the loop with per-limit forms.

* `NoncollapsedRFLimitNullAt L`: `ν_{x;s}(𝒮*(L)_s) = 0` for this one limit `L`, the binders of
  `Box210NullEveryStatement` after `L`.
* `LimitNashKernelFloorAtStatement`, `LimitNashLocalGaussianAtStatement`,
  `LimitNashSmallScaleRegularAtStatement`: the Nash children for one `L`, given its own null
  condition (the floor) or its own chart dimension (the Gaussian). The glue proofs are those of
  `LimitNashKernelFloor.lean`, `LimitNashLocalGaussian.lean`, `LimitNashSmallScale.lean`, with
  the null condition used only at the same `L`.
* `NoncollapsedRFLimitSubseqStarCoverUnifStatement`: one subsequence `κ` (`Lem_tdrrm`) with a
  `Δ = 3` cover of `𝒮*(κ)` at EVERY time; with the pole mass it gives
  `NoncollapsedRFLimitNullAt (L.subseq κ hκ)` (`exists_nullAt_subseq`).
* `noncollapsedRFLimitSubseqSmoothSubset_of_perLimit`: `ℛ*(κ) ⊆ ℛ*`, where every Nash input is
  applied to a subsequence limit `L''` with the null condition of `L''` itself.

`Box210NullEveryStatement`, `NoncollapsedRFLimitStarCoverStatement`,
`NoncollapsedRFLimitSubseqSmoothSubsetStatement`, box #6 and the Nash/radius transfers are not
used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-! ## The per-limit null condition and chart dimension -/

/-- **The null condition of one limit** (l.608 for `𝒮* = 𝒳 ∖ ℛ*(L)`): for every point `x` at a
limit time `t` and every limit time `s < t`, `ν_{x;s}(𝒮*_s) = 0`. The conclusion of
`Box210NullEveryStatement` for this `L`, with the same binders. -/
def NoncollapsedRFLimitNullAt {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) : Prop :=
  ∀ (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (t : L.limit.times) (x : L.flow.Slice t) (s : ℝ) (hs : s ∈ L.limit.times)
    (hst : s < (t : ℝ)),
    L.flow.kernel ⟨s, hs⟩ t hst.le x
      {y | (⟨⟨s, hs⟩, y⟩ : L.flow.SpaceTime) ∉
        smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0

/-- **Every nonempty regular chart of the limit is `n`-dimensional.** -/
def NoncollapsedRFLimitRegularDim {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) : Prop :=
  ∀ (φ : L.flow.RegularChart) (_ : φ.Carrier × φ.times), φ.dim = n

/-- **Child: the regular charts of a limit with its null condition are `n`-dimensional**
(Bamler III, Subsection 15.1, l.4552–4561). `RegularChart.dim` is a free field, so this is a
genuine input.

*Why true.* Points of `ℛ*(L)` carry charts obtained from the `n`-dimensional rows through the
maps `ψ_i` (l.4552–4561). Let `φ` be a nonempty regular chart and `s` one of its times; take a
limit time `t > s` (the limit times are left-open, `(-T_∞, 0)`) and `x ∈ 𝒳_t`. The image of the
chart slice at `s` is open in `ℛ_s` and nonempty, so it has positive `ν_{x;s}`-mass (the kernel
density is positive on `ℛ_s`); with `ν_{x;s}(𝒮*_s) = 0` it meets `ℛ*_s`. On the overlap with an
`ℛ*` chart the dimensions agree (`RegularChart.dim_eq_of_mem_sliceBall`, `SliceBallDimension`). -/
def NoncollapsedRFLimitRegularDimensionAtStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    NoncollapsedRFLimitNullAt L → NoncollapsedRFLimitRegularDim L

/-! ## The per-limit Nash children -/

/-- **The kernel floor for one limit, given its null condition** (the conclusion of
`LimitNashKernelFloorStatement` for `L`). -/
def LimitNashKernelFloorAtStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    NoncollapsedRFLimitNullAt L → ∀ (x : L.flow.SpaceTime), x ∈ L.flow.regularPart →
    ∃ C τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, ∀ hτ : 0 < τ, τ < τ₁ →
      ∀ hs : (x.time : ℝ) - τ ∈ L.limit.times,
        IntegrableOn (nashPotential L.flow n x τ hs) (regularSlice L.flow ⟨_, hs⟩)
          (nashMeasure L.flow x τ hτ.le hs) ∧
        ∀ᵐ y ∂(nashMeasure L.flow x τ hτ.le hs).restrict (regularSlice L.flow ⟨_, hs⟩),
          -C ≤ nashPotential L.flow n x τ hs y

/-- **Child: the centre-ball Gaussian integral for one limit with `n`-dimensional charts**
(`LimitNashCenterBallGaussianStatement` with the hypothesis `NoncollapsedRFLimitRegularDim L`).

*Why true.* As for `LimitNashCenterBallGaussianStatement` (Bamler III l.5317–5325): the chart at
`x` is `n`-dimensional by the hypothesis, so the rescaled flow converges to flat `ℝⁿ × ℝ_-`,
the rescaled kernel to the `n`-dimensional Gaussian, and `∫_{B(c,√Λ)} |y|²/4 dΓ → n/2`. Without
the dimension hypothesis the limit would be `m/2` for an `m`-dimensional chart. -/
def LimitNashCenterBallGaussianAtStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    NoncollapsedRFLimitRegularDim L → ∀ (x : L.flow.SpaceTime), x ∈ L.flow.regularPart →
    ∀ η : ℝ, 0 < η → ∃ Λ₀ : ℝ, ∀ Λ : ℝ, Λ₀ ≤ Λ → ∃ τ₁ : ℝ, 0 < τ₁ ∧
      ∀ τ : ℝ, ∀ hτ : 0 < τ, τ < τ₁ → ∀ hs : (x.time : ℝ) - τ ∈ L.limit.times,
        ∀ z : L.flow.Slice ⟨_, hs⟩,
          L.flow.IsHCenter (bamlerHn n) ⟨_, hs⟩ x.time (sub_le_self _ hτ.le) x.point z →
          (n : ℝ) / 2 - η ≤ ∫ y in Metric.ball z (Real.sqrt (Λ * τ)),
            nashPotential L.flow n x τ hs y ∂nashMeasure L.flow x τ hτ.le hs

/-- **Local Gaussian asymptotics for one limit with `n`-dimensional charts.** -/
def LimitNashLocalGaussianAtStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    NoncollapsedRFLimitRegularDim L → ∀ (x : L.flow.SpaceTime), x ∈ L.flow.regularPart →
    ∀ η : ℝ, 0 < η → ∀ δ : ℝ, 0 < δ →
      ∃ τ : ℝ, ∃ hτ : 0 < τ, τ < δ ∧ ∃ hs : (x.time : ℝ) - τ ∈ L.limit.times,
        ∃ A : Set (L.flow.Slice ⟨_, hs⟩), A ⊆ regularSlice L.flow ⟨_, hs⟩ ∧ MeasurableSet A ∧
          (nashMeasure L.flow x τ hτ.le hs).real (regularSlice L.flow ⟨_, hs⟩ \ A) ≤ η ∧
          (n : ℝ) / 2 - η ≤ ∫ y in A, nashPotential L.flow n x τ hs y
            ∂nashMeasure L.flow x τ hτ.le hs

/-- **Small-scale Nash entropy for one limit, given its null condition** (the conclusion of
`LimitNashSmallScaleRegularStatement` for `L`). -/
def LimitNashSmallScaleRegularAtStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    NoncollapsedRFLimitNullAt L → ∀ (x : L.flow.SpaceTime), x ∈ L.flow.regularPart →
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ τ : ℝ, 0 < τ ∧ τ < δ ∧ -ε ≤ L.nash x.time x.point τ

/-- **The per-limit kernel floor**, the glue of `limitNashKernelFloor_of_children` with the null
condition of `L` only. -/
theorem limitNashKernelFloorAt_of_children {n : ℕ} [NeZero n] (hset : Box210SettingStatement)
    (hfloor : LimitNashStarFloorStatement n) (hexp : LimitNashStarExpMomentStatement n) :
    LimitNashKernelFloorAtStatement n := by
  intro Y₀ τ₀ Tinf L hnull x hx
  have hS := hset L
  have hIn := L.pairFamily_nontrivial
  obtain ⟨C, τ₁, hτ₁, hC⟩ := hfloor L hS hIn x hx
  obtain ⟨τ₂, hτ₂, hE⟩ := hexp L hS hIn x hx
  refine ⟨C, min τ₁ τ₂, lt_min hτ₁ hτ₂, fun τ hτ hτlt hs => ?_⟩
  set μ := nashMeasure L.flow x τ hτ.le hs with hμ
  set S : Set (L.flow.Slice ⟨_, hs⟩) := {y | (⟨⟨_, hs⟩, y⟩ : L.flow.SpaceTime) ∈
    smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} with hSdef
  set f := nashPotential L.flow n x τ hs with hf
  have hnullS : μ {y | y ∉ S} = 0 :=
    hnull hS hIn x.time x.point _ hs (sub_lt_self _ hτ)
  have haeS : ∀ᵐ y ∂μ, y ∈ S := by
    rw [ae_iff]
    exact hnullS
  have hfl : ∀ᵐ y ∂μ, -C ≤ f y :=
    haeS.mono fun y hy => hC τ hτ (hτlt.trans_le (min_le_left _ _)) hs y hy
  have hSuniv : S =ᵐ[μ] (univ : Set (L.flow.Slice ⟨_, hs⟩)) :=
    haeS.mono fun y hy => propext ⟨fun _ => trivial, fun _ => hy⟩
  have hg : Integrable (fun y => Real.exp (f y / 2)) μ := by
    have h := hE τ hτ (hτlt.trans_le (min_le_right _ _)) hs
    rw [IntegrableOn, Measure.restrict_congr_set hSuniv, Measure.restrict_univ] at h
    exact h
  have hgR := hg.integrableOn (s := regularSlice L.flow ⟨_, hs⟩)
  refine ⟨?_, ae_restrict_of_ae hfl⟩
  have hmeas : AEStronglyMeasurable f (μ.restrict (regularSlice L.flow ⟨_, hs⟩)) := by
    have h := ((hgR.aemeasurable.log).const_mul 2).aestronglyMeasurable
    refine h.congr (Eventually.of_forall fun y => ?_)
    simp only [Real.log_exp]
    ring
  refine Integrable.mono' ((integrable_const |C|).add (hgR.const_mul 2)) hmeas ?_
  filter_upwards [ae_restrict_of_ae hfl] with y hy
  rw [Real.norm_eq_abs]
  exact abs_le_abs_add_two_mul_exp_half hy

/-- **The per-limit local Gaussian asymptotics**, the glue of `limitNashLocalGaussian_of_child`
with the chart dimension of `L` only. -/
theorem limitNashLocalGaussianAt_of_child {n : ℕ} [NeZero n]
    (hball : LimitNashCenterBallGaussianAtStatement n) : LimitNashLocalGaussianAtStatement n := by
  intro Y₀ τ₀ Tinf L hdim x hx η hη δ hδ
  have hIl : ∀ t ∈ L.limit.times, ∃ s ∈ L.limit.times, s < t := by
    rw [L.times_eq]
    exact limitTimes_leftOpen Tinf
  have hH : 0 < bamlerHn n := by
    change (0 : ℝ) < ((n - 1 : ℕ) : ℝ) * Real.pi ^ 2 / 2 + 4
    positivity
  obtain ⟨Λ₀, hΛ₀⟩ := hball L hdim x hx η hη
  set Λ : ℝ := max Λ₀ ((bamlerHn n : ℝ) / η) with hΛdef
  have hΛH : (bamlerHn n : ℝ) / η ≤ Λ := le_max_right _ _
  have hΛ0 : 0 ≤ Λ := (div_pos (show (0 : ℝ) < bamlerHn n from hH) hη).le.trans hΛH
  obtain ⟨τ₁, hτ₁, hint⟩ := hΛ₀ Λ (le_max_left _ _)
  obtain ⟨τ₂, hτ₂, hsub⟩ := ball_subset_regularSlice_of_isHCenter L.flow L.ordConnected hIl
    (H := bamlerHn n) x hx hΛ0
  obtain ⟨s₀, hs₀, hs₀t⟩ := hIl _ x.time.2
  set τ : ℝ := min (min δ τ₁) (min τ₂ ((x.time : ℝ) - s₀)) / 2 with hτdef
  have hm : 0 < min (min δ τ₁) (min τ₂ ((x.time : ℝ) - s₀)) :=
    lt_min (lt_min hδ hτ₁) (lt_min hτ₂ (sub_pos.2 hs₀t))
  have hτ : 0 < τ := half_pos hm
  have hτlt : τ < min (min δ τ₁) (min τ₂ ((x.time : ℝ) - s₀)) := half_lt_self hm
  have hτδ : τ < δ := hτlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hτ1 : τ < τ₁ := hτlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hτ2 : τ < τ₂ := hτlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτ3 : τ < (x.time : ℝ) - s₀ := hτlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs : (x.time : ℝ) - τ ∈ L.limit.times :=
    L.ordConnected.out hs₀ x.time.2 ⟨by linarith, by linarith⟩
  obtain ⟨z, hz⟩ := L.flow.exists_isHCenter L.hConcentrated ⟨_, hs⟩ x.time
    (sub_le_self _ hτ.le) x.point
  refine ⟨τ, hτ, hτδ, hs, Metric.ball z (Real.sqrt (Λ * τ)), hsub τ hτ hτ2 hs z hz,
    Metric.isOpen_ball.measurableSet, ?_, hint τ hτ hτ1 hs z hz⟩
  refine le_trans (measureReal_mono (sdiff_subset_compl _ _)) ?_
  exact nashMeasure_real_compl_ball_le L.flow hH x hτ hs z hz hη hΛH

/-- **The per-limit small-scale Nash entropy**, the glue of
`limitNashSmallScaleRegular_of_children` with the null condition of `L` only (directly for the
floor, through the chart dimension for the Gaussian). -/
theorem limitNashSmallScaleRegularAt_of_children {n : ℕ} [NeZero n]
    (hfloor : LimitNashKernelFloorAtStatement n) (hloc : LimitNashLocalGaussianAtStatement n)
    (hdim : NoncollapsedRFLimitRegularDimensionAtStatement) :
    LimitNashSmallScaleRegularAtStatement n := by
  intro Y₀ τ₀ Tinf L hnull x hx ε hε δ hδ
  obtain ⟨C, τ₁, hτ₁, hC⟩ := hfloor L hnull x hx
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  let η : ℝ := ε / (1 + C')
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨τ, hτ, hτδ, hs, A, hAR, hAm, hmass, hint⟩ :=
    hloc L (hdim L hnull) x hx η hη (min δ τ₁) (lt_min hδ hτ₁)
  obtain ⟨hI, hae⟩ := hC τ hτ (hτδ.trans_le (min_le_right _ _)) hs
  refine ⟨τ, hτ, hτδ.trans_le (min_le_left _ _), ?_⟩
  change -ε ≤ limitPointedNash L.flow n x τ
  rw [limitPointedNash_eq_setIntegral L.flow n x hτ hs]
  have hsplit := integral_inter_add_sdiff hAm hI
  rw [inter_eq_right.2 hAR] at hsplit
  have hae' : ∀ᵐ y ∂(nashMeasure L.flow x τ hτ.le hs).restrict
      (regularSlice L.flow ⟨_, hs⟩ \ A), -C' ≤ nashPotential L.flow n x τ hs y :=
    ae_mono (Measure.restrict_mono sdiff_subset le_rfl)
      (hae.mono fun y hy => le_trans (neg_le_neg (le_max_left _ _)) hy)
  have htail : -C' * (nashMeasure L.flow x τ hτ.le hs).real
      (regularSlice L.flow ⟨_, hs⟩ \ A) ≤
      ∫ y in regularSlice L.flow ⟨_, hs⟩ \ A, nashPotential L.flow n x τ hs y
        ∂nashMeasure L.flow x τ hτ.le hs := by
    calc -C' * (nashMeasure L.flow x τ hτ.le hs).real (regularSlice L.flow ⟨_, hs⟩ \ A)
        = ∫ _ in regularSlice L.flow ⟨_, hs⟩ \ A, -C' ∂nashMeasure L.flow x τ hτ.le hs := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := integral_mono_ae (integrable_const _) (hI.mono_set sdiff_subset) hae'
  have hCη : -C' * η ≤ -C' * (nashMeasure L.flow x τ hτ.le hs).real
      (regularSlice L.flow ⟨_, hs⟩ \ A) := by
    nlinarith
  have hηε : η * (1 + C') = ε := div_mul_cancel₀ _ (by linarith)
  linarith

/-! ## One subsequence for all times, and the null condition along it -/

/-- **Child: Theorem 15.28(a) along ONE subsequence for all times, `Δ = 3`.** There is a
strictly increasing `κ` such that at EVERY limit time `t` the slice of `𝒮*(κ)` has the
countable-piece cover of `SetSliceCoverAt` with exponent `Δ = 3`.

*Why true.* `Lem_tdrrm` (l.4741–4761) produces `κ` and `r̃_Rm` for the whole limit at all times
at once, with `𝒮*(κ) = {r̃ = 0}`; `Prop_cover_sublevel_tdrrm` (l.4931–4935) and Theorem 15.28(a)
(l.5016) hold at every time along that `κ`. See `NoncollapsedRFLimitSubseqStarCoverStatement`
for the exponents. -/
def NoncollapsedRFLimitSubseqStarCoverUnifStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial),
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ t : L.limit.times,
      SetSliceCoverAt L.flow
        {z : L.flow.SpaceTime |
          z ∉ smoothSet (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ))
            (L.C.reindex (Option.map κ)) ∅
            (fun o => hS.ordConnected_times (o.map κ)) (fun o => hIn (o.map κ))
            (fun o => hS.regularPartsCompatible' (o.map κ))} n 3 t

/-- The uniform cover gives the time-by-time cover child. -/
theorem noncollapsedRFLimitSubseqStarCover_of_unif
    (hcov : NoncollapsedRFLimitSubseqStarCoverUnifStatement) :
    NoncollapsedRFLimitSubseqStarCoverStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn t
  obtain ⟨κ, hκ, h⟩ := hcov L hS hIn
  exact ⟨κ, hκ, h t⟩

/-- **The null condition along one subsequence** (Theorem 15.28(b) along `κ`): with the pole mass
bound, the uniform cover makes `ν_{x;s}(𝒮*(κ)_s) = 0` at all times, i.e.
`NoncollapsedRFLimitNullAt (L.subseq κ hκ)`. -/
theorem exists_nullAt_subseq (hcov : NoncollapsedRFLimitSubseqStarCoverUnifStatement)
    (hmass : NoncollapsedRFLimitPoleMassStatement) {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) :
    ∃ (κ : ℕ → ℕ) (hκ : StrictMono κ), NoncollapsedRFLimitNullAt (L.subseq κ hκ) := by
  have hS := L.toSetting (empty_subset L.J)
  have hIn := L.pairs_nontrivial
  obtain ⟨κ, hκ, hcover⟩ := hcov L hS hIn
  refine ⟨κ, hκ, fun hS' hIn' t x s hs hst => ?_⟩
  have heq := L.smoothSet_subseq κ hκ ∅ hS'.ordConnected_times hIn'
    hS'.regularPartsCompatible' (fun o => hS.ordConnected_times (o.map κ))
    (fun o => hIn (o.map κ)) (fun o => hS.regularPartsCompatible' (o.map κ))
  rw [heq]
  exact isMeasureZeroSubset_of_setCovers L.flow L.limit.conjugate L.ordConnected _ ⟨s, hs⟩
    (hmass L ⟨s, hs⟩) (hcover ⟨s, hs⟩) t hst x

/-! ## `ℛ*(κ) ⊆ ℛ*` over per-limit children -/

/-- **`ℛ*(κ) ⊆ ℛ*`, closed over per-limit children.** The proof of
`noncollapsedRFLimitSubseqSmoothSubset_of_children`, with the small-scale Nash input applied to
`L.subseq κ₀` (same flow and Nash entropy as `L`) under ITS null condition, and Theorem 15.45(a)
applied to `(L.subseq φ).subseq ψ` under ITS null condition (`exists_nullAt_subseq`). -/
theorem noncollapsedRFLimitSubseqSmoothSubset_of_perLimit
    (hcov : NoncollapsedRFLimitSubseqStarCoverUnifStatement)
    (hmass : NoncollapsedRFLimitPoleMassStatement)
    (hrow : Box210RowNashStatement) (hlim : Box210IntrinsicConvergenceStatement)
    (hsmall : ∀ (n : ℕ) [NeZero n], LimitNashSmallScaleRegularAtStatement n) :
    NoncollapsedRFLimitSubseqSmoothSubsetStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn κ hκ z hz
  have htL : (z.time : ℝ) ∈ limitTimes Tinf := L.limit.subset z.time.2
  have hzreg : z ∈ L.flow.regularPart :=
    (lemma923_chart_uniform_bounded (L.toSetting_subseq κ hκ (empty_subset _)) _ _ _ z hz
      (limitTimes_exists_gt htL)).1
  obtain ⟨ε, hε, -, hmod⟩ :=
    exists_entropy_regularity_scale_model.{0} (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨s, hs, hst⟩ := L.pairs_index_leftOpen none _ htL
  have hs' : s ∈ L.limit.times := L.fullyDefined hs
  -- the scale, from the small-scale Nash entropy of a subsequence limit with its null condition
  obtain ⟨κ₀, hκ₀, hnull₀⟩ := exists_nullAt_subseq hcov hmass L
  obtain ⟨τ, hτ, hτδ, hτN⟩ :=
    hsmall n (L.subseq κ₀ hκ₀) hnull₀ z hzreg (ε / 2) (half_pos hε) _ (sub_pos.2 hst)
  have hτN' : -(ε / 2) ≤ L.nash z.time z.point τ := hτN
  let r : ℝ := Real.sqrt τ
  have hr : 0 < r := Real.sqrt_pos.2 hτ
  have hr2 : r ^ 2 = τ := Real.sq_sqrt hτ.le
  have hbase : (z.time : ℝ) - r ^ 2 ∈ L.limit.times :=
    L.ordConnected.out hs' z.time.2 ⟨by rw [hr2]; linarith, by rw [hr2]; linarith⟩
  have hlt : -ε < L.nash z.time z.point (r ^ 2) := by
    rw [hr2]
    linarith
  obtain ⟨X, rfl, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated z
  have hsubN : ∀ᶠ k in atTop, -ε < limitPointedNash
      (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow n (X (some k)) (r ^ 2) := by
    refine Filter.eventually_of_forall_strictMono_exists fun φ hφ => ?_
    let L' := L.subseq φ hφ
    obtain ⟨ψ, hψ, hnull''⟩ := exists_nullAt_subseq hcov hmass L'
    let L'' := L'.subseq ψ hψ
    let X'' := L'.subseqPoint ψ hψ (L.subseqPoint φ hφ X)
    have hX'' := L'.pointConvergesWithin_subseq ψ hψ _
      (L.pointConvergesWithin_subseq φ hφ X hconv)
    have hT := hlim L'' (L''.toSetting (empty_subset _)) L''.pairs_nontrivial
      (fun o => (X'' o).time) (fun o => (X'' o).point) hX'' (r ^ 2) (pow_pos hr 2) hbase
      (hnull'' (L''.toSetting (empty_subset _)) L''.pairs_nontrivial (X none).time
        (X none).point _ hbase (sub_lt_self _ (pow_pos hr 2)))
    exact ⟨ψ, hψ, hT.eventually (lt_mem_nhds hlt)⟩
  have hTt : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have ht0 : ((X none).time : ℝ) < 0 := htL.1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  let ρ : ℝ := min (ε * r / (2 * n)) (min r (min 1 (-((X none).time : ℝ) / 2)))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min hr (lt_min one_pos (by linarith)))
  have hρ1 : ρ ≤ ε * r / (2 * n) := min_le_left _ _
  have hρr : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : ρ ≤ -((X none).time : ℝ) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρsq : ρ ^ 2 < -((X none).time : ℝ) := by nlinarith
  have hnρ : (n : ℝ) * ρ < ε * r := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).1 hρ1
    nlinarith [mul_pos hε hr]
  refine isSmoothAt_of_eventually_chart_bounds X hconv (limitTimes_exists_gt htL) hρ
    (by have := noncollapseVolumeConstant_pos n; positivity : (0 : ℝ) <
      noncollapseVolumeConstant n * Real.exp (-ε) * (ρ / 2) ^ n) ?_
  filter_upwards [eventually_sub_sq_mem_times hS X hbase hTt (sq_nonneg r), hsubN,
    hTt.eventually (eventually_lt_nhds
      (show ((X none).time : ℝ) < -ρ ^ 2 by linarith))] with k hk hkN hk2
  have hrowk := hrow L k (X (some k)) (r ^ 2) (pow_pos hr 2) hk.1 hk.2
  have hlow : ((X (some k)).time : ℝ) - r ^ 2 ∈ limitTimes (L.toSmoothSeq.T k) :=
    (L.pairs (some k)).subset hk.1
  have htk : ((X (some k)).time : ℝ) ∈ limitTimes (L.toSmoothSeq.T k) :=
    (L.pairs (some k)).subset (X (some k)).time.2
  have hslab : Icc (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ⊆
      limitTimes (L.toSmoothSeq.T k) :=
    (limitTimes_ordConnected _).out hlow htk
  have hNk : -ε ≤ pointedNashEntropy (L.g k) (L.K k) (((X (some k)).time : ℝ) - r ^ 2)
      (X (some k)).time (L.rowPoint k (X (some k))) := by
    have := hkN.le
    rw [hrowk] at this
    exact this
  have hrad : ENNReal.ofReal (ε * r) ≤ L.rowRadius k (X (some k)) :=
    hmod (L.toSmoothSeq.M k) (L.rowTimeInterval k) (L.rowSolution k)
      (limitTimes_ordConnected _) interior_subset (L.toSmoothSeq.isRicciFlowOn k) (L.K k)
      (L.toSmoothSeq.isKernel k) _ _ r hr hslab hNk
  have hcurv : ENNReal.ofReal ((n : ℝ) * ρ) < L.rowRadius k (X (some k)) :=
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hε hr)).2 hnρ).trans_le hrad
  have hwin : Icc (((X (some k)).time : ℝ) - ρ ^ 2) ((X (some k)).time + ρ ^ 2) ⊆
      limitTimes (L.toSmoothSeq.T k) := by
    intro y hy
    have hρr2 : ρ ^ 2 ≤ r ^ 2 := by nlinarith
    refine ⟨by linarith [hy.2], ?_⟩
    exact (ENNReal.ofReal_le_ofReal (by linarith [hy.1])).trans_lt hlow.2
  exact L.exists_rowRegularChart k (X (some k)) hρ (by linarith) hcurv hslab hwin hNk

end RicciFlow.Bamler.Structure
