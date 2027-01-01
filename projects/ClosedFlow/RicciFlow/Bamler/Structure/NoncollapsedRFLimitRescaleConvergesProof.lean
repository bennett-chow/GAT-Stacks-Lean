/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRescaleExistsSplit
import RicciFlow.Bamler.MetricFlow.CorrespondenceAEIsometry
import RicciFlow.Bamler.MetricFlow.PairRescalingDistance
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.Bamler.MetricFlow.PairIsometry

/-! # Child (R1-c): the parabolically rescaled setting converges

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the setting of Subsection 2.3 (l.640–671);
Bamler II, arXiv:2008.09298v2, Definitions 3.7, 5.1, 5.4, 5.5, 6.1 and the parabolic rescaling of
correspondences (Section 6.8).

`noncollapsedRFLimitRescaleConverges` proves `NoncollapsedRFLimitRescaleConvergesStatement n`
(`NoncollapsedRFLimitRescaleExistsSplit.lean`) with `J' = ∅` and the correspondence
`C' = (𝔉^{λ, 0})` transported along the pair isometries given by the identifications, its
ambient set `λ² (-T_∞, 0)` identified with `(-λ² T_∞, 0)`.

* `RescaleConv.convergesWithinOnCompacts_rescale_transport`: an `𝔽`-convergence on compacts with
  `J = ∅`, rescaled by `λ` (`Correspondence.parabolicRescale λ 0`) and transported along
  almost-always pair isometries `G o ≅ (P o)^{λ, 0}`, is an `𝔽`-convergence of the `G o`
  (the within-distance on `[a, b]` is at most `λ` times the original one on `[λ⁻² a, λ⁻² b]`,
  `Correspondence.fDistanceWithin_parabolicRescale`). This is the scale-`λ` form of
  `RowTransport.convergesWithinOnCompacts_shift_transport`.
* `RescaleConv.identAEIsometry`: a `PairParabolicIdent Q P λ` whose domain `Q.times` is conull
  in `λ² P.times` is an almost-always pair isometry `Q ≅ P^{λ, 0}`.
* `limitTimes_ofReal_sq_mul_eq`: `(-λ² T, 0) = λ² (-T, 0)`.

No sorry; the statement is proved.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology
universe u v

namespace RicciFlow.Bamler.Structure

namespace RescaleConv

/-- Membership in a parabolic rescaling at time shift `0`. -/
theorem mem_parabolicTimes_zero_iff {X : Set ℝ} {c : ℝ≥0} {s : ℝ} :
    s ∈ parabolicTimes X c 0 ↔ s / (c : ℝ) ^ 2 ∈ X := by
  rw [mem_parabolicTimes, sub_zero]

/-- The within-distance in a time restriction depends on the restricting set only. -/
theorem fDistanceWithin_restrictTime_congr {ι : Type*} {I : ι → Set ℝ}
    {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ} (C : MetricFlow.Correspondence.{u, v} F A)
    {B₁ B₂ : Set ℝ} (h₁ : B₁ ⊆ A) (h₂ : B₂ ⊆ A) (hB : B₁ = B₂) (i j : ι)
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow) (J : Set ℝ) :
    (C.restrictTime h₁).fDistanceWithin i j μ ν J =
      (C.restrictTime h₂).fDistanceWithin i j μ ν J := by
  subst hB
  rfl

/-- An almost-always pair isometry carries the restricted distinguished flow of the source to
that of the target. -/
theorem aeIsometry_mapConjugateHeatFlow {I K : Set ℝ} {P : MetricFlowPair.{u} I}
    {Q : MetricFlowPair.{u} K} (φ : AEIsometry P Q) :
    φ.iso.mapConjugateHeatFlow (P.conjugate.restrict _ φ.subset_left) =
      Q.conjugate.restrict _ φ.subset_right :=
  MetricFlow.ConjugateHeatFlow.ext _ fun t =>
    Subtype.ext ((FlowIsometry.mapConjugateHeatFlow_probability _ _ t).trans
      (φ.map_probability t))

/-- **Rescaling and transport of an `𝔽`-convergence on compacts** (Bamler II, Definitions 5.4,
5.5 and 6.1 in the compact-interval form; the rescaling law of Section 6.8; Definition 3.7). Let
pairs `P o` converge on compact time-intervals within `C` with `J = ∅`, and let `G o` be pairs
with almost-always pair isometries `e o : G o ≅ (P o)^{c, 0}`. Suppose a time `t` of the limit
domain `K none` of the `G` has `c⁻² t` in the limit domain of the `P`, and that a time of
`K none` with `c⁻² t ∈ I (some n)` lies in `K (some n)`. Then the `G o` converge on compacts
with `J = ∅` within `C^{c, 0}` transported along the `e o`. -/
theorem convergesWithinOnCompacts_rescale_transport {I K : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (hC : ConvergesWithinOnCompacts P C ∅) (c : ℝ≥0) [NeZero c]
    (G : ∀ o, MetricFlowPair.{u} (K o))
    (e : ∀ o, AEIsometry (G o) ((P o).parabolicRescale c 0))
    (hK : ∀ t ∈ K none, t / (c : ℝ) ^ 2 ∈ I none)
    (hKn : ∀ n, ∀ t ∈ K none, t / (c : ℝ) ^ 2 ∈ I (some n) → t ∈ K (some n)) :
    ConvergesWithinOnCompacts G ((C.parabolicRescale c 0).transportAEFlowIsometry
      fun o => (e o).toAEFlowIsometry) ∅ := by
  have hc0 : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne c))
  have hc : 0 < (c : ℝ) ^ 2 := by positivity
  intro a b hab
  have hmem : ∀ s, s ∈ Icc a b ↔ s / (c : ℝ) ^ 2 ∈ Icc (a / (c : ℝ) ^ 2) (b / (c : ℝ) ^ 2) :=
    fun s => by simp only [mem_Icc, div_le_div_iff_of_pos_right hc]
  have hab' : Icc (a / (c : ℝ) ^ 2) (b / (c : ℝ) ^ 2) ⊆ I none := fun s hs => by
    have hs' : s * (c : ℝ) ^ 2 ∈ Icc a b :=
      (hmem _).mpr (by rwa [mul_div_cancel_right₀ s hc.ne'])
    have h := hK _ (hab hs')
    rwa [mul_div_cancel_right₀ s hc.ne'] at h
  obtain ⟨hnull, hev, hlim⟩ := hC _ _ hab'
  have hW : parabolicTimes A c 0 ∩ Icc a b =
      parabolicTimes (A ∩ Icc (a / (c : ℝ) ^ 2) (b / (c : ℝ) ^ 2)) c 0 := by
    ext s
    simp only [mem_inter_iff, mem_parabolicTimes_zero_iff, hmem s]
  refine ⟨?_, ?_, ?_⟩
  · refine measure_mono_null
      (t := parabolicTimes (Icc (a / (c : ℝ) ^ 2) (b / (c : ℝ) ^ 2) \ A) c 0)
      (fun s hs => ?_) (volume_parabolicTimes_eq_zero hnull)
    rw [mem_parabolicTimes_zero_iff]
    exact ⟨(hmem s).mp hs.1, fun h => hs.2 (mem_parabolicTimes_zero_iff.mpr h)⟩
  · filter_upwards [hev] with n hn
    exact ⟨fun s hs => hKn n s (hab hs) (hn.1 ((hmem s).mp hs)),
      fun s hs => absurd hs.1 (notMem_empty s)⟩
  · have hlim' := ENNReal.Tendsto.const_mul (a := (c : ℝ≥0∞)) hlim (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at hlim'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
      (fun _ => bot_le) fun n => ?_
    simp only [empty_inter]
    calc _ ≤ _ := MetricFlow.Correspondence.fDistanceWithin_restrictTime_transportAEFlowIsometry_le
            (C.parabolicRescale c 0) (fun o => (e o).toAEFlowIsometry)
            (inter_subset_left : parabolicTimes A c 0 ∩ Icc a b ⊆ parabolicTimes A c 0)
            (some n) none ((P (some n)).parabolicRescale c 0).conjugate
            ((P none).parabolicRescale c 0).conjugate (G (some n)).conjugate (G none).conjugate
            (aeIsometry_mapConjugateHeatFlow (e (some n)))
            (aeIsometry_mapConjugateHeatFlow (e none))
      _ = _ := fDistanceWithin_restrictTime_congr (C.parabolicRescale c 0)
            (inter_subset_left : parabolicTimes A c 0 ∩ Icc a b ⊆ parabolicTimes A c 0)
            (parabolicTimes_mono
              (inter_subset_left : A ∩ Icc (a / (c : ℝ) ^ 2) (b / (c : ℝ) ^ 2) ⊆ A)) hW
            (some n) none _ _ ∅
      _ = (c : ℝ≥0∞) * _ := MetricFlow.Correspondence.fDistanceWithin_parabolicRescale c 0
            (C := C.restrictTime
              (inter_subset_left : A ∩ Icc (a / (c : ℝ) ^ 2) (b / (c : ℝ) ^ 2) ⊆ A))
            (i := some n) (j := none) (μ := (P (some n)).conjugate) (ν := (P none).conjugate)
            (J := ∅)

/-- A pair identification whose domain is conull in the rescaled times is an almost-always pair
isometry onto the rescaled pair. -/
def identAEIsometry {I I' : Set ℝ} {Q : MetricFlowPair.{0} I'} {P : MetricFlowPair.{0} I}
    {lam : ℝ≥0} [NeZero lam] (ι : PairParabolicIdent Q P lam)
    (hnull : volume ((P.parabolicRescale lam 0).times \ Q.times) = 0) :
    AEIsometry Q (P.parabolicRescale lam 0) where
  times := Q.times
  subset_left := subset_rfl
  subset_right := ι.subset_rescale
  null_left := by simp
  null_right := hnull
  iso := ι.iso
  map_probability := ι.map_probability

/-- Changing the ambient set of a convergence along an equality of sets. -/
theorem exists_convergesWithinOnCompacts_of_ambient_eq {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A B J : Set ℝ} (h : A = B)
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (hC : ConvergesWithinOnCompacts P C J) :
    ∃ C' : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) B,
      ConvergesWithinOnCompacts P C' J := by
  subst h
  exact ⟨C, hC⟩

end RescaleConv

open RescaleConv

/-- `(-λ² T, 0) = λ² (-T, 0)`. -/
theorem limitTimes_ofReal_sq_mul_eq (T : ℝ≥0∞) (lam : ℝ≥0) [NeZero lam] :
    limitTimes (ENNReal.ofReal ((lam : ℝ) ^ 2) * T) = parabolicTimes (limitTimes T) lam 0 := by
  refine (limitTimes_ofReal_sq_mul_subset T lam).antisymm ?_
  have hlam : 0 < (lam : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne lam))
  have hlam2 : 0 < (lam : ℝ) ^ 2 := by positivity
  have hc : ENNReal.ofReal ((lam : ℝ) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hlam2).ne'
  intro t ht
  rw [mem_parabolicTimes_zero_iff] at ht
  obtain ⟨h0, hT⟩ := ht
  refine ⟨?_, ?_⟩
  · have h := mul_neg_of_neg_of_pos h0 hlam2
    rwa [div_mul_cancel₀ t hlam2.ne'] at h
  · have he : ENNReal.ofReal (-t) =
        ENNReal.ofReal ((lam : ℝ) ^ 2) * ENNReal.ofReal (-(t / (lam : ℝ) ^ 2)) := by
      rw [← ENNReal.ofReal_mul hlam2.le, mul_neg, mul_div_cancel₀ t hlam2.ne']
    rw [he]
    exact (ENNReal.mul_lt_mul_iff_right hc ENNReal.ofReal_ne_top).mpr hT

/-- The pair isometries of the family: the identifications of the rows and of the limit. -/
def RescaleConv.familyAEIsometry {n : ℕ} [NeZero n] {Tinf : ℝ≥0∞} (S S' : SmoothSeq n)
    (P : MetricFlowPair.{0} (limitTimes Tinf)) (lam : ℝ≥0) [NeZero lam]
    (Q : MetricFlowPair.{0} (limitTimes (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf)))
    (hT : ∀ i, S'.T i = ENNReal.ofReal ((lam : ℝ) ^ 2) * S.T i)
    (ιrow : ∀ i, PairParabolicIdent (S'.pair i) (S.pair i) lam)
    (hQ : Q.IsFullyDefinedOn (limitTimes (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf)))
    (ιQ : PairParabolicIdent Q P lam) :
    ∀ o, AEIsometry (pairFamily S' (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf) Q o)
      ((pairFamily S Tinf P o).parabolicRescale lam 0)
  | none => identAEIsometry ιQ (measure_mono_null (t := ∅) (fun t ht => absurd
      (hQ ((limitTimes_ofReal_sq_mul_eq Tinf lam).symm ▸ parabolicTimes_mono P.subset ht.1))
      ht.2) measure_empty)
  | some i => identAEIsometry (ιrow i) (measure_mono_null (t := ∅) (fun t ht => absurd
      (show t ∈ limitTimes (S'.T i) by
        rw [hT i, limitTimes_ofReal_sq_mul_eq]
        exact ht.1) ht.2) measure_empty)

/-- **Child (R1-c) holds**: the rescaled rows and the rescaled limit converge on compact
time-intervals, with `J' = ∅`, within the rescaled correspondence transported along the
identifications (Bamler II: `𝔽`-distance within a correspondence scales by `λ` under parabolic
rescaling, Section 6.8, and is not increased by almost-always pair isometries). -/
theorem noncollapsedRFLimitRescaleConverges {n : ℕ} [NeZero n] :
    NoncollapsedRFLimitRescaleConvergesStatement n := by
  intro Y₀ τ₀ Tinf L lam _ S' Q hT hid hQdef hι
  have hlam : 0 < (lam : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne lam))
  have hlam2 : 0 < (lam : ℝ) ^ 2 := by positivity
  have ιrow : ∀ i, PairParabolicIdent (S'.pair i) (L.toSmoothSeq.pair i) lam :=
    fun i => (hid i).some
  obtain ⟨ιQ⟩ := hι
  have hconv := convergesWithinOnCompacts_rescale_transport
    (L.converges.mono (empty_subset L.J)) lam
    (pairFamily S' (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf) Q)
    (familyAEIsometry L.toSmoothSeq S' L.limit lam Q hT ιrow hQdef ιQ)
    (fun t ht => mem_parabolicTimes_zero_iff.mp (limitTimes_ofReal_sq_mul_subset Tinf lam ht))
    (fun m t _ hm => by
      change t ∈ limitTimes (S'.T m)
      rw [hT m, limitTimes_ofReal_sq_mul_eq, mem_parabolicTimes_zero_iff]
      exact hm)
  obtain ⟨C', hC'⟩ :=
    exists_convergesWithinOnCompacts_of_ambient_eq (limitTimes_ofReal_sq_mul_eq Tinf lam).symm hconv
  exact ⟨C', ∅, hC'⟩

/-- **(R1) over the single open child (R1-a)**, (R1-b) and (R1-c) being proved. -/
theorem noncollapsedRFLimitRescaleExists_of_rows {n : ℕ} [NeZero n]
    (hrows : SmoothSeqParabolicRescaleStatement n) :
    NoncollapsedRFLimitRescaleExistsStatement n :=
  noncollapsedRFLimitRescaleExists_of_rows_converges hrows noncollapsedRFLimitRescaleConverges

end RicciFlow.Bamler.Structure
