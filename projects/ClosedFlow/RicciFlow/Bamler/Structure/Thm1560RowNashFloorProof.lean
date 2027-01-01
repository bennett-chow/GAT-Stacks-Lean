/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowApproximationProof
import RicciFlow.Bamler.Structure.Thm1560RowSlabGaussianProof
import RicciFlow.Bamler.Structure.NashFloorRow
import RicciFlow.Bamler.Structure.OriginalParabolicEntropy
import RicciFlow.Bamler.Structure.Box210BoundsSmooth
import RicciFlow.Bamler.Structure.Box210RowFloorTransport
import RicciFlow.Bamler.Structure.Thm1528FullSublevelCoverPole
import RicciFlow.Bamler.MetricFlow.KernelTransportFinite
import RicciFlow.Bamler.MetricFlow.SingletonConjugateFlow
import RicciFlow.Bamler.Entropy.BasicProperties

/-! # The Nash floor at row points converging to a regular limit point

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_limit_HK_bound`
(l.4641–4660), with `Prop_NN_variation_bound` and `Lem_conv_P_star`; Bamler I, Corollary 5.11
and Proposition 5.2.

* `LimitRow.slab_nashFloor`: **the row floor.** On the slab pair of a limit row, if
  `d_{W₁}(μ_r, ν_{a;r}) < D` at a time `r ≥ -Tw` with one unit of room below `r` and below
  `𝔱a - τ̄`, then `𝒩_a(τ) ≥ -rowNashFloorConst n Y D Tw τ̄` for all `τ ∈ (0, τ̄]`. The pole bound
  `𝒩_{p,0}(1) ≥ -Y` and the waiting-time transport bound
  (`pointedNashEntropy_ge_of_original_parabolicNeighborhood`) give the floor at the scale
  `σ = min(1/2, τ̄)`; the two-scale bound of Proposition 5.2 lifts it to `τ̄`, and `𝒩_a` is
  nonincreasing in `τ`.
* `eventually_wassersteinOnePrimal_conjugate_kernel_lt_of_limit_lt`: `Lem_conv_P_star` with an
  explicit bound: if the limit distance `d_{W₁}(μ_{∞,b}, ν_{y_∞;b})` is `< A'`, then eventually
  `d_{W₁}(μ^i_s, ν_{y_i;s}) < A' + 1` at every source time `s ≤ a < b`.
* `thm1560RowNashFloor`: `Thm1560RowNashFloorStatement`.
* `thm1560RowNashFloorPStar`: `Thm1560RowNashFloorPStarStatement`. Membership in
  `P*(x₀; A, -Tm)` bounds the limit distance at `-Tm` by `A` (the limit conjugate flow is the
  kernel of the singleton pole `x₀`), so the rows are eventually `A + 1`-close at
  `-Tm - 1`, and the floor constant depends only on `(n, Y, A, Tm)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Geometry.Curvature
open scoped ENNReal Topology NNReal
universe u v uE
namespace RicciFlow.Bamler.Structure

/-! ## `Lem_conv_P_star` with an explicit bound -/

section Generic

variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
  {C : Correspondence.{u, v} F A}

/-- A common good comparison time for the conjugate flows and the backward kernels of a
converging point family, along a frequent index set (as in `NashFloorConjugateComparison`). -/
private theorem exists_common_conjugate_kernel_comparison'
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (μ : ∀ o, (F o).ConjugateHeatFlow) {J J' : Set ℝ}
    (hconj : ConjugateFlowConvergesWithinOnCompacts C (fun o => I o) (fun _ => subset_rfl)
      (fullConjugate μ) J)
    (y : ∀ o, (F o).SpaceTime)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) J')
    {a b : ℝ} (hab : a < b)
    (hywin : Icc a b ⊆ I none ∩ Iio ((y none).time : ℝ))
    {B : ℕ → Prop} (hB : ∃ᶠ n in atTop, B n) {e : ℝ≥0∞} (he : 0 < e) :
    ∃ s ∈ Ioo a b, ∃ n, B n ∧
      ∃ hc : s ∈ C.commonTimes (some n) none,
      ∃ hsy : s < ((y (some n)).time : ℝ),
      ∃ hty : s < ((y none).time : ℝ),
        wassersteinOnePrimal
          (((μ (some n)).probability ⟨s, C.subset_domain (some n) hc.1⟩).map
            (C.embedding (some n) ⟨s, hc.1⟩))
          (((μ none).probability ⟨s, C.subset_domain none hc.2⟩).map
            (C.embedding none ⟨s, hc.2⟩)) ≤ e ∧
        wassersteinOnePrimal
          (((F (some n)).kernelProbability ⟨s, C.subset_domain (some n) hc.1⟩
            (y (some n)).time hsy.le (y (some n)).point).map
              (C.embedding (some n) ⟨s, hc.1⟩))
          (((F none).kernelProbability ⟨s, C.subset_domain none hc.2⟩
            (y none).time hty.le (y none).point).map (C.embedding none ⟨s, hc.2⟩)) ≤ e := by
  obtain ⟨ns, hns, hBn⟩ := extraction_of_frequently_atTop hB
  have hwin : Icc a b ⊆ I none := fun t ht => (hywin ht).1
  have hμc := hconj a b hwin
  have hyc := ((C.pointConvergesWithin_iff _ _ _).mp hy).2 a b hywin
  obtain ⟨κ, hκ, Nμ, hNμ, hμstrict⟩ := hμc.exists_subsequence_ae_strict hns
  obtain ⟨ψ, hψ, Ny, hNy, hystrict⟩ := hyc.exists_subsequence_ae_strict (hns.comp hκ)
  have hnull : volume ((Nμ ∪ Ny) ∪ (Icc a b \ A)) = 0 :=
    measure_union_null (measure_union_null hNμ hNy) (hC a b hwin)
  obtain ⟨s, hs, hsbad⟩ := exists_mem_Ioo_notMem_of_volume_eq_zero hnull hab
  have hsc : s ∈ Icc a b := Ioo_subset_Icc_self hs
  have hsA : s ∈ A := by
    by_contra h
    exact hsbad (Or.inr ⟨hsc, h⟩)
  have hsNμ : s ∉ Nμ := fun h => hsbad (Or.inl (Or.inl h))
  have hsNy : s ∉ Ny := fun h => hsbad (Or.inl (Or.inr h))
  obtain ⟨hμmem, hμW⟩ := hμstrict s ⟨⟨hwin hsc, hsA, hsc⟩, hsNμ⟩
  obtain ⟨hymem, hyW⟩ := hystrict s ⟨⟨hywin hsc, hsA, hsc⟩, hsNy⟩
  have hgood : ∀ᶠ k in atTop,
      ∃ hc : s ∈ C.commonTimes (some (ns (κ (ψ k)))) none,
      ∃ hsy : s < ((y (some (ns (κ (ψ k))))).time : ℝ),
        wassersteinOnePrimal
          (((μ (some (ns (κ (ψ k))))).probability
            ⟨s, C.subset_domain (some (ns (κ (ψ k)))) hc.1⟩).map
              (C.embedding (some (ns (κ (ψ k)))) ⟨s, hc.1⟩))
          (((μ none).probability ⟨s, C.subset_domain none hc.2⟩).map
            (C.embedding none ⟨s, hc.2⟩)) ≤ e ∧
        wassersteinOnePrimal
          (((F (some (ns (κ (ψ k))))).kernelProbability
            ⟨s, C.subset_domain (some (ns (κ (ψ k)))) hc.1⟩
            (y (some (ns (κ (ψ k))))).time hsy.le (y (some (ns (κ (ψ k))))).point).map
              (C.embedding (some (ns (κ (ψ k)))) ⟨s, hc.1⟩))
          (((F none).kernelProbability ⟨s, C.subset_domain none hc.2⟩
            (y none).time (hywin hsc).2.le (y none).point).map
              (C.embedding none ⟨s, hc.2⟩)) ≤ e := by
    filter_upwards [hψ.tendsto_atTop.eventually hμmem, hymem,
      hψ.tendsto_atTop.eventually (hμW e he), hyW e he]
      with k hμm hym hμe hye
    have hc : s ∈ C.commonTimes (some (ns (κ (ψ k)))) none :=
      ⟨hμm.2.1.1, hμm.2.2.1⟩
    refine ⟨hc, hym.1.2, ?_, ?_⟩
    · exact hμe hμm.1 (hwin hsc) hμm.2
    · exact hye hym.1 (hywin hsc) hym.2
  obtain ⟨k, hc, hsy, hμe, hye⟩ := hgood.exists
  exact ⟨s, hs, ns (κ (ψ k)), hBn (κ (ψ k)), hc, hsy, (hywin hsc).2, hμe, hye⟩

/-- **`Lem_conv_P_star` with an explicit bound.** If the conjugate flows converge within the
correspondence on compact time-intervals, `y_i → y_∞` within it, `[a, b]` is an interval of limit
times with `b < t(y_∞)` and `d_{W₁}(μ^∞_b, ν_{y_∞; b}) < A'`, then eventually
`d_{W₁}(μ^i_s, ν_{y_i; s}) < A' + 1` at every source time `s ≤ a`. -/
theorem eventually_wassersteinOnePrimal_conjugate_kernel_lt_of_limit_lt
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (μ : ∀ o, (F o).ConjugateHeatFlow) {J J' : Set ℝ}
    (hconj : ConjugateFlowConvergesWithinOnCompacts C (fun o => I o) (fun _ => subset_rfl)
      (fullConjugate μ) J)
    (y : ∀ o, (F o).SpaceTime)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) J')
    {a b : ℝ} (hab : a < b) (hb : b ∈ I none) (hwin : Icc a b ⊆ I none)
    (hbt : b < ((y none).time : ℝ)) {A' : ℝ≥0∞}
    (hA : wassersteinOnePrimal ((μ none).probability ⟨b, hb⟩)
      ((F none).kernelProbability ⟨b, hb⟩ (y none).time hbt.le (y none).point) < A') :
    ∀ᶠ n in atTop, ∀ (s : I (some n)), (s : ℝ) ≤ a → ∀ hs : s ≤ (y (some n)).time,
      wassersteinOnePrimal ((μ (some n)).probability s)
        ((F (some n)).kernelProbability s (y (some n)).time hs (y (some n)).point) < A' + 1 := by
  have hywin : Icc a b ⊆ I none ∩ Iio ((y none).time : ℝ) :=
    fun t ht => ⟨hwin ht, ht.2.trans_lt hbt⟩
  by_contra hbad
  rw [not_eventually] at hbad
  simp only [not_forall, not_lt] at hbad
  obtain ⟨s', hs', n, hn, hc', hsy, hty, hμe', hye'⟩ :=
    exists_common_conjugate_kernel_comparison' hC μ hconj y hy hab hywin hbad
      (e := 2⁻¹) (by norm_num)
  obtain ⟨s, hsa, hs, hA1⟩ := hn
  let sn : I (some n) := ⟨s', C.subset_domain (some n) hc'.1⟩
  let s₀ : I none := ⟨s', C.subset_domain none hc'.2⟩
  have hss : s ≤ sn := show (s : ℝ) ≤ s' from hsa.trans hs'.1.le
  have h1 := conjugate_kernel_wassersteinOnePrimal_mono (F (some n)) (μ (some n)) s sn
    (y (some n)).time hss hsy.le (y (some n)).point
  have hi := C.isometry_embedding (some n) ⟨s', hc'.1⟩
  have hj := C.isometry_embedding none ⟨s', hc'.2⟩
  have hcomp := wassersteinOnePrimal_le_add_map_costs ((μ (some n)).probability sn)
    ((F (some n)).kernelProbability sn (y (some n)).time hsy.le (y (some n)).point)
    ((μ none).probability s₀)
    ((F none).kernelProbability s₀ (y none).time hty.le (y none).point) hi hj
  have h2 := conjugate_kernel_wassersteinOnePrimal_mono (F none) (μ none) s₀ ⟨b, hb⟩
    (y none).time (show s' ≤ b from hs'.2.le) hbt.le (y none).point
  have hlt : wassersteinOnePrimal ((μ (some n)).probability s)
      ((F (some n)).kernelProbability s (y (some n)).time hs (y (some n)).point) < A' + 1 :=
    calc _ ≤ _ := h1
      _ ≤ _ := hcomp
      _ ≤ _ + ((2⁻¹ : ℝ≥0∞) + 2⁻¹) := add_le_add h2 (add_le_add hμe' hye')
      _ < A' + 1 := by
        rw [ENNReal.inv_two_add_inv_two]
        exact ENNReal.add_lt_add_right ENNReal.one_ne_top hA
  exact absurd hA1 (not_le.2 hlt)

end Generic

/-! ## The row floor -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The constant of the row Nash floor: the waiting-time transport budget at the scale `1/2`,
plus the two-scale loss from `σ = min(1/2, τ̄)` to `τ̄` with the scalar floor `-n/2`. -/
def rowNashFloorConst (n : ℕ) (Y : ℝ) (D Tw : ℝ≥0) (τb : ℝ) : ℝ :=
  waitingTransportNashBudget n Y (D / NNReal.sqrt (1 / 2)) (Tw / (1 / 2)) +
    (n : ℝ) / 2 * Real.log (τb / min (1 / 2) τb *
      (1 - 2 * (-(n : ℝ) / (2 * 1)) / (n : ℝ) * (τb - min (1 / 2) τb)))

namespace LimitRow

variable {Y : ℝ}

/-- The unit entropy bound at the translated pole. -/
theorem shift_pole_entropy (X : LimitRow.{u} E Y) :
    -Y ≤ pointedNashEntropy X.shiftMetric X.shiftKernel (0 - 1) 0 X.p := by
  have hs : splittingStart X.T X.tolerance 1 ≤ X.T - 1 := by
    have := X.shiftStart_eq
    have := X.thm1528Pole_shiftStart_lt_neg_one
    linarith
  have h2 := pointedNashEntropy_parabolic_rescale X.heatKernel hs (sub_lt_self _ one_pos) le_rfl
    1 one_pos X.T X.p
  rw [show (1 : ℝ) * (X.T - 1 - X.T) = 0 - 1 by ring,
    show (1 : ℝ) * (X.T - X.T) = 0 by ring] at h2
  exact X.entropy.trans_eq h2.symm

variable [NeZero (Module.finrank ℝ E)]

/-- The intrinsic Nash entropy of the slab pair is the translated smooth one. -/
theorem slab_limitPointedNash_eq_shift (X : LimitRow.{u} E Y) (a : X.slabPair.flow.SpaceTime)
    {τ : ℝ} (hτ : 0 < τ) (hs : X.shiftStart < (a.time : ℝ) - τ) :
    limitPointedNash X.slabPair.flow (Module.finrank ℝ E) a τ =
      pointedNashEntropy X.shiftMetric X.shiftKernel ((a.time : ℝ) - τ) a.time a.point.val := by
  have ha0 : (a.time : ℝ) ≤ 0 := a.time.2.2
  have h := X.slab_limitPointedNash_eq a hs (sub_lt_self _ hτ)
  rw [sub_sub_cancel] at h
  rw [h]
  have hst := X.shiftStart_eq
  have h2 := pointedNashEntropy_parabolic_rescale X.heatKernel
    (by linarith : splittingStart X.T X.tolerance 1 ≤ X.T + ((a.time : ℝ) - τ))
    (by linarith : X.T + ((a.time : ℝ) - τ) < X.T + a.time)
    (by linarith : X.T + (a.time : ℝ) ≤ X.T) 1 one_pos X.T a.point.val
  rw [show (1 : ℝ) * (X.T + ((a.time : ℝ) - τ) - X.T) = (a.time : ℝ) - τ by ring,
    show (1 : ℝ) * (X.T + (a.time : ℝ) - X.T) = a.time by ring] at h2
  exact h2.symm

/-- The pole kernel of the slab pair is the kernel from the pole. -/
theorem slabConjugate_probability_eq_kernel (X : LimitRow.{u} E Y) (s : Icc X.shiftStart 0) :
    X.slabConjugate.probability s = X.slabFlow.kernelProbability s ⟨0, X.isGreatest_slab.1⟩
      (X.isGreatest_slab.2 s.2) (show X.M from X.p) :=
  Subtype.ext (X.slabFlow.conjugateHeatKernelOfGreatest_probability X.isGreatest_slab _ s)

/-- The slab transport distance, in the full slab flow. -/
theorem slab_wassersteinOnePrimal_eq (X : LimitRow.{u} E Y) (s t : X.slabPair.times)
    (hst : s ≤ t) (x : X.slabPair.flow.Slice t) :
    wassersteinOnePrimal (X.slabPair.conjugate.probability s)
        (X.slabPair.flow.kernelProbability s t hst x) =
      wassersteinOnePrimal
        (X.slabFlow.kernelProbability ⟨s, s.2⟩ ⟨0, X.isGreatest_slab.1⟩
          (X.isGreatest_slab.2 s.2) (show X.M from X.p))
        (X.slabFlow.kernelProbability ⟨s, s.2⟩ ⟨t, t.2⟩ hst x.val) := by
  rw [← X.slabConjugate_probability_eq_kernel ⟨s, s.2⟩]
  exact wassersteinOnePrimal_support_conjugate_kernel X.slabConjugate s t hst x

/-- Slab transport distances are finite. -/
theorem slab_wassersteinOnePrimal_ne_top (X : LimitRow.{u} E Y) (s t : X.slabPair.times)
    (hst : s ≤ t) (x : X.slabPair.flow.Slice t) :
    wassersteinOnePrimal (X.slabPair.conjugate.probability s)
        (X.slabPair.flow.kernelProbability s t hst x) ≠ ∞ := by
  rw [X.slab_wassersteinOnePrimal_eq s t hst x]
  exact kernelProbability_wassersteinOnePrimal_ne_top X.slabFlow X.slabFlow_isHConcentrated
    _ _ _ _ _ _ _

/-- **The row Nash floor.** See the module docstring. -/
theorem slab_nashFloor (X : LimitRow.{u} E Y) (D Tw : ℝ≥0) {τb : ℝ} (hτb : 0 < τb)
    (a : X.slabPair.flow.SpaceTime) {r : ℝ} (hra : r ≤ a.time) (hTw : -(Tw : ℝ) ≤ r)
    (hwait : X.shiftStart ≤ r - 1) (hroom : X.shiftStart + 1 ≤ (a.time : ℝ) - τb)
    (hW : ∀ (s : X.slabPair.times) (hs : s ≤ a.time), (s : ℝ) = r →
      wassersteinOnePrimal (X.slabPair.conjugate.probability s)
        (X.slabPair.flow.kernelProbability s a.time hs a.point) < (D : ℝ≥0∞)) :
    ∀ τ ∈ Ioc (0 : ℝ) τb, -rowNashFloorConst (Module.finrank ℝ E) Y D Tw τb ≤
      limitPointedNash X.slabPair.flow (Module.finrank ℝ E) a τ := by
  intro τ hτ
  have ht0 : (a.time : ℝ) ≤ 0 := a.time.2.2
  have hr0 : r ≤ 0 := hra.trans ht0
  have hstart := X.thm1528Pole_shiftStart_lt_neg_one
  have hσ0 : 0 < min (1 / 2 : ℝ) τb := lt_min (by norm_num) hτb
  have hσδ : min (1 / 2 : ℝ) τb ≤ 1 / 2 := min_le_left _ _
  have hστ : min (1 / 2 : ℝ) τb ≤ τb := min_le_right _ _
  have hδ : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  -- the floor at the scale `σ = min(1/2, τ̄)`
  let Tm : ℝ≥0 := (-r).toNNReal
  have hTm : (0 : ℝ) - (Tm : ℝ) = r := by
    rw [Real.coe_toNNReal _ (by linarith)]
    ring
  have hTmTw : Tm ≤ Tw := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
    linarith
  have hrI : (0 : ℝ) - (Tm : ℝ) ∈ Icc X.shiftStart 0 := by
    rw [hTm]
    exact ⟨by linarith, hr0⟩
  have hle : (⟨_, hrI⟩ : X.slabPair.times) ≤ a.time :=
    show (0 : ℝ) - (Tm : ℝ) ≤ a.time by rw [hTm]; exact hra
  have hW1 := (X.slab_wassersteinOnePrimal_eq ⟨_, hrI⟩ a.time hle a.point).symm.trans_lt
    (hW ⟨_, hrI⟩ hle hTm)
  have hρ : 0 < Real.sqrt (min (1 / 2 : ℝ) τb) := Real.sqrt_pos.2 hσ0
  have hsq : Real.sqrt (min (1 / 2 : ℝ) τb) ^ 2 = min (1 / 2 : ℝ) τb := Real.sq_sqrt hσ0.le
  have hN5 := pointedNashEntropy_ge_of_original_parabolicNeighborhood X.poleSlabSolution
    ordConnected_Icc X.pole_regular X.shift_isRicciFlowOn X.shift_isEvolvingHeatKernelOn
    ⟨0, X.isGreatest_slab.1⟩ a.time D Tm (1 / 2) (by norm_num) (a := X.shiftStart) (τ₀ := 1)
    (Y := Y) subset_rfl
    (by
      change X.shiftStart ≤ (0 : ℝ) - (Tm : ℝ) - 2 * ((1 / 2 : ℝ≥0) : ℝ)
      rw [hδ]
      linarith)
    (by rw [hδ]; norm_num) (by change X.shiftStart ≤ (0 : ℝ) - 1; linarith)
    hρ (by rw [hsq, hδ]; exact hσδ) X.p a.point.val ⟨hle, by simpa using ht0, hW1⟩
    X.shift_pole_entropy
  change -waitingTransportNashBudget (Module.finrank ℝ E) Y (D / NNReal.sqrt (1 / 2))
      (Tm / (1 / 2)) ≤ pointedNashEntropy X.shiftMetric X.shiftKernel
      ((a.time : ℝ) - Real.sqrt (min (1 / 2 : ℝ) τb) ^ 2) (a.time : ℝ) a.point.val at hN5
  rw [hsq] at hN5
  have hbud := waitingTransportNashBudget_mono (Module.finrank ℝ E) Y (D / NNReal.sqrt (1 / 2))
    (show Tm / (1 / 2) ≤ Tw / (1 / 2) by gcongr)
  -- the two-scale bound up to `τ̄`, and monotonicity below `τ̄`
  have hwin : Icc ((a.time : ℝ) - τb) (a.time : ℝ) ⊆ Icc X.shiftStart 0 :=
    fun s hs => ⟨by linarith [hs.1], hs.2.trans ht0⟩
  have hP := pointedNashBasicProperties_on_interval X.shift_isRicciFlowOn
    X.shift_isEvolvingHeatKernelOn (sub_lt_self (a.time : ℝ) hτb) hwin a.point.val
  have hR : ∀ s ∈ Icc ((a.time : ℝ) - τb) (a.time : ℝ), ∀ y,
      -(Module.finrank ℝ E : ℝ) / (2 * 1) ≤ metricScalarAt (X.shiftMetric s) y :=
    fun s hs y => scalar_ge_of_past_room X.shift_isRicciFlowOn one_pos (a := s - 1)
      (by linarith) (fun w hw => ⟨by linarith [hw.1, hs.1], by linarith [hw.2, hs.2]⟩) y
  obtain ⟨-, h2, -⟩ := hP.two_scale (min (1 / 2 : ℝ) τb) τb (-(Module.finrank ℝ E : ℝ) / (2 * 1))
    hσ0 hστ (by linarith) (fun s hs => hR s ⟨hs.1, by linarith [hs.2]⟩)
  obtain ⟨-, -, h3⟩ := hP.two_scale τ τb (-(Module.finrank ℝ E : ℝ) / (2 * 1))
    hτ.1 hτ.2 (by linarith) (fun s hs => hR s ⟨hs.1, by linarith [hs.2, hτ.1]⟩)
  rw [X.slab_limitPointedNash_eq_shift a hτ.1 (by linarith [hτ.2])]
  unfold rowNashFloorConst
  linarith

end LimitRow

/-! ## The two frozen children -/

/-- **`Thm1560RowNashFloorStatement`.** With `τ̄ = max 1 (𝔱z - t₁ + 1)`, the window
`[𝔱z - 2, 𝔱z - 1]` and the bound `A₀` of `Lem_conv_P_star`
(`exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt`), the row floor applies at
`r = 𝔱z - 2` once `shiftStart ≤ 𝔱z - 3 - τ̄` and `𝔱aₖ > 𝔱z - 1`. -/
theorem thm1560RowNashFloor : Thm1560RowNashFloorStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ z a ha t₁
  obtain ⟨hφ, hRt, -, -, -, -, -, hconv⟩ := hZ
  have htz0 : ((z : R.flow.SpaceTime).time : ℝ) ≤ 0 := R.subset (z : R.flow.SpaceTime).time.2
  set tz : ℝ := ((z : R.flow.SpaceTime).time : ℝ) with htz
  set τb : ℝ := max 1 (tz - t₁ + 1) with hτb
  have hτb1 : 1 ≤ τb := le_max_left _ _
  have hwin : Icc (tz - 2) (tz - 1) ⊆ (limitRowFamily Z φ R none).times := by
    intro s hs
    change s ∈ R.times
    rw [hRt]
    exact (show s ≤ 0 by linarith [hs.2])
  have hC : ∀ a' b' : ℝ, Icc a' b' ⊆ (limitRowFamily Z φ R none).times →
      volume (Icc a' b' \ Iic (0 : ℝ)) = 0 :=
    fun a' b' h => (hconv a' b' (h.trans (limitRowFamily Z φ R none).subset)).1
  have hfin : ∀ᶠ k in atTop, ∀ (s : (limitRowFamily Z φ R (some k)).times)
      (hs : s ≤ (limitRowFamilyPoint (z : R.flow.SpaceTime) a (some k)).time),
      wassersteinOnePrimal ((limitRowFamily Z φ R (some k)).conjugate.probability s)
        ((limitRowFamily Z φ R (some k)).flow.kernelProbability s
          (limitRowFamilyPoint (z : R.flow.SpaceTime) a (some k)).time hs
          (limitRowFamilyPoint (z : R.flow.SpaceTime) a (some k)).point) ≠ ∞ :=
    Eventually.of_forall fun k s hs =>
      (Z (φ k)).slab_wassersteinOnePrimal_ne_top s (a k).time hs (a k).point
  obtain ⟨A₀, hA⟩ := exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt (C := C) hC
    (fun o => (limitRowFamily Z φ R o).conjugate) hconv.conjugateFlowConvergesWithinOnCompacts
    (limitRowFamilyPoint (z : R.flow.SpaceTime) a) ha (a := tz - 2) (b := tz - 1)
    (by linarith) hwin (show tz - 1 < tz by linarith) hfin
  let Tw : ℝ≥0 := (2 - tz).toNNReal
  have hTw : -(Tw : ℝ) ≤ tz - 2 := by
    rw [Real.coe_toNNReal _ (by linarith)]
    linarith
  refine ⟨rowNashFloorConst (Module.finrank ℝ E) Y A₀ Tw τb, ?_⟩
  have hT := ha.tendsto_time
  have hS := (LimitRow.shiftStart_tendsto_atBot Z hlim).comp hφ.tendsto_atTop
  filter_upwards [hA, hT.eventually (lt_mem_nhds (show tz - 1 < tz by linarith)),
    hS.eventually (eventually_le_atBot (tz - 3 - τb))] with k hkA hkt hks
  change (Z (φ k)).shiftStart ≤ _ at hks
  intro τ hτ
  exact (Z (φ k)).slab_nashFloor A₀ Tw (τb := τb) (by linarith) (a k) (r := tz - 2)
    (by linarith) hTw (by linarith) (by linarith) (fun s hs hsr => hkA s hsr.le hs) τ
    ⟨hτ.1, hτ.2.trans (le_max_right _ _)⟩

/-- **`Thm1560RowNashFloorPStarStatement`.** The limit conjugate flow is the kernel of the
singleton pole `x₀`, so `z ∈ P*(x₀; A, -Tm)` and monotonicity give
`d_{W₁}(μ_{∞,b}, ν_{z;b}) < A` at `b = -Tm - 1/2`; the explicit `Lem_conv_P_star` gives
`d_{W₁}(μₖ_s, ν_{aₖ;s}) < A + 1` for `s ≤ -Tm - 1`, and the row floor applies at `r = -Tm - 1`
with `τ̄ = Tm + 1`. The constant depends only on `(n, Y, A, Tm)`. -/
theorem thm1560RowNashFloorPStar : Thm1560RowNashFloorPStarStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ x₀ hx₀ A Tm hbase
  obtain ⟨hφ, hRt, -, -, ⟨h0, hsub⟩, -, -, hconv⟩ := hZ
  have hx₀t : x₀.time = ⟨0, h0⟩ := Subtype.ext hx₀
  have : Subsingleton (R.flow.Slice x₀.time) := by rw [hx₀t]; exact hsub
  refine ⟨rowNashFloorConst (Module.finrank ℝ E) Y (A + 1) (Tm + 1) ((Tm : ℝ) + 1), ?_⟩
  intro z hzP a ha
  obtain ⟨hy, -, hzW⟩ := hzP
  have hy' : (x₀.time : ℝ) - Tm ≤ ((z : R.flow.SpaceTime).time : ℝ) := hy
  have hTm0 : (0 : ℝ) ≤ Tm := Tm.coe_nonneg
  have hkey : ∀ s : ℝ, s ≤ 0 → s ∈ (limitRowFamily Z φ R none).times := fun s hs => by
    change s ∈ R.times
    rw [hRt]
    exact hs
  have hb : (x₀.time : ℝ) - Tm - 1 / 2 ∈ (limitRowFamily Z φ R none).times :=
    hkey _ (by linarith)
  have hwin : Icc ((x₀.time : ℝ) - Tm - 1) ((x₀.time : ℝ) - Tm - 1 / 2) ⊆
      (limitRowFamily Z φ R none).times := fun s hs => hkey s (by linarith [hs.2])
  have hbt : (x₀.time : ℝ) - Tm - 1 / 2 < ((z : R.flow.SpaceTime).time : ℝ) := by linarith
  have hC : ∀ a' b' : ℝ, Icc a' b' ⊆ (limitRowFamily Z φ R none).times →
      volume (Icc a' b' \ Iic (0 : ℝ)) = 0 :=
    fun a' b' h => (hconv a' b' (h.trans (limitRowFamily Z φ R none).subset)).1
  -- the limit distance at `b`
  have hmono := conjugate_kernel_wassersteinOnePrimal_mono R.flow R.conjugate ⟨_, hb⟩
    ⟨_, hbase⟩ (z : R.flow.SpaceTime).time
    (show (x₀.time : ℝ) - Tm - 1 / 2 ≤ (x₀.time : ℝ) - Tm by linarith) hy
    (z : R.flow.SpaceTime).point
  have hconjeq : R.conjugate.probability ⟨_, hbase⟩ = R.flow.kernelProbability ⟨_, hbase⟩
      x₀.time (sub_le_self _ Tm.coe_nonneg) x₀.point :=
    Subtype.ext (R.conjugate.probability_eq_kernel_of_subsingleton x₀.time x₀.point _ _)
  have hLb := hmono.trans_lt (lt_of_eq_of_lt (congrArg (fun ν => wassersteinOnePrimal ν
    (R.flow.kernelProbability ⟨_, hbase⟩ (z : R.flow.SpaceTime).time hy
      (z : R.flow.SpaceTime).point)) hconjeq) hzW)
  have hev := eventually_wassersteinOnePrimal_conjugate_kernel_lt_of_limit_lt (C := C) hC
    (fun o => (limitRowFamily Z φ R o).conjugate) hconv.conjugateFlowConvergesWithinOnCompacts
    (limitRowFamilyPoint (z : R.flow.SpaceTime) a) ha
    (by linarith : (x₀.time : ℝ) - Tm - 1 < (x₀.time : ℝ) - Tm - 1 / 2) hb hwin hbt hLb
  have hT := ha.tendsto_time
  have hS := (LimitRow.shiftStart_tendsto_atBot Z hlim).comp hφ.tendsto_atTop
  have hD : ((A + 1 : ℝ≥0) : ℝ≥0∞) = (A : ℝ≥0∞) + 1 := by
    rw [ENNReal.coe_add, ENNReal.coe_one]
  filter_upwards [hev, hT.eventually (lt_mem_nhds
      (show (x₀.time : ℝ) - Tm - 1 / 4 < ((z : R.flow.SpaceTime).time : ℝ) by linarith)),
    hS.eventually (eventually_le_atBot (-2 * (Tm : ℝ) - 3))] with k hkA hkt hks
  change (Z (φ k)).shiftStart ≤ _ at hks
  intro τ hτ
  refine (Z (φ k)).slab_nashFloor (A + 1) (Tm + 1) (τb := (Tm : ℝ) + 1) (by positivity) (a k)
    (r := (x₀.time : ℝ) - Tm - 1) (by linarith) (by push_cast; linarith) (by linarith)
    (by linarith) (fun s hs hsr => ?_) τ hτ
  rw [hD]
  exact hkA s hsr.le hs

end RicciFlow.Bamler.Structure
