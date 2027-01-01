/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box211Diagonal
import RicciFlow.Bamler.Structure.Box27
import RicciFlow.Bamler.MetricFlow.PairIntrinsicIsometry
import RicciFlow.Bamler.MetricFlow.FutureContinuityRestrict
import RicciFlow.Bamler.MetricFlow.EuclideanFlowTangent

/-! # Theorem 2.14 (N2) for a known limit, closed over the §2.3 Nash child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_more_general_F_limit` (l.666–671),
(N2) with `T_∞ = ∞`; Bamler II, arXiv:2003.07708v2, `synthflow31-arxiv-2.tex`,
`Thm_conv_to_conv_within_cpt_ti` (journal Theorem 6.6).

`box211DiagonalLimitNash_of_children` proves `Box211DiagonalLimitNashStatement` over:

* `Box27RowNashStatement` (box #2's child, `Box27.lean`): (N2) in the setting of §2.3;
* `Box210NullEveryStatement` (box #3's child, `Box210.lean`): `ν_{x;s}(𝒮*) = 0`;
* `Box211LimitNashBasedStatement` (new, here): for a limit `Q_{<0}` of a pair `Q` over
  `(-∞, 0]` with a singleton slice at `0`, `𝒩_{x_∞}(τ) = 𝒩_{x'_∞}(τ)`.

The glue is proved, with no subsequence: the window closeness is, by journal Theorem 6.6
(`exists_convergesWithinOnCompacts_increasing`), convergence on compact time-intervals of
`(-∞, 0)` within ONE correspondence of the rows and `Q_{<0} = Q|_{(-∞,0)}`; with it the rows and
`Q_{<0}` form a `NoncollapsedRFLimit n Y τ₀' ⊤`. The windows of `Q_{<0}` are those of `Q` up to
the identity pair isometry `MetricFlowPair.restrictRestrictIsometry`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal

namespace Bamler.MetricFlowPair

universe u

variable {I J K : Set ℝ}

/-- The intrinsic distance to a twice-restricted pair is the distance to the once-restricted
pair. -/
theorem fDistance_restrict_restrict_right {L : Set ℝ} (R : MetricFlowPair.{u} K)
    (P : MetricFlowPair.{u} I) (h₁ : J ⊆ I) (h₂ : K ⊆ J) (hL : L ⊆ K ∩ P.times) :
    fDistance R ((P.restrict h₁).restrict h₂) L = fDistance R (P.restrict (h₂.trans h₁)) L :=
  (restrictRestrictIsometry P h₁ h₂).fDistance_eq_right hL R

end Bamler.MetricFlowPair

namespace RicciFlow.Bamler.Structure

/-- `(-∞, 0) ⊆ (-∞, 0]`. -/
theorem limitTimes_top_subset_Iic_zero : limitTimes ⊤ ⊆ Iic (0 : ℝ) :=
  fun _ ht => ht.1.le

/-- **Child: the Nash entropy at the added final point is the based Nash entropy of `Q`**
(Bamler III, l.646–648 and l.670, `ν_{x_max;t} = μ_{∞,t}`; Bamler II, Theorem 9.12(f) and the
reproduction formula). Let `Q` be a fully defined, future continuous, `H_n`-concentrated pair over
`(-∞, 0]` whose slice at `0` is one point `x'_∞`, and let `L` be a §2.3 limit with `T_∞ = ∞` whose
limit pair is `Q|_{(-∞,0)}`. Then `𝒩_{x_∞}(τ) = 𝒩_{x'_∞}(τ)` for every `τ > 0`.

*Why true.* Both sides are non-junk (`-τ, -τ/2 < 0` are times of both pairs). (i) `μ_{0}` is a
probability measure on the one-point slice, so `μ_0 = δ_{x'_∞}` and the reproduction formula of
the conjugate heat flow gives `μ_{-τ} = ν_{x'_∞;-τ}`. (ii) The regular charts at negative times
are the same for `Q` and `Q|_{(-∞,0)}` (conditions (2)–(5) only involve the flow restricted to
subintervals of the chart times; a chart of `Q` is cut to negative times), so the regular slices
and the kernel densities `K(y; z)`, `y` at a time `< 0`, agree. (iii) At `z ∈ ℛ_{-τ}`, by
`ν_{x'_∞;-τ} = ∫ ν_{y;-τ} dν_{x'_∞;-τ/2}(y)` and Fubini, `K(x'_∞; z) = ∫ K(y; z) dμ_{-τ/2}(y)`
for `g_{-τ}`-almost every `z`, hence `μ_{-τ}`-almost every `z ∈ ℛ_{-τ}` (condition (5) makes
`μ_{-τ}` absolutely continuous there). So the two integrands agree `μ_{-τ}`-a.e. on `ℛ_{-τ}`. -/
def Box211LimitNashBasedStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤)
    (Q : MetricFlowPair.{0} (Iic (0 : ℝ))) (hQ : Q.HasSingletonSlice 0),
    Q.IsFullyDefinedOn (Iic 0) → Q.flow.IsFutureContinuous →
    Q.flow.IsHConcentrated (bamlerHn n) → L.limit = Q.restrict limitTimes_top_subset_Iic_zero →
    ∀ τ : ℝ, 0 < τ → L.limitNash τ = Q.basedNash n hQ τ

/-- A window `[a, b] ⊆ (-∞, 0)` lies in a nondegenerate window `[a', b']` with `b' < 0`. -/
theorem exists_Icc_superset_of_subset_limitTimes_top {a b : ℝ} (hab : Icc a b ⊆ limitTimes ⊤) :
    ∃ a' b' : ℝ, a' < b' ∧ b' < 0 ∧ Icc a b ⊆ Icc a' b' := by
  rcases le_or_gt a b with h | h
  · exact ⟨a - 1, b, by linarith, (hab ⟨h, le_rfl⟩).1, Icc_subset_Icc (by linarith) le_rfl⟩
  · refine ⟨-2, -1, by norm_num, by norm_num, ?_⟩
    rw [Icc_eq_empty (not_le.2 h)]
    exact empty_subset _

/-- Eventually a compact window of `(-∞, 0)` lies in `(-T_k, 0)`, when `T_k → ∞`. -/
theorem eventually_Icc_subset_limitTimes {T : ℕ → ℝ≥0∞} (hT : Tendsto T atTop (𝓝 ⊤)) {a b : ℝ}
    (hb : b < 0) : ∀ᶠ k in atTop, Icc a b ⊆ limitTimes (T k) := by
  filter_upwards [hT.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := -a)))] with k hk
  exact fun t ht => ⟨ht.2.trans_lt hb, (ENNReal.ofReal_le_ofReal (by linarith [ht.1])).trans_lt hk⟩

/-- **Theorem 2.14 (N2) for a known limit `Q`, closed over the §2.3 children.** -/
theorem box211DiagonalLimitNash_of_children (hrow : Box27RowNashStatement)
    (hnull : Box210NullEveryStatement) (hid : Box211LimitNashBasedStatement) :
    Box211DiagonalLimitNashStatement := by
  intro n _ S Y τ₀' hT hτ₀ hτ₀T hY Q hQ hfull hfc hH hclose τ hτ
  set hsub := limitTimes_top_subset_Iic_zero
  set P : MetricFlowPair.{0} (limitTimes ⊤) := Q.restrict hsub with hP
  have hlim : ∀ (k : ℕ) (a b : ℝ) (hab : Icc a b ⊆ limitTimes ⊤) (ε : ℝ≥0∞), 0 < ε →
      ∀ᶠ m in atTop, ∃ h : Icc a b ⊆ limitTimes (S.T m),
        fDistance ((pairFamily S ⊤ P (some m)).restrict h) ((pairFamily S ⊤ P none).restrict hab)
          ((fun _ => (∅ : Set ℝ)) k ∩ Icc a b) < ε := by
    intro _ a b hab ε hε
    obtain ⟨a', b', hab', hb', hW⟩ := exists_Icc_superset_of_subset_limitTimes_top hab
    filter_upwards [eventually_Icc_subset_limitTimes hT hb', hclose a' b' hab' hb' ε hε]
      with m hm hd
    refine ⟨hW.trans hm, ?_⟩
    have h1 := (fDistance_restrict_le_of_subset (S.pair m) Q hm (Icc_subset_Iic_zero hb') hW
      measurableSet_Icc ∅).trans_lt (hd hm)
    change fDistance ((S.pair m).restrict (hW.trans hm)) ((Q.restrict hsub).restrict hab)
      (∅ ∩ Icc a b) < ε
    rw [fDistance_restrict_restrict_right _ Q hsub hab (by rw [empty_inter]; exact empty_subset _)]
    exact h1
  obtain ⟨C, -, -, -, hconv⟩ := exists_convergesWithinOnCompacts_increasing (pairFamily S ⊤ P)
    (limitTimes_ordConnected ⊤) (fun _ => ∅) monotone_const hlim
  let L : NoncollapsedRFLimit n Y τ₀' ⊤ :=
    { toSmoothSeq := S
      Tinf_pos := ENNReal.zero_lt_top
      T_tendsto := hT
      limit := P
      fullyDefined := fun t ht => ⟨ht, hfull (hsub ht)⟩
      futureContinuous := fun t =>
        IsFutureContinuousAt.restrict Q.flow inter_subset_right t (hfc _)
      hConcentrated := IsHConcentrated.restrict Q.flow hH inter_subset_right
      C := C
      J := ∅
      converges := hconv 0
      τ₀_pos := hτ₀
      τ₀_lt := hτ₀T
      noncollapsed := hY }
  have hS := box210Setting L
  have hIn := L.pairFamily_nontrivial
  have h := hrow L hS hIn (hnull L hS hIn) τ hτ ENNReal.ofReal_lt_top
  rwa [hid L Q hQ hfull hfc hH rfl τ hτ] at h

end RicciFlow.Bamler.Structure
