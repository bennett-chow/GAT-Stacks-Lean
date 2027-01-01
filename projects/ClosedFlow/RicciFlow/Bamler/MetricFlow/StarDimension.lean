/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicBall
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.OuterMeasure.OfFunction
import Mathlib.Topology.Order.Monotone
import RicciFlow.Analysis.SpecialFunctions.SmallRadiusLimits
/-! # Star-Hausdorff measure and star-Hausdorff dimension of metric flows

Bamler journal Definition 3.30 (arXiv source: the unlabeled definition after
`Prop_basic_parab_nbhd`). Covers use the two-sided P-star balls `P*(x;r) = P*(x;r,-r²,r²)`
of journal Definition 3.28, so a ball of radius `r` has parabolic size `r`.

The printed formula takes `lim inf_{r → ∞}` of the infimal cover sums. That limit is
degenerate (see `StarDimensionExamples`); the intended limit is `r → 0`, as for the
Euclidean Hausdorff measure. Here the scale-`δ` content is the outer measure
`OuterMeasure.boundedBy` of the one-ball cost `r ^ d`, so countable subadditivity is
automatic, and `starHausdorffContent_eq_iInf` proves it equals the printed infimum over
countable covers. Countable covers include finite ones, so `H*⁰` of a finite set is finite.
The measure is the supremum over `δ > 0`, equal to the limit `δ → 0⁺`
(`tendsto_starHausdorffContent`).
-/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-- Bamler's two-sided P-star ball `P*(x;r)` as a total set function: the ball
`parabolicBall` when its base time `t(x) - r²` lies in `I`, and empty otherwise. -/
def starBall (x : F.SpaceTime) (r : ℝ≥0) : Set F.SpaceTime :=
  ⋃ hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I, F.parabolicBall x r hb

variable {F}

/-- A defined total ball is the source P-star ball. -/
theorem starBall_eq_parabolicBall {x : F.SpaceTime} {r : ℝ≥0}
    (hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) : F.starBall x r = F.parabolicBall x r hb :=
  iSup_pos hb

/-- An undefined total ball is empty. -/
theorem starBall_eq_empty {x : F.SpaceTime} {r : ℝ≥0}
    (hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∉ I) : F.starBall x r = ∅ :=
  iUnion_eq_empty.2 fun h => (hb h).elim

/-- A defined ball of positive radius contains its center. -/
theorem mem_starBall_self {x : F.SpaceTime} {r : ℝ≥0} (hr : 0 < r)
    (hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) : x ∈ F.starBall x r :=
  mem_iUnion.2 ⟨hb, F.mem_parabolicNeighborhood_self x r (r ^ 2) (r ^ 2) hr hb⟩

/-- Points of a P-star ball of radius `r` lie in the time window `[t - r², t + r²]`. -/
theorem time_mem_Icc_of_mem_starBall {x y : F.SpaceTime} {r : ℝ≥0}
    (hy : y ∈ F.starBall x r) :
    (y.time : ℝ) ∈ Icc ((x.time : ℝ) - (r : ℝ) ^ 2) ((x.time : ℝ) + (r : ℝ) ^ 2) := by
  obtain ⟨hb, hl, hu, -⟩ := mem_iUnion.1 hy
  have hl' : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ y.time := hl
  simp only [NNReal.coe_pow] at hl' hu
  exact ⟨hl', hu⟩

/-- Total balls increase with the radius whenever the larger ball is defined. -/
theorem starBall_mono {x : F.SpaceTime} {r₁ r₂ : ℝ≥0} (hr : r₁ ≤ r₂)
    (hb : (x.time : ℝ) - (r₂ ^ 2 : ℝ≥0) ∈ I) : F.starBall x r₁ ⊆ F.starBall x r₂ := by
  intro y hy
  obtain ⟨hb₁, hy⟩ := mem_iUnion.1 hy
  rw [starBall_eq_parabolicBall hb]
  exact F.parabolicNeighborhood_mono x hr (pow_le_pow_left₀ bot_le hr 2)
    (pow_le_pow_left₀ bot_le hr 2) hb₁ hb hy

variable (F)

/-- A center-radius pair usable in a star-Hausdorff cover at scale `δ`: the radius is
positive and at most `δ`, and the P-star ball is defined. -/
def IsStarCoverBall (δ : ℝ≥0) (p : F.SpaceTime × ℝ≥0) : Prop :=
  0 < p.2 ∧ p.2 ≤ δ ∧ (p.1.time : ℝ) - (p.2 ^ 2 : ℝ≥0) ∈ I

/-- The least cost `r ^ d` of one admissible P-star ball of radius at most `δ`
containing `U`; it is `∞` if there is no such ball. -/
noncomputable def starBallCost (d δ : ℝ≥0) (U : Set F.SpaceTime) : ℝ≥0∞ :=
  ⨅ (p : F.SpaceTime × ℝ≥0) (_ : F.IsStarCoverBall δ p) (_ : U ⊆ F.starBall p.1 p.2),
    (p.2 : ℝ≥0∞) ^ (d : ℝ)

/-- The scale-`δ` star-Hausdorff content: the infimum of `∑ rᵢ ^ d` over countable covers
by defined P-star balls `P*(xᵢ;rᵢ)` with `0 < rᵢ ≤ δ` (`starHausdorffContent_eq_iInf`). -/
noncomputable def starHausdorffContent (d δ : ℝ≥0) : OuterMeasure F.SpaceTime :=
  OuterMeasure.boundedBy (F.starBallCost d δ)

/-- Bamler's `d`-dimensional star-Hausdorff measure `H*ᵈ`, with the corrected limit
`δ → 0⁺` of the scale-`δ` contents (`starHausdorffMeasure_eq_liminf`). -/
noncomputable def starHausdorffMeasure (d : ℝ≥0) : OuterMeasure F.SpaceTime :=
  ⨆ (δ : ℝ≥0) (_ : 0 < δ), F.starHausdorffContent d δ

/-- Bamler's star-Hausdorff dimension `inf {d ≥ 0 : H*ᵈ(S) < ∞}`, valued in `[0, ∞]`. -/
noncomputable def starHausdorffDim (S : Set F.SpaceTime) : ℝ≥0∞ :=
  ⨅ (d : ℝ≥0) (_ : F.starHausdorffMeasure d S < ∞), (d : ℝ≥0∞)

variable {F}

/-- An admissible ball containing `U` bounds the one-ball cost of `U`. -/
theorem starBallCost_le {d δ : ℝ≥0} {U : Set F.SpaceTime} {p : F.SpaceTime × ℝ≥0}
    (hp : F.IsStarCoverBall δ p) (hU : U ⊆ F.starBall p.1 p.2) :
    F.starBallCost d δ U ≤ (p.2 : ℝ≥0∞) ^ (d : ℝ) :=
  iInf₂_le_of_le p hp (iInf_le _ hU)

/-- An admissible ball has content at most its cost `r ^ d`. -/
theorem starHausdorffContent_starBall_le {d δ : ℝ≥0} {p : F.SpaceTime × ℝ≥0}
    (hp : F.IsStarCoverBall δ p) :
    F.starHausdorffContent d δ (F.starBall p.1 p.2) ≤ (p.2 : ℝ≥0∞) ^ (d : ℝ) :=
  (OuterMeasure.boundedBy_le _).trans (starBallCost_le hp subset_rfl)

/-- Every countable admissible cover bounds the content by its cost. -/
theorem starHausdorffContent_le_tsum {d δ : ℝ≥0} {S : Set F.SpaceTime}
    {C : Set (F.SpaceTime × ℝ≥0)} (hC : C.Countable) (hadm : ∀ p ∈ C, F.IsStarCoverBall δ p)
    (hS : S ⊆ ⋃ p ∈ C, F.starBall p.1 p.2) :
    F.starHausdorffContent d δ S ≤ ∑' p : C, ((p : F.SpaceTime × ℝ≥0).2 : ℝ≥0∞) ^ (d : ℝ) :=
  calc
    _ ≤ F.starHausdorffContent d δ (⋃ p ∈ C, F.starBall p.1 p.2) := measure_mono hS
    _ ≤ ∑' p : C, F.starHausdorffContent d δ (F.starBall (p : F.SpaceTime × ℝ≥0).1 p.1.2) :=
      measure_biUnion_le _ hC _
    _ ≤ _ := ENNReal.tsum_le_tsum fun p => starHausdorffContent_starBall_le (hadm p p.2)

/-- Every finite admissible cover bounds the content by its cost. -/
theorem starHausdorffContent_le_sum {d δ : ℝ≥0} {S : Set F.SpaceTime}
    (C : Finset (F.SpaceTime × ℝ≥0)) (hadm : ∀ p ∈ C, F.IsStarCoverBall δ p)
    (hS : S ⊆ ⋃ p ∈ C, F.starBall p.1 p.2) :
    F.starHausdorffContent d δ S ≤ ∑ p ∈ C, (p.2 : ℝ≥0∞) ^ (d : ℝ) := by
  refine (starHausdorffContent_le_tsum C.countable_toSet hadm (by simpa using hS)).trans ?_
  exact (Finset.tsum_subtype' C fun p : F.SpaceTime × ℝ≥0 => (p.2 : ℝ≥0∞) ^ (d : ℝ)).le

/-- The content is the printed infimum over countable covers by admissible P-star balls. -/
theorem starHausdorffContent_eq_iInf (d δ : ℝ≥0) (S : Set F.SpaceTime) :
    F.starHausdorffContent d δ S =
      ⨅ (C : Set (F.SpaceTime × ℝ≥0)) (_ : C.Countable) (_ : ∀ p ∈ C, F.IsStarCoverBall δ p)
        (_ : S ⊆ ⋃ p ∈ C, F.starBall p.1 p.2),
        ∑' p : C, ((p : F.SpaceTime × ℝ≥0).2 : ℝ≥0∞) ^ (d : ℝ) := by
  apply le_antisymm
  · exact le_iInf fun C => le_iInf fun hC => le_iInf fun hadm => le_iInf fun hS =>
      starHausdorffContent_le_tsum hC hadm hS
  rw [starHausdorffContent, OuterMeasure.boundedBy_apply]
  refine le_iInf fun t => le_iInf fun ht => ?_
  set c : ℕ → ℝ≥0∞ := fun n => ⨆ _ : (t n).Nonempty, F.starBallCost d δ (t n) with hc
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt => ?_
  obtain ⟨ε', hε'pos, hε'sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  have hchoice : ∀ n : {n : ℕ // (t n).Nonempty}, ∃ p : F.SpaceTime × ℝ≥0,
      F.IsStarCoverBall δ p ∧ t n ⊆ F.starBall p.1 p.2 ∧
        (p.2 : ℝ≥0∞) ^ (d : ℝ) < c n + ε' n := by
    intro n
    have hcn : c n = F.starBallCost d δ (t n) := iSup_pos n.2
    have hfin : c n ≠ ∞ := ne_top_of_le_ne_top hlt.ne (ENNReal.le_tsum (f := c) n)
    have hlt' : F.starBallCost d δ (t n) < c n + ε' n := by
      rw [← hcn]
      exact ENNReal.lt_add_right hfin (ENNReal.coe_ne_zero.2 (hε'pos n).ne')
    obtain ⟨p, hp⟩ := iInf_lt_iff.1 hlt'
    obtain ⟨hadm, hp⟩ := iInf_lt_iff.1 hp
    obtain ⟨hsub, hp⟩ := iInf_lt_iff.1 hp
    exact ⟨p, hadm, hsub, hp⟩
  choose g hgadm hgsub hgcost using hchoice
  have hcover : S ⊆ ⋃ p ∈ range g, F.starBall p.1 p.2 := by
    intro y hy
    obtain ⟨n, hn⟩ := mem_iUnion.1 (ht hy)
    exact mem_biUnion (mem_range_self ⟨n, ⟨y, hn⟩⟩) (hgsub ⟨n, ⟨y, hn⟩⟩ hn)
  have hadm : ∀ p ∈ range g, F.IsStarCoverBall δ p := by
    rintro _ ⟨n, rfl⟩
    exact hgadm n
  calc
    _ ≤ ∑' p : range g, ((p : F.SpaceTime × ℝ≥0).2 : ℝ≥0∞) ^ (d : ℝ) :=
      iInf₂_le_of_le (range g) (countable_range g) (iInf₂_le hadm hcover)
    _ ≤ ∑' n : {n : ℕ // (t n).Nonempty}, ((g n).2 : ℝ≥0∞) ^ (d : ℝ) :=
      ENNReal.tsum_le_tsum_comp_of_surjective (f := rangeFactorization g)
        rangeFactorization_surjective
        (fun p : range g => ((p : F.SpaceTime × ℝ≥0).2 : ℝ≥0∞) ^ (d : ℝ))
    _ ≤ ∑' n : {n : ℕ // (t n).Nonempty}, (c n + ε' n) :=
      ENNReal.tsum_le_tsum fun n => (hgcost n).le
    _ ≤ ∑' n : ℕ, (c n + ε' n) :=
      ENNReal.tsum_comp_le_tsum_of_injective Subtype.coe_injective
        (fun n : ℕ => c n + ε' n)
    _ = ∑' n, c n + ∑' n, (ε' n : ℝ≥0∞) := ENNReal.tsum_add
    _ ≤ ∑' n, c n + ε := by gcongr

/-- Contents increase as the scale decreases. -/
theorem starHausdorffContent_anti (d : ℝ≥0) {δ₁ δ₂ : ℝ≥0} (h : δ₁ ≤ δ₂) :
    F.starHausdorffContent d δ₂ ≤ F.starHausdorffContent d δ₁ := by
  refine OuterMeasure.le_boundedBy.2 fun U => (OuterMeasure.boundedBy_le U).trans ?_
  exact iInf_mono fun p => iInf_mono' fun hp => ⟨⟨hp.1, hp.2.1.trans h, hp.2.2⟩, le_rfl⟩

/-- The star-Hausdorff measure of a set is the supremum of its contents at positive scales. -/
theorem starHausdorffMeasure_apply (d : ℝ≥0) (S : Set F.SpaceTime) :
    F.starHausdorffMeasure d S = ⨆ (δ : ℝ≥0) (_ : 0 < δ), F.starHausdorffContent d δ S := by
  simp only [starHausdorffMeasure, OuterMeasure.iSup_apply]

/-- Each positive-scale content is below the star-Hausdorff measure. -/
theorem starHausdorffContent_le_starHausdorffMeasure (d : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ)
    (S : Set F.SpaceTime) :
    F.starHausdorffContent d δ S ≤ F.starHausdorffMeasure d S := by
  rw [starHausdorffMeasure_apply]
  exact le_iSup₂_of_le δ hδ le_rfl

/-- The star-Hausdorff measure is the limit of the contents as the scale tends to `0⁺`. -/
theorem tendsto_starHausdorffContent (d : ℝ≥0) (S : Set F.SpaceTime) :
    Tendsto (fun δ : ℝ≥0 => F.starHausdorffContent d δ S) (𝓝[>] 0)
      (𝓝 (F.starHausdorffMeasure d S)) := by
  have hanti : Antitone fun δ : ℝ≥0 => F.starHausdorffContent d δ S :=
    fun _ _ h => starHausdorffContent_anti d h S
  convert hanti.tendsto_nhdsGT (0 : ℝ≥0) using 2
  rw [starHausdorffMeasure_apply, sSup_image]
  rfl

/-- The source's `lim inf` over shrinking scales gives the star-Hausdorff measure. -/
theorem starHausdorffMeasure_eq_liminf (d : ℝ≥0) (S : Set F.SpaceTime) :
    F.starHausdorffMeasure d S =
      liminf (fun δ : ℝ≥0 => F.starHausdorffContent d δ S) (𝓝[>] 0) :=
  (tendsto_starHausdorffContent d S).liminf_eq.symm

/-- Raising the exponent from `d` to `d'` costs at most the factor `δ ^ (d' - d)`. -/
theorem starHausdorffContent_le_rpow_mul {d d' δ : ℝ≥0} (hdd' : d ≤ d') (hδ : 0 < δ)
    (S : Set F.SpaceTime) :
    F.starHausdorffContent d' δ S ≤
      (δ : ℝ≥0∞) ^ ((d' : ℝ) - d) * F.starHausdorffContent d δ S := by
  have hexp : (0 : ℝ) ≤ (d' : ℝ) - d := sub_nonneg.2 (by exact_mod_cast hdd')
  have hc0 : (δ : ℝ≥0∞) ^ ((d' : ℝ) - d) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.coe_pos.2 hδ) ENNReal.coe_ne_top).ne'
  have hctop : (δ : ℝ≥0∞) ^ ((d' : ℝ) - d) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hexp ENNReal.coe_ne_top
  have key : F.starHausdorffContent d' δ ≤
      ((δ : ℝ≥0∞) ^ ((d' : ℝ) - d)) • F.starHausdorffContent d δ := by
    rw [starHausdorffContent, starHausdorffContent, OuterMeasure.smul_boundedBy hctop]
    refine OuterMeasure.le_boundedBy.2 fun U => (OuterMeasure.boundedBy_le U).trans ?_
    simp only [Pi.smul_apply, smul_eq_mul, starBallCost, ENNReal.mul_iInf_of_ne hc0 hctop]
    refine iInf_mono fun p => iInf_mono fun hp => iInf_mono fun _ => ?_
    have hp0 : (p.2 : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hp.1.ne'
    calc
      (p.2 : ℝ≥0∞) ^ (d' : ℝ) = (p.2 : ℝ≥0∞) ^ ((d' : ℝ) - d) * (p.2 : ℝ≥0∞) ^ (d : ℝ) := by
        rw [← ENNReal.rpow_add _ _ hp0 ENNReal.coe_ne_top, sub_add_cancel]
      _ ≤ (δ : ℝ≥0∞) ^ ((d' : ℝ) - d) * (p.2 : ℝ≥0∞) ^ (d : ℝ) :=
        mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 hp.2.1) hexp) _
  exact key S

/-- A finite `H*ᵈ` measure forces zero `H*ᵈ'` measure for every larger exponent. -/
theorem starHausdorffMeasure_eq_zero_of_lt_top {d d' : ℝ≥0} {S : Set F.SpaceTime}
    (hS : F.starHausdorffMeasure d S < ∞) (hdd' : d < d') :
    F.starHausdorffMeasure d' S = 0 := by
  have hexp : (0 : ℝ) < (d' : ℝ) - d := sub_pos.2 (by exact_mod_cast hdd')
  have hlim : Tendsto (fun δ : ℝ≥0 => (δ : ℝ≥0∞) ^ ((d' : ℝ) - d) * F.starHausdorffMeasure d S)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (tendsto_coe_rpow_nhdsGT_zero hexp) (Or.inr hS.ne)
  rw [starHausdorffMeasure_apply]
  refine le_antisymm (iSup₂_le fun η hη => ?_) bot_le
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ
  calc
    F.starHausdorffContent d' η S ≤ F.starHausdorffContent d' δ S :=
      starHausdorffContent_anti d' hδ.2.le S
    _ ≤ (δ : ℝ≥0∞) ^ ((d' : ℝ) - d) * F.starHausdorffContent d δ S :=
      starHausdorffContent_le_rpow_mul hdd'.le hδ.1 S
    _ ≤ _ := mul_le_mul' le_rfl (starHausdorffContent_le_starHausdorffMeasure d hδ.1 S)

/-- A finite `H*ᵈ` measure bounds the star-Hausdorff dimension by `d`. -/
theorem starHausdorffDim_le_of_lt_top {d : ℝ≥0} {S : Set F.SpaceTime}
    (hS : F.starHausdorffMeasure d S < ∞) : F.starHausdorffDim S ≤ d :=
  iInf₂_le d hS

/-- Exponents below the dimension have infinite star-Hausdorff measure. -/
theorem starHausdorffMeasure_eq_top_of_lt_starHausdorffDim {d : ℝ≥0} {S : Set F.SpaceTime}
    (hd : (d : ℝ≥0∞) < F.starHausdorffDim S) : F.starHausdorffMeasure d S = ∞ := by
  by_contra h
  exact (starHausdorffDim_le_of_lt_top (lt_top_iff_ne_top.2 h)).not_gt hd

/-- Exponents above the dimension have zero star-Hausdorff measure. -/
theorem starHausdorffMeasure_eq_zero_of_starHausdorffDim_lt {d : ℝ≥0} {S : Set F.SpaceTime}
    (hd : F.starHausdorffDim S < d) : F.starHausdorffMeasure d S = 0 := by
  obtain ⟨d₀, hd₀⟩ := iInf_lt_iff.1 hd
  obtain ⟨hfin, hlt⟩ := iInf_lt_iff.1 hd₀
  exact starHausdorffMeasure_eq_zero_of_lt_top hfin (by exact_mod_cast hlt)

/-- If every exponent below `D` gives infinite measure, the dimension is at least `D`. -/
theorem le_starHausdorffDim {D : ℝ≥0∞} {S : Set F.SpaceTime}
    (h : ∀ d : ℝ≥0, (d : ℝ≥0∞) < D → F.starHausdorffMeasure d S = ∞) :
    D ≤ F.starHausdorffDim S := by
  refine le_iInf₂ fun d hd => ?_
  by_contra hlt
  exact hd.ne (h d (not_le.1 hlt))

/-- The star-Hausdorff dimension is monotone. -/
theorem starHausdorffDim_mono {S T : Set F.SpaceTime} (hST : S ⊆ T) :
    F.starHausdorffDim S ≤ F.starHausdorffDim T :=
  le_iInf₂ fun _ hd => starHausdorffDim_le_of_lt_top ((measure_mono hST).trans_lt hd)

/-- The empty set has zero star-Hausdorff measure. -/
theorem starHausdorffMeasure_empty (d : ℝ≥0) : F.starHausdorffMeasure d ∅ = 0 :=
  measure_empty

/-- The empty set has star-Hausdorff dimension zero. -/
theorem starHausdorffDim_empty : F.starHausdorffDim (∅ : Set F.SpaceTime) = 0 :=
  nonpos_iff_eq_zero.1 (by
    simpa using starHausdorffDim_le_of_lt_top (F := F) (d := 0) (S := ∅)
      (by simp))

/-- The star-Hausdorff dimension of a countable union is the supremum of the dimensions. -/
theorem starHausdorffDim_iUnion (S : ℕ → Set F.SpaceTime) :
    F.starHausdorffDim (⋃ n, S n) = ⨆ n, F.starHausdorffDim (S n) := by
  refine le_antisymm ?_ (iSup_le fun n => starHausdorffDim_mono (subset_iUnion S n))
  by_contra hlt
  obtain ⟨r, hr₁, hr₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (not_le.1 hlt)
  have hzero : F.starHausdorffMeasure r (⋃ n, S n) = 0 :=
    measure_iUnion_null fun n =>
      starHausdorffMeasure_eq_zero_of_starHausdorffDim_lt ((le_iSup _ n).trans_lt hr₁)
  exact (starHausdorffDim_le_of_lt_top (hzero.trans_lt ENNReal.zero_lt_top)).not_gt hr₂

end Bamler.MetricFlow
