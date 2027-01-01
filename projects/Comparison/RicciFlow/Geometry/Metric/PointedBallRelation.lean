/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! Based compact-ball isometries from vanishing distortion of local relations. -/

noncomputable section

open Set Filter
open scoped Topology

namespace Metric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Both projections cover their closed balls. Witnesses may lie outside them, which permits
restriction to smaller observation radii in the presence of additive errors. -/
structure BallCorrespondence (q : X) (p : Y) (R δ : ℝ) where
  rel : X → Y → Prop
  center : rel q p
  distortion : ∀ {x a y b}, rel x a → rel y b → |dist x y - dist a b| ≤ δ
  cover_left : ∀ x ∈ closedBall q R, ∃ y, rel x y
  cover_right : ∀ y ∈ closedBall p R, ∃ x, rel x y

namespace BallCorrespondence

/-- Thicken a relation with dense projections to a correspondence covering the full closed balls. -/
def ofDense {q : X} {p : Y} {R δ : ℝ} (hδ : 0 ≤ δ) (S : X → Y → Prop)
    (hc : ∃ a b, S a b ∧ dist q a ≤ δ ∧ dist p b ≤ δ)
    (hd : ∀ {x a y b}, S x a → S y b → |dist x y - dist a b| ≤ δ)
    (hl : ∀ x ∈ closedBall q R, ∃ a b, S a b ∧ dist x a ≤ δ)
    (hr : ∀ y ∈ closedBall p R, ∃ a b, S a b ∧ dist y b ≤ δ) :
    BallCorrespondence q p R (5 * δ) where
  rel x y := ∃ a b, S a b ∧ dist x a ≤ δ ∧ dist y b ≤ δ
  center := hc
  distortion := by
    rintro x u y v ⟨a, b, hab, hxa, hub⟩ ⟨c, d, hcd, hyc, hvd⟩
    have h₁ := dist_dist_dist_le x y a c
    have h₂ := dist_dist_dist_le u v b d
    rw [Real.dist_eq] at h₁ h₂
    have h₃ := abs_le.mp (hd hab hcd)
    have h₄ := abs_le.mp h₁
    have h₅ := abs_le.mp h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  cover_left := by
    intro x hx
    obtain ⟨a, b, hab, hxa⟩ := hl x hx
    exact ⟨b, a, b, hab, hxa, (dist_self _).le.trans hδ⟩
  cover_right := by
    intro y hy
    obtain ⟨a, b, hab, hyb⟩ := hr y hy
    exact ⟨a, a, b, hab, (dist_self _).le.trans hδ, hyb⟩

private theorem exists_ultrafilter_limit [ProperSpace Y] (U : Ultrafilter ℕ)
    (z : ℕ → Y) (p : Y) {b : ℝ} (hz : ∀ᶠ i in (U : Filter ℕ), dist (z i) p ≤ b) :
    ∃ a, Tendsto z U (𝓝 a) := by
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall p b).ultrafilter_le_nhds' (U.map z) hz
  exact ⟨a, ha⟩

/-- Vanishing-error correspondences between fixed proper spaces identify the entire closed balls,
including the marked centers, with the exact prescribed radius. -/
theorem exists_isometryEquiv [ProperSpace X] [ProperSpace Y] {q : X} {p : Y}
    {R : ℝ} (hR : 0 ≤ R) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (C : ∀ i, BallCorrespondence q p R (δ i)) :
    ∃ e : closedBall q R ≃ᵢ closedBall p R,
      (e ⟨q, mem_closedBall_self hR⟩).val = p := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hδU := hδ.mono_left hU
  choose F hF using fun (x : closedBall q R) i => (C i).cover_left x x.property
  have hcompact (x : closedBall q R) : ∃ y, Tendsto (F x) U (𝓝 y) := by
    apply exists_ultrafilter_limit U _ p (b := R + 1)
    filter_upwards [hU (hδ.eventually_lt_const zero_lt_one)] with i hi
    have hd := (abs_le.mp ((C i).distortion (hF x i) (C i).center)).1
    have hm : dist x.val q ≤ R := x.property
    linarith
  choose f hf using hcompact
  have hiso (x y : closedBall q R) : dist (f x) (f y) = dist x y := by
    have he := le_of_tendsto_of_tendsto
      ((tendsto_const_nhds (x := dist x y)).sub ((hf x).dist (hf y))).abs hδU
      (Eventually.of_forall fun i => (C i).distortion (hF x i) (hF y i))
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp he)).symm
  have hrad (x : closedBall q R) : dist (f x) p = dist x.val q := by
    have he := le_of_tendsto_of_tendsto
      ((tendsto_const_nhds (x := dist x.val q)).sub ((hf x).dist (tendsto_const_nhds (x := p)))).abs
      hδU (Eventually.of_forall fun i => (C i).distortion (hF x i) (C i).center)
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp he)).symm
  let g (x : closedBall q R) : closedBall p R := ⟨f x, (hrad x).trans_le x.property⟩
  have hg : Isometry g := Isometry.of_dist_eq hiso
  have hsur : Function.Surjective g := by
    intro y
    choose v hv using fun i => (C i).cover_right y y.property
    obtain ⟨x, hx⟩ : ∃ x, Tendsto v U (𝓝 x) := by
      apply exists_ultrafilter_limit U v q (b := R + 1)
      filter_upwards [hU (hδ.eventually_lt_const zero_lt_one)] with i hi
      have hd := (abs_le.mp ((C i).distortion (hv i) (C i).center)).2
      have hm : dist y.val p ≤ R := y.property
      linarith
    have hrr := le_of_tendsto_of_tendsto
      (((hx.dist (tendsto_const_nhds (x := q))).sub (tendsto_const_nhds (x := dist y.val p))).abs)
      hδU (Eventually.of_forall fun i => (C i).distortion (hv i) (C i).center)
    let a : closedBall q R := ⟨x, (sub_eq_zero.mp (abs_nonpos_iff.mp hrr)).trans_le y.property⟩
    refine ⟨a, Subtype.ext (dist_le_zero.mp ?_)⟩
    have he := le_of_tendsto_of_tendsto
      ((((tendsto_const_nhds (x := x)).dist hx).sub
        ((hf a).dist (tendsto_const_nhds (x := y.val)))).abs)
      hδU (Eventually.of_forall fun i => (C i).distortion (hF a i) (hv i))
    simpa only [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] using he
  refine ⟨⟨Equiv.ofBijective g ⟨hg.injective, hsur⟩, hg⟩, dist_eq_zero.mp ?_⟩
  exact (hrad ⟨q, mem_closedBall_self hR⟩).trans (dist_self _)

end BallCorrespondence
end Metric
