/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # The moving barrier for Lai's quadratic estimate

This file proves a scalar comparison on a compact space. In the application the
space is a closed moving tube, the time is measured along the outward flow, and
the radius is the distance from the center divided by four.

The geometric selection, the Bochner formula, and the first and second variations
supplying the inequalities are inputs to the comparison.
-/

open Set

namespace RicciFlow.Geometry.WingBarrier

noncomputable section

-- BEGIN READER reading
/-- The expansion of the squared gradient of the test potential minus the soliton
constant. The three arguments stand for scalar curvature, angular Ricci curvature
and the squared gradient of the logarithmic orbit radius. -/
def reading (R w h : ℝ) : ℝ := -R + 32 * w + 256 * h

/-- The barrier as a function of squared normalized distance. -/
def barrier (b : ℝ) : ℝ := 13 + 32 * b + 32 * b ^ 2

/-- The cost of applying the two variation bounds to the barrier. -/
def cost (b : ℝ) : ℝ := (32 + 64 * b) * (3 / 8 + 3 / 2 * b) + 16 * b
-- END READER reading

-- BEGIN READER center
/-- The lower bound on the speed and the derivative test at a selected point
force the reading above the center of the barrier. -/
theorem center {m a k w h : ℝ} (hm : 8 ≤ m) (ha : m ^ 2 / 4 ≤ m * a)
    (hk : m * a * k ≤ 1) (hw : 1 / 2 - w ≤ k) (hh : 0 < h) :
    barrier 0 < reading 1 w h := by
  have hma : 16 ≤ m * a := by nlinarith [sq_nonneg (m - 8)]
  have hk' : k ≤ 1 / 16 := by
    by_contra! h
    nlinarith [mul_pos (show (0 : ℝ) < m * a by linarith) (sub_pos.mpr h)]
  unfold barrier reading
  linarith
-- END READER center

-- BEGIN READER chord
/-- The scalar comparison on the minimizing segment, before integration
against the nonnegative weight one minus the square of the parameter. -/
theorem chord {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    4 / (2 - s) ^ 2 ≤ 1 + 3 * s := by
  rw [div_le_iff₀ (pow_pos (show 0 < 2 - s by linarith) 2)]
  linarith only [mul_nonneg (mul_nonneg hs (sub_nonneg.mpr ht))
    (show 0 ≤ 8 - 3 * s by linarith)]
-- END READER chord

private theorem reciprocal {z : ℝ} (ho : z ≤ 1) :
    4 / (2 - z) ^ 2 ≤ 5 / 4 + 3 * z ^ 2 := by
  have h₁ : 4 / (2 - z) ^ 2 ≤ 1 + z + 2 * z ^ 2 := by
    rw [div_le_iff₀ (pow_pos (show 0 < 2 - z by linarith) 2)]
    linarith only [mul_nonneg (sq_nonneg z)
      (mul_nonneg (sub_nonneg.mpr ho) (show 0 ≤ 5 - 2 * z by linarith))]
  linarith [sq_nonneg (z - 1 / 2)]

-- BEGIN READER tube_bound
/-- Uniform upper bound on the tube, used to exclude two faces. -/
theorem tube_bound {R w h z : ℝ} (hz : 0 ≤ z) (ho : z ≤ 1)
    (hR : R ≤ 4 / (2 - z) ^ 2) (hh : 64 * h ≤ 4 / (2 - z) ^ 2)
    (hw : 2 * w ≤ R) : reading R w h ≤ 76 := by
  unfold reading
  linarith [chord hz ho]
-- END READER tube_bound

-- BEGIN READER surplus
/-- The two horizontal diagonal entries are enough. Their sum, the lower
Bochner bound and the two curvature profiles imply a strict surplus. -/
theorem surplus {R w h z x y L : ℝ} (ho : z ≤ 1)
    (hR : R ≤ 4 / (2 - z) ^ 2) (hh : 64 * h ≤ 4 / (2 - z) ^ 2)
    (htrace : x + y = R - 17 * w - 16 * h)
    (hB : 2 * (x ^ 2 + y ^ 2) ≤ L)
    (hW : barrier (z ^ 2) ≤ reading R w h) :
    cost (z ^ 2) + 33 / 20 + 40 * (z ^ 2 - 1 / 5) ^ 2 ≤ L := by
  have herr : 15 / 32 * R + 120 * h ≤ 3 + 8 * z ^ 2 := by
    linarith [reciprocal ho, sq_nonneg z]
  have hlin : 8 * (-(x + y)) - 16 ≤ L := by
    linarith [sq_nonneg (x - y), sq_nonneg (x + y + 4)]
  unfold reading barrier at hW
  unfold cost
  linarith
-- END READER surplus

-- BEGIN READER comparison
/-- Conditional maximum principle on the compact moving tube. The geometric
hypotheses enter at three places. The selected point gives the curvature
profiles. Bochner gives the bound on the horizontal entries. The moving
center and spatial variations give the upper test at a maximum, even at
initial time. -/
theorem comparison {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (R w h z time x y L : T → ℝ)
    (hz : ∀ p, 0 ≤ z p) (ho : ∀ p, z p ≤ 1) (ht : ∀ p, 0 ≤ time p)
    (hR : ∀ p, R p ≤ 4 / (2 - z p) ^ 2)
    (hh : ∀ p, 64 * h p ≤ 4 / (2 - z p) ^ 2)
    (hw : ∀ p, 2 * w p ≤ R p)
    (htrace : ∀ p, x p + y p = R p - 17 * w p - 16 * h p)
    (hB : ∀ p, 2 * (x p ^ 2 + y p ^ 2) ≤ L p)
    (hc : Continuous fun p ↦
      reading (R p) (w p) (h p) - barrier (z p ^ 2) - time p)
    (hmax : ∀ p, z p < 1 → time p < 64 →
      IsMaxOn (fun q ↦ reading (R q) (w q) (h q) - barrier (z q ^ 2) - time q)
        univ p → L p ≤ cost (z p ^ 2) + 1) (a : T) :
    reading (R a) (w a) (h a) ≤ barrier (z a ^ 2) + time a := by
  obtain ⟨p, _, htop⟩ := isCompact_univ.exists_isMaxOn ⟨a, mem_univ _⟩ hc.continuousOn
  have hle := isMaxOn_univ_iff.mp htop a
  by_contra! hbad
  have hbig : barrier (z p ^ 2) + time p < reading (R p) (w p) (h p) := by
    linarith only [hle, hbad]
  have hcap := tube_bound (hz p) (ho p) (hR p) (hh p) (hw p)
  have hside : z p < 1 := by
    refine lt_of_le_of_ne (ho p) ?_
    intro e
    rw [e] at hbig
    unfold barrier at hbig
    linarith only [hbig, hcap, ht p]
  have htime : time p < 64 := by
    unfold barrier at hbig
    linarith only [hbig, hcap, sq_nonneg (z p), sq_nonneg (z p ^ 2)]
  have hlow := surplus (ho p) (hR p) (hh p) (htrace p) (hB p)
    (show barrier (z p ^ 2) ≤ reading (R p) (w p) (h p) by linarith only [hbig, ht p])
  linarith only [hmax p hside htime htop, hlow, sq_nonneg (z p ^ 2 - 1 / 5)]
-- END READER comparison

end

end RicciFlow.Geometry.WingBarrier
