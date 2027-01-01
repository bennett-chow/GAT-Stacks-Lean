/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedApproximation
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Buffered approximate inverses with exact basepoints. -/

noncomputable section
open scoped NNReal
open Set Metric
namespace Metric

/-- A buffered pointed approximation has an approximate inverse, with an exact
basepoint correction and controlled distortion and density. -/
theorem exists_pointed_approximation_inverse_preserving
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (o : X) (p : Y) (R η : ℝ) (hR : 0 < R) (hη : 0 < η) (hηR : η < R)
    (f : ball o (2 * R) → Y)
    (hbase : f ⟨o, by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hR⟩ = p)
    (hdist : ∀ a b, |dist (f a) (f b) - dist a b| ≤ η)
    (hdense : ∀ y, y ∈ ball p (2 * R - η) → ∃ a, dist (f a) y ≤ η) :
    ∀ {C : Type*} [PseudoMetricSpace C] (u : X → C) (v : Y → C)
      (K : ℝ≥0), LipschitzWith K v → ∀ α : ℝ,
      (∀ x : ball o (2 * R), dist (u x) (v (f x)) ≤ α) →
      ∃ g : ball p R → X,
      g ⟨p, by simpa using hR⟩ = o ∧
      (∀ a b, |dist (g a) (g b) - dist a b| ≤ 4 * η) ∧
      (∀ x, x ∈ ball o (R - 4 * η) → ∃ a, dist (g a) x ≤ 4 * η) ∧
      ∀ y, dist (u (g y)) (v y) ≤ α + (K : ℝ) * η := by
  intro C _ u v K hv α hcoord
  classical
  have hpre (y : ball p R) : ∃ a, dist (f a) y ≤ η := by
    apply hdense y
    have hy : dist (y : Y) p < R := y.property
    change dist (y : Y) p < 2 * R - η
    linarith
  choose G hG using hpre
  let o' : ball o (2 * R) := ⟨o, by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hR⟩
  let F : ball p R → ball o (2 * R) := fun y => if (y : Y) = p then o' else G y
  have hnear (y : ball p R) : dist (f (F y)) y ≤ η := by
    dsimp [F]
    split_ifs with hy
    · rw [hy]
      rw [show f o' = p from hbase, dist_self]
      exact hη.le
    · exact hG y
  refine ⟨fun y => (F y : X), by simp [F, o'], ?_, ?_, ?_⟩
  · intro a b
    have h1 := hnear a
    have h2 := hnear b
    have hh := dist_dist_dist_le (f (F a)) (f (F b)) (a : Y) b
    rw [Real.dist_eq] at hh
    have h3 := abs_le.mp hh
    have h4 := abs_le.mp (hdist (F a) (F b))
    change -η ≤ dist (f (F a)) (f (F b)) - dist (F a : X) (F b : X) ∧
      dist (f (F a)) (f (F b)) - dist (F a : X) (F b : X) ≤ η at h4
    apply abs_le.mpr
    change -(4 * η) ≤ dist (F a : X) (F b : X) - dist (a : Y) b ∧
      dist (F a : X) (F b : X) - dist (a : Y) b ≤ 4 * η
    constructor <;> linarith
  · intro x hx
    have hx' : dist x o < R - 4 * η := hx
    have hx2 : x ∈ ball o (2 * R) := by change dist x o < 2 * R; linarith
    let x' : ball o (2 * R) := ⟨x, hx2⟩
    have hh := (abs_le.mp (hdist x' o')).2
    rw [show f o' = p from hbase] at hh
    change dist (f x') p - dist x o ≤ η at hh
    have hfx : f x' ∈ ball p R := by change dist (f x') p < R; linarith
    let a : ball p R := ⟨f x', hfx⟩
    have hn := hnear a
    have hd := (abs_le.mp (hdist (F a) x')).1
    change -η ≤ dist (f (F a)) (f x') - dist (F a : X) x at hd
    change dist (f (F a)) (f x') ≤ η at hn
    exact ⟨a, by linarith⟩
  · intro y
    exact (dist_triangle (u (F y)) (v (f (F y))) (v y)).trans
      (add_le_add (hcoord (F y))
        ((hv.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hnear y) K.coe_nonneg)))

/-- A buffered pointed approximation has an approximate inverse, with an exact
basepoint correction and controlled distortion and density. -/
theorem exists_pointed_approximation_inverse
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (o : X) (p : Y) (R η : ℝ) (hR : 0 < R) (hη : 0 < η) (hηR : η < R)
    (f : ball o (2 * R) → Y)
    (hbase : f ⟨o, by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hR⟩ = p)
    (hdist : ∀ a b, |dist (f a) (f b) - dist a b| ≤ η)
    (hdense : ∀ y, y ∈ ball p (2 * R - η) → ∃ a, dist (f a) y ≤ η) :
    ∃ g : ball p R → X,
      g ⟨p, by simpa using hR⟩ = o ∧
      (∀ a b, |dist (g a) (g b) - dist a b| ≤ 4 * η) ∧
      ∀ x, x ∈ ball o (R - 4 * η) → ∃ a, dist (g a) x ≤ 4 * η := by
  obtain ⟨g, hg0, hgd, hgden, _⟩ := exists_pointed_approximation_inverse_preserving
    o p R η hR hη hηR f hbase hdist hdense (fun _ : X => (0 : ℝ))
    (fun _ : Y => (0 : ℝ)) 0
    (LipschitzWith.of_dist_le_mul (by intro x y; simp)) 0 (by intro x; simp)
  exact ⟨g, hg0, hgd, hgden⟩

end Metric
