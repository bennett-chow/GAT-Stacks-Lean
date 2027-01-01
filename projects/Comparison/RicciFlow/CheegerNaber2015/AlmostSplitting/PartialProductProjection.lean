/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! # Finite composition of almost orthogonal scalar projections -/

noncomputable section

open Metric Set

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ}

/-- A projection that removes a specified family of coordinates up to η.
The remaining coordinates and the squared-distance contribution of the
removed family are tracked simultaneously. -/
structure IsPartialProductProjection (v : X → EuclideanSpace ℝ (Fin k)) (p : X)
    (J : Finset (Fin k)) (P η : ℝ) (π : closedBall p P → X) : Prop where
  base : ∀ x, x.val = p → π x = p
  radius : ∀ x, dist (π x) p ≤ dist x.val p + η
  coordinate : ∀ x i, |v (π x) i - (if i ∈ J then 0 else v x.val i)| ≤ η
  energy : ∀ x y,
    |dist x.val y.val ^ 2 - (dist (π x) (π y) ^ 2 + ∑ i ∈ J, (v x.val i - v y.val i) ^ 2)| ≤ η

theorem isPartialProductProjection_empty (v : X → EuclideanSpace ℝ (Fin k)) (p : X)
    (P : ℝ) {η : ℝ} (hη : 0 ≤ η) : IsPartialProductProjection v p ∅ P η Subtype.val := by
  constructor <;> intros <;> simp [*]

/-- Removing a new coordinate after a previous partial projection adds
their errors, including the change in the longitudinal square at the
intermediate endpoints. -/
theorem IsPartialProductProjection.extend {v : X → EuclideanSpace ℝ (Fin k)} {p : X}
    {P Q η ε B : ℝ} {J : Finset (Fin k)} {j : Fin k}
    {π : closedBall p P → X} {σ : closedBall p Q → X}
    (hπ : IsPartialProductProjection v p J P η π)
    (hσ : IsPartialProductProjection v p {j} Q η σ) (hj : j ∉ J)
    (hη : 0 ≤ η) (hPQ : P + η ≤ Q) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ closedBall p Q, |v z j| ≤ B) (hε : (4 + 8 * B) * η ≤ ε) :
    ∃ ψ : closedBall p P → X, IsPartialProductProjection v p (insert j J) P ε ψ := by
  have hin (x : closedBall p P) : π x ∈ closedBall p Q :=
    (hπ.radius x).trans ((add_le_add_left x.property η).trans hPQ)
  let lift (x : closedBall p P) : closedBall p Q := ⟨π x,hin x⟩
  have hsub (x : closedBall p P) : x.val ∈ closedBall p Q :=
    x.property.trans (show P ≤ Q by linarith)
  have hsmall : 2 * η ≤ ε := by nlinarith [mul_nonneg hB hη]
  refine ⟨fun x => σ (lift x), ?_⟩
  constructor
  · intro x hx
    exact hσ.base (lift x) (hπ.base x hx)
  · intro x
    have h := hσ.radius (lift x)
    change dist (σ (lift x)) p ≤ dist (π x) p + η at h
    linarith [hπ.radius x]
  · intro x i
    have h1 := hπ.coordinate x i
    have h2 := hσ.coordinate (lift x) i
    change |v (σ (lift x)) i - (if i ∈ ({j} : Finset (Fin k)) then 0 else v (π x) i)| ≤ η at h2
    by_cases he : i = j
    · subst i; simpa using h2.trans (by linarith : η ≤ ε)
    have hnot : i ∉ ({j} : Finset (Fin k)) := by simpa using he
    rw [ite_eq_right hnot] at h2
    have heq : (if i ∈ insert j J then (0 : ℝ) else v x.val i) =
        (if i ∈ J then 0 else v x.val i) := by simp [he]
    rw [heq]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1,(abs_le.mp h2).1],
      by linarith [(abs_le.mp h1).2,(abs_le.mp h2).2]⟩
  intro x y
  let a := v x.val j - v y.val j
  let b := v (π x) j - v (π y) j
  have hxy : |a - b| ≤ 2 * η := by
    have hx := hπ.coordinate x j
    have hy := hπ.coordinate y j
    simp only [ite_eq_right hj] at hx hy
    dsimp [a,b]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hx).2,(abs_le.mp hy).1],
      by linarith [(abs_le.mp hx).1,(abs_le.mp hy).2]⟩
  have hab : |a + b| ≤ 4 * B := by
    have hx := abs_le.mp (hbound x.val (hsub x))
    have hy := abs_le.mp (hbound y.val (hsub y))
    have hx' := abs_le.mp (hbound (π x) (hin x))
    have hy' := abs_le.mp (hbound (π y) (hin y))
    dsimp [a,b]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : |a ^ 2 - b ^ 2| ≤ 8 * B * η := by
    rw [sq_sub_sq, abs_mul]
    calc
      _ ≤ (4 * B) * (2 * η) := mul_le_mul hab hxy (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h1 := hπ.energy x y
  have h2 := hσ.energy (lift x) (lift y)
  simp only [Finset.sum_singleton] at h2
  change |dist (π x) (π y) ^ 2 - (dist (σ (lift x)) (σ (lift y)) ^ 2 + b ^ 2)| ≤ η at h2
  rw [Finset.sum_insert hj]
  change |dist x.val y.val ^ 2 - (dist (σ (lift x)) (σ (lift y)) ^ 2 +
    (a ^ 2 + ∑ i ∈ J, (v x.val i - v y.val i) ^ 2))| ≤ ε
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1,(abs_le.mp h2).1,(abs_le.mp he).2],
    by linarith [(abs_le.mp h1).2,(abs_le.mp h2).2,(abs_le.mp he).1]⟩

end Metric
