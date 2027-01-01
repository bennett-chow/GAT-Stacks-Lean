/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.PointedBallRelation
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! Composition, center changes, and compactness for pointed local metric correspondences. -/

noncomputable section

open Set Filter
open scoped Topology

namespace Metric.BallCorrespondence

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  {p : X} {q : Y} {b : Z} {R S r δ η : ℝ}

def symm (C : BallCorrespondence p q R δ) : BallCorrespondence q p R δ where
  rel y x := C.rel x y
  center := C.center
  distortion h h' := by rw [abs_sub_comm]; exact C.distortion h h'
  cover_left := C.cover_right
  cover_right := C.cover_left

/-- Composition on an interior radius. Only the intermediate points need an error buffer. -/
def compOn (C : BallCorrespondence p q R δ) (D : BallCorrespondence q b S η)
    (hr : r ≤ R) (hs : r ≤ S) (hrδ : r + δ ≤ S) (hrη : r + η ≤ R) :
    BallCorrespondence p b r (δ + η) where
  rel x z := ∃ y, C.rel x y ∧ D.rel y z
  center := ⟨q, C.center, D.center⟩
  distortion := by
    rintro x a x' a' ⟨y, hxy, hya⟩ ⟨y', hxy', hya'⟩
    exact (abs_sub_le (dist x x') (dist y y') (dist a a')).trans
      (add_le_add (C.distortion hxy hxy') (D.distortion hya hya'))
  cover_left := by
    intro x hx
    obtain ⟨y, hy⟩ := C.cover_left x (hx.trans hr)
    have hh := (abs_le.mp (C.distortion hy C.center)).1
    have hxy : dist x p ≤ r := hx
    obtain ⟨z, hz⟩ := D.cover_left y (by change dist y q ≤ S; linarith)
    exact ⟨z, y, hy, hz⟩
  cover_right := by
    intro z hz
    obtain ⟨y, hy⟩ := D.cover_right z (hz.trans hs)
    have hh := (abs_le.mp (D.distortion hy D.center)).2
    have hzb : dist z b ≤ r := hz
    obtain ⟨x, hx⟩ := C.cover_right y (by change dist y q ≤ R; linarith)
    exact ⟨x, y, hx, hy⟩

/-- A matched pair can serve as new centers as long as the designated balls stay inside. -/
def recenter (C : BallCorrespondence p q R δ) {x y} (hxy : C.rel x y)
    (hx : r + dist x p ≤ R) (hy : r + dist y q ≤ R) : BallCorrespondence x y r δ where
  rel := C.rel
  center := hxy
  distortion := C.distortion
  cover_left z hz := C.cover_left z ((dist_triangle z x p).trans
    ((add_le_add_left (show dist z x ≤ r from hz) _).trans hx))
  cover_right z hz := C.cover_right z ((dist_triangle z y q).trans
    ((add_le_add_left (show dist z y ≤ r from hz) _).trans hy))

/-- Moving a marked point by distance d costs at most 2d in distortion. -/
def moveCenter (x y : X) (r : ℝ) : BallCorrespondence x y r (2 * dist x y) where
  rel a b := dist a b ≤ dist x y
  center := le_rfl
  distortion := by
    intro a b c d hab hcd
    have hh := dist_dist_dist_le a c b d
    rw [Real.dist_eq] at hh
    linarith
  cover_left a _ := ⟨a, (dist_self _).le.trans dist_nonneg⟩
  cover_right a _ := ⟨a, (dist_self _).le.trans dist_nonneg⟩

/-- Carry each related target point by an isometry, including the distinguished center. -/
def mapRight (C : BallCorrespondence p q R δ) (e : Y ≃ᵢ Z) :
    BallCorrespondence p (e q) R δ where
  rel x z := C.rel x (e.symm z)
  center := by simpa using C.center
  distortion := by
    intro x a y b hx hy
    have hh := C.distortion hx hy
    rw [e.symm.dist_eq] at hh
    exact hh
  cover_left x hx := by
    obtain ⟨y, hy⟩ := C.cover_left x hx
    exact ⟨e y, by simpa using hy⟩
  cover_right z hz := C.cover_right (e.symm z) (by
    rw [mem_closedBall, ← e.dist_eq, e.apply_symm_apply]; exact hz)

/-- A radius and tolerance restriction keeps all matched pairs available. -/
def weaken (C : BallCorrespondence p q R δ) (hr : r ≤ R) (he : δ ≤ η) :
    BallCorrespondence p q r η where
  rel := C.rel
  center := C.center
  distortion h h' := (C.distortion h h').trans he
  cover_left x hx := C.cover_left x (hx.trans hr)
  cover_right y hy := C.cover_right y (hy.trans hr)

/-- Cofinal vanishing-error local correspondences determine a marked isometry. -/
theorem exists_isometryEquiv_of_eventually [ProperSpace X] [ProperSpace Y] (hR : 0 ≤ R)
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, Nonempty (BallCorrespondence p q R (ε i))) :
    ∃ e : closedBall p R ≃ᵢ closedBall q R, (e ⟨p, mem_closedBall_self hR⟩).val = q := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact exists_isometryEquiv hR (he.comp (tendsto_add_atTop_nat N))
    (fun i => (hN (i + N) (Nat.le_add_left _ _)).some)

end Metric.BallCorrespondence
