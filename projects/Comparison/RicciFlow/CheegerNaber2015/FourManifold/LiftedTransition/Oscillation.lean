/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.Calculus.MeanValue

/-! Propagating a derivative bound throughout compact parts of a connected open domain. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace DifferentialGeometry.FourManifold
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The constant depends only on the domain, its compact observation set and the basepoint.
A connected open annulus is admissible, including when the straight segment leaves it. -/
theorem exists_compact_oscillation_bound (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S K : Set E} {p : E} (hS : IsOpen S) (hc : IsPreconnected S) (hp : p ∈ S)
    (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → V) (D : ℝ), 0 ≤ D →
      (∀ x ∈ S, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ D) →
      ∀ x ∈ K, ‖f x - f p‖ ≤ C*D := by
  classical
  let B (x : E) (C : ℝ) := ∀ (f : E → V) (D : ℝ), 0 ≤ D →
    (∀ y ∈ S, DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ D) → ‖f x - f p‖ ≤ C*D
  let R := {x : E | ∃ C : ℝ, 0 ≤ C ∧ B x C}
  have hlocal (z : E) {r : ℝ} (hz : ball z r ⊆ S) {x y : E} (hx : x ∈ ball z r)
      (hy : y ∈ ball z r) (C : ℝ) (hxC : B x C) : B y (C+2*r) := by
    intro f D hD hf
    have he := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hf w (hz hw)).1) (fun w hw => (hf w (hz hw)).2) hx hy
    have hw : ‖y-x‖ ≤ 2*r := by
      rw [← dist_eq_norm]
      change dist x z < r at hx
      change dist y z < r at hy
      linarith [dist_triangle_right y x z]
    calc
      _ ≤ ‖f y - f x‖ + ‖f x - f p‖ := by
        simpa only [dist_eq_norm] using dist_triangle (f y) (f x) (f p)
      _ ≤ D*(2*r) + C*D := add_le_add (he.trans (mul_le_mul_of_nonneg_left hw hD))
        (hxC f D hD hf)
      _ = _ := by ring
  have hloc (x : E) (hx : x ∈ S) : ∃ r > 0, ball x r ⊆ S ∧
      ∀ y ∈ ball x r, (x ∈ R ↔ y ∈ R) := by
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hS x hx
    refine ⟨r,hr,hb,fun y hy => ?_⟩
    constructor
    · rintro ⟨C,hC,hx⟩
      exact ⟨C+2*r,by positivity,hlocal x hb (mem_ball_self hr) hy C hx⟩
    · rintro ⟨C,hC,hy'⟩
      exact ⟨C+2*r,by positivity,hlocal x hb hy (mem_ball_self hr) C hy'⟩
  have ho : IsOpen (S ∩ R) := Metric.isOpen_iff.mpr fun x hx => by
    obtain ⟨r,hr,hb,ht⟩ := hloc x hx.1
    exact ⟨r,hr,fun y hy => ⟨hb hy,(ht y hy).mp hx.2⟩⟩
  have ho' : IsOpen (S \ R) := Metric.isOpen_iff.mpr fun x hx => by
    obtain ⟨r,hr,hb,ht⟩ := hloc x hx.1
    exact ⟨r,hr,fun y hy => ⟨hb hy,fun h => hx.2 ((ht y hy).mpr h)⟩⟩
  have hbase : p ∈ R := ⟨0,le_rfl,fun f D _ _ => by simp⟩
  have hh : S ⊆ S ∩ R := hc.subset_left_of_subset_union ho ho'
    (Set.disjoint_iff.mpr (fun _ h => h.2.2 h.1.2))
    (fun x hx => if h : x ∈ R then Or.inl ⟨hx,h⟩ else Or.inr ⟨hx,h⟩) ⟨p,hp,hp,hbase⟩
  have hcover (x : K) : ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ ball x.val r, B y C := by
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hS _ (hKS x.property)
    obtain ⟨C,hC,hCx⟩ := (hh (hKS x.property)).2
    exact ⟨r,hr,C+2*r,by positivity,fun y hy => hlocal _ hb (mem_ball_self hr) hy C hCx⟩
  choose r hr C hC hbound using hcover
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover (fun z : K => ball z.val (r z))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  refine ⟨∑ z ∈ J, C z,Finset.sum_nonneg (fun z _ => hC z),fun f D hD hf x hx => ?_⟩
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hJ hx)
  exact (hbound z x hxz f D hD hf).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC j) hz) hD)

end DifferentialGeometry.FourManifold
