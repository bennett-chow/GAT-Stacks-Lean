/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedAffineGluing
import Mathlib.Topology.Compactness.Compact

/-! # Quantitative transport after gluing a finite cover of an entire worldline -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology
namespace BryantBlueprint

/-- A single spatial neighborhood works throughout the finite time chain.
The two endpoint comparisons are asserted at the actual times, whether or
not anything was measured there. -/
theorem exists_common_local_affine_pair
    {X : Type*} [TopologicalSpace X] (p : X) {J S : Set ℝ} (hcomp : IsCompact J)
    (hJ : IsPreconnected J) (hneg : J ⊆ Iio 0) (hS : volume (Iio 0 \ S) = 0)
    (f : ℝ → X → X → ℝ) {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J)
    (hloc : ∀ r ∈ J, ∃ U ∈ 𝓝 p, ∃ O : Set ℝ, IsOpen O ∧ r ∈ O ∧
      ∀ x ∈ U, ∀ y ∈ U, ∃ C : ℝ × ℝ, C.1 ≤ 0 ∧ 0 ≤ C.2 ∧
        f r x y = C.1 * r + C.2 ∧ ∀ u ∈ O ∩ S, f u x y = C.1 * u + C.2) :
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, ∃ C : ℝ × ℝ, C.1 ≤ 0 ∧ 0 ≤ C.2 ∧
      f t x y = C.1 * t + C.2 ∧ f s x y = C.1 * s + C.2 := by
  classical
  choose V hV O hO hr hval using fun r : J => hloc r r.2
  have hcov : J ⊆ ⋃ i : J, O i := fun r h => mem_iUnion.mpr ⟨⟨r, h⟩, hr ⟨r, h⟩⟩
  obtain ⟨A, hA⟩ := hcomp.elim_finite_subcover O hO hcov
  let B := insert (⟨t, ht⟩ : J) (insert (⟨s, hs⟩ : J) A)
  have hv : (⋂ i ∈ B, V i) ∈ 𝓝 p := (biInter_finset_mem B).mpr (fun i _ => hV i)
  refine ⟨_, hv, ?_⟩
  intro x hx y hy
  have hh (i : J) (hi : i ∈ B) := hval i x (mem_iInter₂.mp hx i hi) y (mem_iInter₂.mp hy i hi)
  choose C hnon hpos hnow hmarked using fun i : B => hh i i.2
  let P := fun (A : ℝ × ℝ) (u : ℝ) => u ∈ S → f u x y = A.1 * u + A.2
  have hnear (i : B) {r : ℝ} (hri : r ∈ O i) : ∀ᶠ u in 𝓝 r, P (C i) u :=
    Filter.mem_of_superset ((hO _).mem_nhds hri) fun u hu h => hmarked i u ⟨hu, h⟩
  obtain ⟨L, hL⟩ := exists_common_affine_coefficients hJ hneg hS (fun r => f r x y) (by
    intro r hr'
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hA hr')
    obtain ⟨hi, ho⟩ := mem_iUnion.mp hi
    have hiB : i ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi)
    exact ⟨C ⟨i, hiB⟩, hnear ⟨i, hiB⟩ ho⟩)
  let it : B := ⟨⟨t, ht⟩, by simp [B]⟩
  let is : B := ⟨⟨s, hs⟩, by simp [B]⟩
  have htL := hL t ht (C it) (hnear it (hr it))
  have hsL := hL s hs (C is) (hnear is (hr is))
  exact ⟨L, htL ▸ hnon it, htL ▸ hpos it, htL ▸ hnow it, hsL ▸ hnow is⟩

/-- Sharp time distortion for a nonnegative combination of squared angular
and axial displacements. -/
theorem affine_pair_le_max_time_ratio {t s m b : ℝ} (ht : t < 0) (hm : m ≤ 0) (hb : 0 ≤ b) :
    m * s + b ≤ max 1 (s / t) * (m * t + b) := by
  have hprod : 0 ≤ m * t := mul_nonneg_of_nonpos_of_nonpos hm ht.le
  have hratio := mul_le_mul_of_nonneg_right (le_max_right 1 (s / t)) hprod
  have hinter := mul_le_mul_of_nonneg_right (le_max_left 1 (s / t)) hb
  have he : s / t * (m * t) = m * s := by field_simp [ht.ne]
  rw [he] at hratio
  nlinarith only [hratio, hinter]

end BryantBlueprint
