/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.StarDimension
import Mathlib.Combinatorics.Pigeonhole

/-! # Spatial covering at separated times in a parabolic cover

This is the counting step in Bamler III, proof of Theorem 2.18, via the proof of
Theorem 2.16(d), equation `eq_dim_SS_star`. The spatial radius comparison is the
one-sided containment in Claim `Cl_HK_no_drift_c`.
-/
noncomputable section
open Set Metric Bamler Bamler.MetricFlow
open scoped NNReal
namespace RicciFlow.VolumeDichotomy

/-- A cover of the same spatial set at `m` times separated by more than two squared
radii gives a spatial cover using at most the mean number of centers per time.
The projected centers and the spacetime points can depend on the grid time. -/
theorem spatial_cover_of_separated_star_ball_times {I : Set ℝ} (F : MetricFlow I)
    {X : Type*} [MetricSpace X] (S : Set X) {m : ℕ} (hm : 0 < m)
    (times : Fin m → I) (r : ℝ≥0)
    (apart : ∀ i j, i < j → (times i : ℝ) + 2 * (r : ℝ) ^ 2 < times j)
    (point : ∀ i, X → F.Slice (times i)) (centers : Finset F.SpaceTime)
    (cover : ∀ i x, x ∈ S → ∃ c ∈ centers, (⟨times i, point i x⟩ : F.SpaceTime) ∈ F.starBall c r)
    (proj : Fin m → F.SpaceTime → X) (R : ℝ)
    (radius : ∀ i c, c ∈ centers → ∀ x ∈ S,
      (⟨times i, point i x⟩ : F.SpaceTime) ∈ F.starBall c r → dist x (proj i c) ≤ R) :
    ∃ Z : Finset X, (S ⊆ ⋃ z ∈ Z, closedBall z R) ∧ (Z.card : ℝ) ≤ centers.card / (m : ℝ) := by
  classical
  let hits (c : F.SpaceTime) (i : Fin m) : Prop :=
    ∃ x ∈ S, (⟨times i, point i x⟩ : F.SpaceTime) ∈ F.starBall c r
  have cannot {c : F.SpaceTime} {i j : Fin m} (lt : i < j) (a : hits c i) (b : hits c j) :
      False := by
    obtain ⟨x, _, hx⟩ := a
    obtain ⟨y, _, hy⟩ := b
    have ai := (time_mem_Icc_of_mem_starBall hx).1
    have bj := (time_mem_Icc_of_mem_starBall hy).2
    change (c.time : ℝ) - (r : ℝ) ^ 2 ≤ times i at ai
    change (times j : ℝ) ≤ c.time + (r : ℝ) ^ 2 at bj
    linarith only [apart i j lt, ai, bj]
  let slot (c : F.SpaceTime) : Fin m :=
    if h : ∃ i, hits c i then h.choose else ⟨0, hm⟩
  have assigned {c i} (hit : hits c i) : slot c = i := by
    have h : ∃ j, hits c j := ⟨i, hit⟩
    simp only [slot, dite_eq_left h]
    exact le_antisymm (le_of_not_gt fun w => cannot w hit h.choose_spec)
      (le_of_not_gt fun w => cannot w h.choose_spec hit)
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  have avg : (centers.card : ℝ) ≤ (Finset.univ : Finset (Fin m)).card •
      ((centers.card : ℝ) / m) := by
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ pos.ne']
  obtain ⟨i, _, small⟩ := Finset.exists_card_fiber_le_of_card_le_nsmul
    (f := slot) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) avg
  let C := centers.filter (fun c => slot c = i)
  refine ⟨C.image (proj i), ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hc, hit⟩ := cover i x hx
    have inside : c ∈ C := Finset.mem_filter.mpr ⟨hc, assigned ⟨x, hx, hit⟩⟩
    exact mem_iUnion₂.mpr ⟨proj i c, Finset.mem_image_of_mem _ inside, radius i c hc x hx hit⟩
  · exact (Nat.cast_le.mpr (Finset.card_image_le : (C.image (proj i)).card ≤ C.card)).trans small

end RicciFlow.VolumeDichotomy
