/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.LengthSpace
import RicciFlow.Topology.MetricSpace.LipschitzCompactness

/-! # Minimizing arclength segments in a proper length space

Take compact limits of paths whose Lipschitz constants decrease to the
distance between their fixed endpoints. Equality in the endpoint triangle
inequality determines all intermediate distances.
-/
open Set Filter Metric TopologicalSpace
open scoped Topology NNReal
noncomputable section
namespace Metric
variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- Any two points of a proper length space are joined by an arclength
segment on the exact interval from zero to their distance. -/
theorem exists_arclength_segment_of_isLengthSpace (h : IsLengthSpace X) (x y : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (γ s) (γ t) = |s - t| := by
  classical
  by_cases he : x = y
  · subst y
    exact ⟨fun _ => x, rfl, rfl, by simp⟩
  let d := dist x y
  have hd : 0 < d := dist_pos.mpr he
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε1 (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hp using fun n => h.hasApproxMidpoints.exists_path_lipschitzWith x y (hε n)
  let K := Real.toNNReal (d + 1)
  have hK (n : ℕ) : LipschitzWith K (p n) :=
    (hp n).weaken (Real.toNNReal_mono (add_le_add_right (hε1 n) d))
  have hmem (n : ℕ) (t : unitInterval) : p n t ∈ closedBall x (d+1) := by
    have hh := (hK n).dist_le_mul t 0
    rw [(p n).source] at hh
    have ht : dist t 0 ≤ 1 := by
      change |(t : ℝ) - 0| ≤ 1
      simpa [abs_of_nonneg t.2.1] using t.2.2
    exact hh.trans ((mul_le_mul_of_nonneg_left ht K.coe_nonneg).trans_eq
      (by simp [K, Real.toNNReal_of_nonneg (by positivity : 0 ≤ d+1)]))
  obtain ⟨k,g,hk,_,_,hg⟩ := exists_subsequence_tendstoUniformly_of_lipschitz
    (isCompact_closedBall x (d+1)) (fun n t => p n t) hK hmem
  have hg0 : g 0 = x := tendsto_nhds_unique (hg.tendsto_at 0) (by simp)
  have hg1 : g 1 = y := tendsto_nhds_unique (hg.tendsto_at 1) (by simp)
  have hdist (s t : unitInterval) : dist (g s) (g t) ≤ d * dist s t := by
    have h₁ := (hg.tendsto_at s).dist (hg.tendsto_at t)
    have h₂ : Tendsto (fun n => (d + ε (k n)) * dist s t) atTop (𝓝 (d * dist s t)) := by
      simpa using (tendsto_const_nhds.add (hε0.comp hk.tendsto_atTop)).mul_const (dist s t)
    apply le_of_tendsto_of_tendsto' h₁ h₂
    intro n
    simpa [d, Real.toNNReal_of_nonneg (add_nonneg dist_nonneg (hε (k n)).le)] using
      (hp (k n)).dist_le_mul s t
  have hiso (s t : unitInterval) (hst : s ≤ t) : dist (g s) (g t) = d * ((t : ℝ) - s) := by
    have hxs := hdist 0 s
    have hty := hdist t 1
    have hst' := hdist s t
    change dist (g 0) (g s) ≤ d * |0 - (s : ℝ)| at hxs
    change dist (g t) (g 1) ≤ d * |(t : ℝ) - 1| at hty
    change dist (g s) (g t) ≤ d * |(s : ℝ) - t| at hst'
    rw [hg0, abs_of_nonpos (by linarith [s.2.1])] at hxs
    rw [hg1, abs_of_nonpos (by linarith [t.2.2])] at hty
    rw [abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from hst))] at hst'
    have lb : d ≤ dist x (g s) + dist (g s) (g t) + dist (g t) y :=
      (dist_triangle x (g t) y).trans (add_le_add_left (dist_triangle x (g s) (g t)) _)
    linarith
  let γ (s : ℝ) := if hs : s / d ∈ Icc 0 1 then g ⟨s/d, hs⟩ else x
  have hval (s : ℝ) (hs : s ∈ Icc 0 d) : s / d ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 hd.le, (div_le_one hd).mpr hs.2⟩
  have hpair (s t : ℝ) (hs : s ∈ Icc 0 d) (ht : t ∈ Icc 0 d) (hst : s ≤ t) :
      dist (γ s) (γ t) = |s-t| := by
    have hst' : (⟨s/d, hval s hs⟩ : unitInterval) ≤ ⟨t/d,hval t ht⟩ :=
      div_le_div_of_nonneg_right hst hd.le
    simp only [γ, dite_eq_left (hval s hs), dite_eq_left (hval t ht), hiso _ _ hst', abs_of_nonpos
      (sub_nonpos.mpr hst)]
    field_simp
    ring
  refine ⟨γ, ?_, ?_, ?_⟩
  · simp [γ, hg0]
  · change γ d = y
    simp [γ, div_self hd.ne', hg1]
  · intro s hs t ht
    rcases le_total s t with hst | hts
    · exact hpair s t hs ht hst
    · rw [dist_comm, abs_sub_comm]
      exact hpair t s ht hs hts

end Metric
