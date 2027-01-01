/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Metric segments from near-minimizing path variation

Select distance levels on a continuous path. The total variation bounds all
three successive distances, so the selections approximate a metric segment
without assuming an arc-length parametrization or monotone selection.
Compactness then produces an exact segment, including coincident endpoints.
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal

namespace Metric

private theorem three_dist_le_variation {X : Type*} [PseudoMetricSpace X]
    (γ : ℝ → X) {a b R : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) (hR : 0 ≤ R)
    (hv : eVariationOn γ (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal R) :
    dist (γ 0) (γ a) + dist (γ a) (γ b) + dist (γ b) (γ 1) ≤ R := by
  let u : ℕ → ℝ := fun n => if n = 0 then 0 else if n = 1 then a
    else if n = 2 then b else 1
  have hu : Monotone u := by
    apply monotone_nat_of_le_succ
    intro n
    rcases n with _ | n
    · simpa [u] using ha.1
    rcases n with _ | n
    · simpa [u] using hab
    rcases n with _ | n
    · simpa [u] using hb.2
    simp [u]
  have hmem (n : ℕ) : u n ∈ Icc (0 : ℝ) 1 := by
    dsimp [u]
    split_ifs <;> simp_all
  have h := (eVariationOn.sum_le (f := γ) (n := 3) hu hmem).trans hv
  norm_num [Finset.sum_range_succ, u, edist_comm] at h
  simp_rw [edist_dist] at h
  rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg] at h
  simpa only [dist_comm (γ a) (γ 0)] using
    (ENNReal.ofReal_le_ofReal_iff hR).mp h

/-- A continuous path within ε of its endpoint distance supplies an approximate
interval metric segment, retaining its exact endpoints. -/
theorem exists_approximate_interval_segment_of_variation
    {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X)
    (hγ : ContinuousOn γ (Icc (0 : ℝ) 1)) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : eVariationOn γ (Icc (0 : ℝ) 1) ≤
      ENNReal.ofReal (dist (γ 0) (γ 1) + ε)) :
    ∃ f : Icc (0 : ℝ) 1 → X,
      f ⟨0, by norm_num⟩ = γ 0 ∧ f ⟨1, by norm_num⟩ = γ 1 ∧
      ∀ s t, |dist (f s) (f t) - dist (γ 0) (γ 1) * dist s t| ≤ ε := by
  classical
  let d := dist (γ 0) (γ 1)
  have hd : 0 ≤ d := dist_nonneg
  have hex (s : Icc (0 : ℝ) 1) :
      ∃ t ∈ Icc (0 : ℝ) 1, dist (γ 0) (γ t) = (s : ℝ) * d := by
    apply intermediate_value_Icc zero_le_one
      ((continuous_const.dist continuous_id).comp_continuousOn hγ)
    change (s : ℝ) * d ∈ Icc (dist (γ 0) (γ 0)) (dist (γ 0) (γ 1))
    rw [dist_self]
    exact ⟨mul_nonneg s.property.1 hd, mul_le_of_le_one_left hd s.property.2⟩
  let u (s : Icc (0 : ℝ) 1) : ℝ :=
    if (s : ℝ) = 0 then 0 else if (s : ℝ) = 1 then 1 else (hex s).choose
  have hu (s : Icc (0 : ℝ) 1) : u s ∈ Icc (0 : ℝ) 1 ∧
      dist (γ 0) (γ (u s)) = (s : ℝ) * d := by
    dsimp [u]
    split_ifs with hs hs
    · simp [hs]
    · simp [hs, d]
    · exact (hex s).choose_spec
  let f : Icc (0 : ℝ) 1 → X := fun s => γ (u s)
  refine ⟨f, by simp [f, u], by simp [f, u], ?_⟩
  intro s t
  have hlevels : |(s : ℝ) * d - (t : ℝ) * d| = d * dist s t := by
    change _ = d * |(s : ℝ) - (t : ℝ)|
    rw [← sub_mul, abs_mul, abs_of_nonneg hd, mul_comm]
  have hlo : d * dist s t ≤ dist (f s) (f t) := by
    have h := abs_dist_sub_le (f s) (f t) (γ 0)
    rw [dist_comm (f s), dist_comm (f t), (hu s).2, (hu t).2, hlevels] at h
    exact h
  have hupp (s t : Icc (0 : ℝ) 1) (hst : u s ≤ u t) :
      dist (f s) (f t) ≤ d * dist s t + ε := by
    have hh := three_dist_le_variation γ (hu s).1 (hu t).1 hst
      (add_nonneg hd hε) hvar
    have ht := dist_triangle (γ 0) (f t) (γ 1)
    rw [(hu s).2] at hh
    change (s : ℝ) * d + dist (f s) (f t) + dist (f t) (γ 1) ≤ d + ε at hh
    rw [(hu t).2] at ht
    have hsd : ((t : ℝ) - (s : ℝ)) * d ≤ d * dist s t := by
      change _ ≤ d * |(s : ℝ) - (t : ℝ)|
      have hh := mul_le_mul_of_nonneg_right (le_abs_self ((t : ℝ) - (s : ℝ))) hd
      simpa only [abs_sub_comm, mul_comm] using hh
    linarith
  have hhi : dist (f s) (f t) ≤ d * dist s t + ε := by
    rcases le_total (u s) (u t) with h | h
    · exact hupp s t h
    · simpa only [dist_comm] using hupp t s h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Pointwise compactness preserves approximate distance identities and endpoints;
continuity of the limit follows from its exact distance identity. -/
theorem exists_metric_segment_of_compact_approximate_segments
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : ℕ → Icc (0 : ℝ) 1 → X) {p q : X} {ε L : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hL : Tendsto L atTop (𝓝 (dist p q)))
    (hp : Tendsto (fun n => f n ⟨0, by norm_num⟩) atTop (𝓝 p))
    (hq : Tendsto (fun n => f n ⟨1, by norm_num⟩) atTop (𝓝 q))
    (hdist : ∀ n s t, |dist (f n s) (f n t) - L n * dist s t| ≤ ε n) :
    ∃ F : Icc (0 : ℝ) 1 → X, Continuous F ∧
      F ⟨0, by norm_num⟩ = p ∧ F ⟨1, by norm_num⟩ = q ∧
      ∀ s t, dist (F s) (F t) = dist p q * dist s t := by
  obtain ⟨F, _, hF⟩ := (isCompact_univ : IsCompact (univ : Set (Icc (0 : ℝ) 1 → X)))
    |>.exists_mapClusterPt (u := f) (f := atTop) (by simp)
  obtain ⟨U, hU, hFU⟩ := mapClusterPt_iff_ultrafilter.mp hF
  have heval (s : Icc (0 : ℝ) 1) : Tendsto (fun n => f n s) U (𝓝 (F s)) :=
    ((continuous_apply s).tendsto F).comp hFU
  have heq (s t : Icc (0 : ℝ) 1) : dist (F s) (F t) = dist p q * dist s t := by
    have hh : |dist (F s) (F t) - dist p q * dist s t| ≤ 0 :=
      le_of_tendsto_of_tendsto
        (((heval s).dist (heval t)).sub ((hL.mono_left hU).mul_const (dist s t))).abs
        (hε.mono_left hU) (Eventually.of_forall fun n => hdist n s t)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  have hLip : LipschitzWith (nndist p q) F :=
    LipschitzWith.of_dist_le_mul fun s t => (heq s t).le
  exact ⟨F, hLip.continuous, tendsto_nhds_unique (heval _) (hp.mono_left hU),
    tendsto_nhds_unique (heval _) (hq.mono_left hU), heq⟩

/-- Extend an exact interval metric segment constantly beyond its endpoints,
with physical distance as parameter and global Lipschitz constant one. -/
theorem exists_fitted_curve_of_interval_segment
    {X : Type*} [MetricSpace X] {p q : X} (F : Icc (0 : ℝ) 1 → X)
    (h0 : F ⟨0, by norm_num⟩ = p) (h1 : F ⟨1, by norm_num⟩ = q)
    (hF : ∀ s t, dist (F s) (F t) = dist p q * dist s t) :
    ∃ σ : ℝ → X, LipschitzWith 1 σ ∧ σ 0 = p ∧ σ (dist p q) = q ∧
      ∀ s ∈ Icc (0 : ℝ) (dist p q), ∀ t ∈ Icc (0 : ℝ) (dist p q),
        dist (σ s) (σ t) = |s - t| := by
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with hd | hd
  · have hpq : p = q := dist_eq_zero.mp hd.symm
    refine ⟨fun _ => p, LipschitzWith.of_dist_le_mul (by intro s t; simp), rfl, hpq, ?_⟩
    intro s hs t ht
    have hs0 : s = 0 := by simp only [← hd, mem_Icc] at hs; linarith
    have ht0 : t = 0 := by simp only [← hd, mem_Icc] at ht; linarith
    simp only [hs0, ht0, sub_self, abs_zero, dist_self]
  let π : ℝ → Icc (0 : ℝ) (dist p q) := projIcc 0 (dist p q) hd.le
  let φ (s : ℝ) : Icc (0 : ℝ) 1 :=
    ⟨(π s : ℝ) / dist p q,
      div_nonneg (π s).property.1 hd.le, (div_le_one hd).mpr (π s).property.2⟩
  let σ : ℝ → X := fun s => F (φ s)
  have hformula (s t : ℝ) : dist (σ s) (σ t) = |(π s : ℝ) - (π t : ℝ)| := by
    rw [hF]
    change dist p q * |(π s : ℝ) / dist p q - (π t : ℝ) / dist p q| = _
    rw [← sub_div, abs_div, abs_of_pos hd]
    field_simp
  have hLip : LipschitzWith 1 σ := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [hformula]
    exact (LipschitzWith.projIcc hd.le).dist_le_mul s t
  have hφ0 : φ 0 = ⟨0, by norm_num⟩ := by
    apply Subtype.ext
    simp [φ, π]
  have hφ1 : φ (dist p q) = ⟨1, by norm_num⟩ := by
    apply Subtype.ext
    simp [φ, π, hd.ne']
  refine ⟨σ, hLip, (congrArg F hφ0).trans h0, (congrArg F hφ1).trans h1, ?_⟩
  intro s hs t ht
  rw [hformula]
  simp only [π, projIcc_of_mem hd.le hs, projIcc_of_mem hd.le ht]

end Metric
