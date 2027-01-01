/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Topology.MetricSpace.AsymptoticLipschitz
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-! Buffered finite local slope patches selected entirely in the target space.
A continuous majorant of the actual asymptotic slope determines each local
Lipschitz constant. Compactness gives finitely many centers, and a uniform
positive distortion tolerance is chosen before any source map is supplied. -/

noncomputable section
open Set Filter
open scoped Topology NNReal ENNReal
namespace Metric
variable {Y : Type*} [PseudoMetricSpace Y]

/-- A continuous majorant of the local asymptotic slope gives buffered local
Lipschitz patches, with constants no larger than the global Lipschitz bound. -/
theorem exists_buffered_lipschitz_patch
    {φ : Y → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    {A : Y → ℝ} (hA : Continuous A)
    (hmajor : ∀ x, (asymptoticLipschitz φ x).toReal ≤ A x)
    {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) (x : Y) :
    ∃ r > 0, r ≤ b ∧ ∃ K : ℝ≥0, K ≤ L ∧
      LipschitzOnWith K φ (ball x (8 * r)) ∧
      ∀ y ∈ ball x (8 * r), (K : ℝ) < A y + ε := by
  have hfinite : asymptoticLipschitz φ x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (asymptoticLipschitz_le hφ x)
  have hAx : 0 ≤ A x := ENNReal.toReal_nonneg.trans (hmajor x)
  have hcut : asymptoticLipschitz φ x < ENNReal.ofReal (A x + ε / 2) := by
    rw [← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hmajor x, hε])
  obtain ⟨a, ha, K, hK, hKcut⟩ := asymptoticLipschitz_lt_iff.mp hcut
  have hKreal : (K : ℝ) < A x + ε / 2 := by
    have hh := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top ENNReal.ofReal_ne_top).mpr hKcut
    simpa only [ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ A x + ε / 2)] using hh
  let k := min K L
  have hkK : k ≤ K := min_le_left _ _
  have hkL : k ≤ L := min_le_right _ _
  have hk : LipschitzOnWith k φ (ball x a) := by
    by_cases hKL : K ≤ L
    · simpa only [k, min_eq_left hKL] using hK
    · simpa only [k, min_eq_right (le_of_not_ge hKL)] using hφ.lipschitzOnWith (s := ball x a)
  have hevent : ∀ᶠ y in 𝓝 x, (k : ℝ) < A y + ε := by
    apply (hA.continuousAt.add_const ε).eventually (isOpen_Ioi.mem_nhds ?_)
    have hkk : (k : ℝ) ≤ K := NNReal.coe_le_coe.mpr hkK
    change (k : ℝ) < A x + ε
    linarith only [hkk, hKreal, hε]
  obtain ⟨c, hc, hcball⟩ := Metric.mem_nhds_iff.mp hevent
  let r := min b (min a c / 16)
  have hr : 0 < r := lt_min hb (div_pos (lt_min ha hc) (by norm_num))
  have hra : 8 * r ≤ a := by
    have h := min_le_right b (min a c / 16)
    have ha' := min_le_left a c
    dsimp only [r]
    linarith only [h, ha', ha]
  have hrc : 8 * r ≤ c := by
    have h := min_le_right b (min a c / 16)
    have hc' := min_le_right a c
    dsimp only [r]
    linarith only [h, hc', hc]
  refine ⟨r, hr, min_le_left _ _, k, hkL, hk.mono (ball_subset_ball hra), ?_⟩
  intro y hy
  exact hcball (ball_subset_ball hrc hy)

/-- A compact observation set has a finite cover by buffered slope patches
whose centers stay in the observation set. -/
theorem exists_finite_buffered_lipschitz_patches
    {φ : Y → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    {A : Y → ℝ} (hA : Continuous A)
    (hmajor : ∀ x, (asymptoticLipschitz φ x).toReal ≤ A x)
    {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) {K : Set Y} (hK : IsCompact K) :
    ∃ (s : Finset Y) (r : Y → ℝ) (C : Y → ℝ≥0),
      (∀ z ∈ s, z ∈ K ∧ 0 < r z ∧ r z ≤ b ∧ C z ≤ L ∧
        LipschitzOnWith (C z) φ (ball z (8 * r z)) ∧
        ∀ y ∈ ball z (8 * r z), (C z : ℝ) < A y + ε) ∧
      K ⊆ ⋃ z ∈ s, ball z (r z) := by
  classical
  choose r hr hrb C hCL hC hmajorC using fun x =>
    exists_buffered_lipschitz_patch hφ hA hmajor hε hb x
  obtain ⟨s, hsK, hsfin, hscover⟩ := hK.elim_finite_subcover_image
    (b := K) (c := fun x => ball x (r x)) (fun _ _ => isOpen_ball)
    (fun x hx => mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (hr x)⟩)
  refine ⟨hsfin.toFinset, r, C, ?_, ?_⟩
  · intro z hz
    exact ⟨hsK (hsfin.mem_toFinset.mp hz), hr z, hrb z, hCL z, hC z, hmajorC z⟩
  · simpa only [hsfin.mem_toFinset] using hscover

/-- The patch radii and a positive distortion tolerance are chosen entirely on
the limit space, before any approximating source manifold or map is supplied. -/
theorem exists_uniform_buffered_slope_patches [ProperSpace Y]
    {φ : Y → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    {A : Y → ℝ} (hA : Continuous A)
    (hmajor : ∀ x, (asymptoticLipschitz φ x).toReal ≤ A x)
    (z : Y) {t b B R ε : ℝ} (htb : t < b) (hbB : b < B) (hBR : B < R)
    (hε : 0 < ε) :
    ∃ (s : Finset Y) (r : Y → ℝ) (C : Y → ℝ≥0) (τ : ℝ), 0 < τ ∧
      (∀ y ∈ s, y ∈ closedBall z B ∧ 0 < r y ∧ C y ≤ L ∧
        LipschitzOnWith (C y) φ (ball y (8 * r y)) ∧
        ∀ w ∈ ball y (8 * r y), (C y : ℝ) < A w + ε) ∧
      (closedBall z B ⊆ ⋃ y ∈ s, ball y (r y)) ∧
      ∀ δ : ℝ, 0 ≤ δ → δ < τ → t + δ < b ∧ b + δ ≤ B ∧
        ∀ y ∈ s, 2 * δ ≤ r y ∧ 4 * r y + B + 2 * δ < R := by
  classical
  obtain ⟨s, r, C, hp, hcover⟩ := exists_finite_buffered_lipschitz_patches
    hφ hA hmajor hε (div_pos (sub_pos.mpr hBR) (by norm_num : (0 : ℝ) < 16))
    (isCompact_closedBall z B)
  have hsmall (i : s) : ∀ᶠ δ : ℝ in 𝓝 0, 2 * δ < r i := by
    have ht : Tendsto (fun δ : ℝ => 2 * δ) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using
        (show Continuous (fun δ : ℝ => 2 * δ) by fun_prop).tendsto (0 : ℝ)
    exact ht.eventually (gt_mem_nhds (hp i i.property).2.1)
  have hbuffer (i : s) : ∀ᶠ δ : ℝ in 𝓝 0, 4 * r i + B + 2 * δ < R := by
    have h0 : 4 * r i + B < R := by
      have hb := (hp i i.property).2.2.1
      linarith only [hb, hBR]
    have ht : Tendsto (fun δ : ℝ => 4 * r i + B + 2 * δ)
        (𝓝 0) (𝓝 (4 * r i + B)) := by
      simpa only [mul_zero, add_zero] using
        (show Continuous (fun δ : ℝ => 4 * r i + B + 2 * δ) by fun_prop).tendsto (0 : ℝ)
    exact ht.eventually (gt_mem_nhds h0)
  have ht : ∀ᶠ δ : ℝ in 𝓝 0, t + δ < b := by
    have hh : Tendsto (fun δ : ℝ => t + δ) (𝓝 0) (𝓝 t) := by
      simpa only [add_zero] using
        (show Continuous (fun δ : ℝ => t + δ) by fun_prop).tendsto (0 : ℝ)
    exact hh.eventually (gt_mem_nhds htb)
  have hb : ∀ᶠ δ : ℝ in 𝓝 0, b + δ < B := by
    have hh : Tendsto (fun δ : ℝ => b + δ) (𝓝 0) (𝓝 b) := by
      simpa only [add_zero] using
        (show Continuous (fun δ : ℝ => b + δ) by fun_prop).tendsto (0 : ℝ)
    exact hh.eventually (gt_mem_nhds hbB)
  have hevent : ∀ᶠ δ : ℝ in 𝓝 0, t + δ < b ∧ b + δ ≤ B ∧
      ∀ i : s, 2 * δ ≤ r i ∧ 4 * r i + B + 2 * δ < R := by
    filter_upwards [ht, hb, Filter.eventually_all.mpr hsmall,
      Filter.eventually_all.mpr hbuffer] with δ hδt hδb hδsmall hδbuffer
    exact ⟨hδt, hδb.le, fun i => ⟨(hδsmall i).le, hδbuffer i⟩⟩
  obtain ⟨τ, hτ, hτball⟩ := Metric.mem_nhds_iff.mp hevent
  refine ⟨s, r, C, τ, hτ, ?_, hcover, ?_⟩
  · intro y hy
    exact ⟨(hp y hy).1, (hp y hy).2.1, (hp y hy).2.2.2⟩
  · intro δ hδ hδτ
    have hδball : δ ∈ ball (0 : ℝ) τ := by
      simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ] using hδτ
    obtain ⟨hδt, hδb, hδi⟩ := hτball hδball
    exact ⟨hδt, hδb, fun y hy => hδi ⟨y, hy⟩⟩

end Metric
