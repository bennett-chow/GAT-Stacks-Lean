/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Positive smooth extension of local real profiles

A cutoff with closed support inside the original smooth domain permits arbitrary
values outside that domain. The protected common interval is part of the output.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff

/-- Multiplication by a smooth cutoff only needs smoothness of the second
factor on an open neighborhood of the cutoff's closed support. -/
theorem contDiff_mul_of_tsupport_subset {χ f : ℝ → ℝ} {U : Set ℝ} {n : ℕ∞}
    (hχ : ContDiff ℝ n χ) (hf : ContDiffOn ℝ n f U) (hU : IsOpen U)
    (hs : tsupport χ ⊆ U) : ContDiff ℝ n (fun x => χ x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hs hx)))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).compl_mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

/-- Two locally smooth real functions have globally smooth extensions agreeing
on a common smaller interval; the first extension is everywhere positive if
its original value at zero is positive. No global regularity of the original
functions is assumed. -/
theorem exists_pos_contDiff_extensions {A B : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-ε) ε))
    (hB : ContDiffOn ℝ ∞ B (Ioo (-ε) ε)) (hA0 : 0 < A 0) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∃ A₁ B₁ : ℝ → ℝ,
      ContDiff ℝ ∞ A₁ ∧ ContDiff ℝ ∞ B₁ ∧ (∀ s, 0 < A₁ s) ∧
      EqOn A₁ A (Ioo (-r) r) ∧ EqOn B₁ B (Ioo (-r) r) := by
  have hn : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hp : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < A s :=
    (hA.contDiffAt hn).continuousAt.eventually (Ioi_mem_nhds hA0)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hn hp)
  let d : ℝ := min δ ε
  have hd : 0 < d := lt_min hδ hε
  have hdδ : d ≤ δ := min_le_left _ _
  have hdε : d ≤ ε := min_le_right _ _
  let χ : ContDiffBump (0 : ℝ) :=
    { rIn := d / 4
      rOut := 3 * d / 8
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hsδ : tsupport χ ⊆ Metric.ball 0 δ := by
    intro s hs
    rw [χ.tsupport_eq] at hs
    change dist s 0 ≤ 3 * d / 8 at hs
    change dist s 0 < δ
    linarith
  have hsU : tsupport χ ⊆ Ioo (-ε) ε := fun s hs => (hδsub (hsδ hs)).1
  have hsA : ∀ s ∈ tsupport χ, 0 < A s := fun s hs => (hδsub (hsδ hs)).2
  let A₁ : ℝ → ℝ := fun s => A 0 + χ s * (A s - A 0)
  let B₁ : ℝ → ℝ := fun s => B 0 + χ s * (B s - B 0)
  refine ⟨d / 4, by positivity, by linarith, A₁, B₁, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.add
      (contDiff_mul_of_tsupport_subset χ.contDiff (hA.sub contDiffOn_const) isOpen_Ioo hsU)
  · exact contDiff_const.add
      (contDiff_mul_of_tsupport_subset χ.contDiff (hB.sub contDiffOn_const) isOpen_Ioo hsU)
  · intro s
    by_cases hz : χ s = 0
    · simpa [A₁, hz] using hA0
    · have hsp : s ∈ tsupport χ := subset_closure hz
      have ha := hsA s hsp
      have hc : 0 < χ s := lt_of_le_of_ne χ.nonneg (Ne.symm hz)
      have hcle : χ s ≤ 1 := χ.le_one
      have hprod := mul_pos hc ha
      have hbase := mul_nonneg (sub_nonneg.mpr hcle) hA0.le
      dsimp only [A₁]
      nlinarith
  · intro s hs
    have hc : χ s = 1 := χ.one_of_mem_closedBall (by
      change dist s 0 ≤ d / 4
      rw [Real.dist_eq, sub_zero, abs_le]
      exact ⟨hs.1.le, hs.2.le⟩)
    simp [A₁, hc]
  · intro s hs
    have hc : χ s = 1 := χ.one_of_mem_closedBall (by
      change dist s 0 ≤ d / 4
      rw [Real.dist_eq, sub_zero, abs_le]
      exact ⟨hs.1.le, hs.2.le⟩)
    simp [B₁, hc]
