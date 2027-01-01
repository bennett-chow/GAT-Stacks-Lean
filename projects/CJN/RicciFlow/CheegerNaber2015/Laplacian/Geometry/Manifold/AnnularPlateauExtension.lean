/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.SmoothLocalExtension

/-! Smooth extension of an interior annular plateau without boundary traces. -/
noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Interior constant collars permit a smooth extension across both boundary
levels. No trace or continuity of the input on either boundary is required. -/
theorem exists_smooth_annular_plateau_extension
    {d f : M → ℝ} (hd : Continuous d) {a b c e : ℝ}
    (hab : a < b) (hbc : b < c) (hce : c < e)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f {x | d x ∈ Ioo a e})
    (hf01 : ∀ x, d x ∈ Ioo a e → f x ∈ Icc (0 : ℝ) 1)
    (hinner : ∀ x, d x ∈ Ioc a b → f x = 1)
    (houter : ∀ x, d x ∈ Ico c e → f x = 0) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ x, F x ∈ Icc (0 : ℝ) 1) ∧
      EqOn F f {x | d x ∈ Ioo a e} ∧
      (∀ x, d x ≤ b → F x = 1) ∧
      (∀ x, c ≤ d x → F x = 0) ∧
      (∀ x, d x ∈ Ioo a e → F =ᶠ[𝓝 x] f) ∧
      (∀ x, d x < b → F =ᶠ[𝓝 x] (fun _ => (1 : ℝ))) ∧
      (∀ x, c < d x → F =ᶠ[𝓝 x] (fun _ => (0 : ℝ))) := by
  classical
  let F := fun x => if d x ≤ a then 1 else if e ≤ d x then 0 else f x
  have hFeq : EqOn F f {x | d x ∈ Ioo a e} := by
    intro x hx
    simp only [F, ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_le.mpr hx.2)]
  have hFi : ∀ x, d x ≤ b → F x = 1 := by
    intro x hx
    by_cases hxa : d x ≤ a
    · simp only [F, ite_eq_left hxa]
    · have hxe : d x < e := hx.trans_lt (hbc.trans hce)
      simp only [F, ite_eq_right hxa, ite_eq_right (not_le.mpr hxe)]
      exact hinner x ⟨lt_of_not_ge hxa, hx⟩
  have hFo : ∀ x, c ≤ d x → F x = 0 := by
    intro x hx
    have hxa : a < d x := (hab.trans hbc).trans_le hx
    by_cases hxe : e ≤ d x
    · simp only [F, ite_eq_right (not_le.mpr hxa), ite_eq_left hxe]
    · simp only [F, ite_eq_right (not_le.mpr hxa), ite_eq_right hxe]
      exact houter x ⟨hx, lt_of_not_ge hxe⟩
  have hFeqN : ∀ x, d x ∈ Ioo a e → F =ᶠ[𝓝 x] f := by
    intro x hx
    filter_upwards [(isOpen_Ioo.preimage hd).mem_nhds hx] with y hy
    exact hFeq hy
  have hFiN : ∀ x, d x < b → F =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    intro x hx
    filter_upwards [(isOpen_lt hd continuous_const).mem_nhds hx] with y hy
    exact hFi y hy.le
  have hFoN : ∀ x, c < d x → F =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    intro x hx
    filter_upwards [(isOpen_lt continuous_const hd).mem_nhds hx] with y hy
    exact hFo y hy.le
  refine ⟨F, ?_, ?_, hFeq, hFi, hFo, hFeqN, hFiN, hFoN⟩
  · intro x
    by_cases hxi : d x < b
    · exact contMDiffAt_const.congr_of_eventuallyEq (hFiN x hxi)
    by_cases hxo : c < d x
    · exact contMDiffAt_const.congr_of_eventuallyEq (hFoN x hxo)
    have hx : d x ∈ Ioo a e :=
      ⟨hab.trans_le (not_lt.mp hxi), (not_lt.mp hxo).trans_lt hce⟩
    exact (hf.contMDiffAt ((isOpen_Ioo.preimage hd).mem_nhds hx)).congr_of_eventuallyEq
      (hFeqN x hx)
  · intro x
    by_cases hxa : d x ≤ a
    · rw [show F x = 1 from hFi x (hxa.trans hab.le)]
      norm_num
    by_cases hxe : e ≤ d x
    · rw [show F x = 0 from hFo x (hce.le.trans hxe)]
      norm_num
    have hx : d x ∈ Ioo a e := ⟨lt_of_not_ge hxa, lt_of_not_ge hxe⟩
    rw [hFeq hx]
    exact hf01 x hx
