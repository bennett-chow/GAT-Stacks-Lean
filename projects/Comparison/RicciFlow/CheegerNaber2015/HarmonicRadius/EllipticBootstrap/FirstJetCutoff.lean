/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.Extension

/-! # Cutoff and extension of first derivatives with controlled Hölder seminorm -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {c : E} {r R : ℝ} {α : ℝ≥0}

theorem cutoff_exists_holderWith_fderiv {U : Set E} (hU : IsOpen U) {χ f : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ closedBall c r) (hr : r < R)
    (hRU : closedBall c R ⊆ U) (hf : ContDiffOn ℝ 1 f U) (hα : α ≤ 1) {C : ℝ≥0}
    (hH : HolderOnWith C α (fderiv ℝ f) (closedBall c R)) :
    ∃ K, HolderWith K α (fderiv ℝ (fun x => χ x * f x)) := by
  let S := closedBall c R
  have hc : HasCompactSupport χ := (isCompact_closedBall c r).of_isClosed_subset
    (isClosed_tsupport _) hs
  have hsub := hs.trans ((closedBall_subset_closedBall hr.le).trans hRU)
  have hF := cutoff_contDiff_of_local hU (hχ.of_le (by simp) : ContDiff ℝ 1 χ) hsub hf
  obtain ⟨Mχ, Kχ, hMχ, hKχ⟩ := exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport
    (hχ.of_le (by simp)) hc hα
  obtain ⟨Mdχ, Kdχ, hMdχ, hKdχ⟩ := exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport
    (hχ.fderiv_right (m := 1) (by simp)) (hc.fderiv ℝ) hα
  obtain ⟨Mf, Kf, hMf, hKf⟩ := exists_norm_bound_and_holderWith_restrict_of_contDiffOn_isCompact
    (isCompact_closedBall c R) (convex_closedBall c R) (hf.mono hRU) hα
  obtain ⟨Md, hMd⟩ := exists_norm_bound_of_continuousOn_isCompact (isCompact_closedBall c R)
    (((hf.fderiv_of_isOpen (m := 0) hU (by simp)).continuousOn).mono hRU)
  obtain ⟨K₁, h₁⟩ := exists_holderOnWith_smul_of_bounded (hKχ.holderOnWith S) hH
    (fun x _ => hMχ x) hMd
  obtain ⟨K₂, h₂⟩ := exists_holderOnWith_smul_of_bounded (HolderWith.restrict_iff.mp hKf)
    (hKdχ.holderOnWith S) hMf (fun x _ => hMdχ x)
  apply exists_holderWith_of_support_gap (C := K₁ + K₂) (hF.continuous_fderiv one_ne_zero)
    ((tsupport_fderiv_subset ℝ).trans (tsupport_mul_subset_left.trans hs)) hr
  have hh : HolderOnWith (K₁ + K₂) α
      (fun x => χ x • fderiv ℝ f x + f x • fderiv ℝ χ x) S :=
    HolderWith.restrict_iff.mp (holderWith_add (HolderWith.restrict_iff.mpr h₁)
      (HolderWith.restrict_iff.mpr h₂))
  have hval x (hx : x ∈ S) := fderiv_fun_mul (hχ.differentiable (by simp) x)
    ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hRU hx)))
  intro x hx y hy
  rw [hval x (ball_subset_closedBall hx), hval y (ball_subset_closedBall hy)]
  exact hh x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)

theorem locallyHolderOn_of_contDiffOn_one {U : Set E} (hU : IsOpen U) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiffOn ℝ 1 f U)
    (hα : α ≤ 1) : LocallyHolderOn α f U := by
  intro x hx
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨C, hC⟩ := exists_holderWith_restrict_of_contDiffOn_isCompact
    (isCompact_closedBall x R) (convex_closedBall x R) (hf.mono hRU) hα
  exact ⟨closedBall x R, closedBall_mem_nhds x hR, C, HolderWith.restrict_iff.mp hC⟩

omit [NormedSpace ℝ E] [ProperSpace E] in
theorem exists_closedBall_of_finite_holder_germs {ι F : Type*} [Finite ι]
    [NormedAddCommGroup F] {U W : Set E} {f : ι → E → F} {x : E} (hx : x ∈ U)
    (hw : W ∈ 𝓝 x) (h : ∀ i, LocallyHolderOn α (f i) U) : ∃ R : ℝ,
    0 < R ∧ closedBall x R ⊆ W ∧ ∀ i, ∃ C, HolderOnWith C α (f i) (closedBall x R) := by
  classical
  choose V hV C hC using fun i => h i x hx
  have hh : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ V i := eventually_all.mpr hV
  have hset : W ∩ {y | ∀ i, y ∈ V i} ∈ 𝓝 x := inter_mem hw hh
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hset
  refine ⟨R, hR, fun y hy => (hRU hy).1, fun i => ⟨C i, (hC i).mono ?_⟩⟩
  exact fun y hy => (hRU hy).2 i

end DifferentialGeometry.HarmonicRadius
