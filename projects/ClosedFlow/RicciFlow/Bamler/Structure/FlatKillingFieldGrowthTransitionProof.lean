/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatKillingFieldGrowthChildren

/-! # (β1a-2-i-c) over local Mazur–Ulam: linear parts in two Euclidean charts have equal norm

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7138.
Proves `FlatChartTransitionNormStatement` (`FlatKillingFieldGrowthChildren.lean`) over the shared
route child (β1a-1b) `LocalMazurUlamStatement`. Near `Ψ₁ y` the transition `Ψ₂ Ψ₁⁻¹` is
distance-preserving on a ball, hence `u ↦ O u + c` there; the chain rule gives
`S₂ (O u + c) + b₂ = O (S₁ u + b₁)` on the ball, so `S₂ O = O S₁`, and the norms agree.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry Topology Metric
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **(β1a-2-i-c) over (β1a-1b).** -/
theorem flatChartTransitionNorm_of_localMazurUlam (hMU : LocalMazurUlamStatement) :
    FlatChartTransitionNormStatement.{u} := by
  intro d _ M _ _ _ _ g Ψ₁ Ψ₂ hd₁ hd₂ X S₁ S₂ b₁ b₂ h₁ h₂ y hy₁ hy₂
  -- the overlap, seen in the first chart
  have hcs : ContinuousOn Ψ₁.symm Ψ₁.target := Ψ₁.symm.contMDiffOn.continuousOn
  have hWo : IsOpen (Ψ₁.target ∩ Ψ₁.symm ⁻¹' Ψ₂.source) :=
    hcs.isOpen_inter_preimage Ψ₁.open_target Ψ₂.open_source
  have hu₀ : Ψ₁ y ∈ Ψ₁.target ∩ Ψ₁.symm ⁻¹' Ψ₂.source := by
    refine ⟨Ψ₁.toPartialEquiv.map_source hy₁, ?_⟩
    change Ψ₁.symm (Ψ₁ y) ∈ Ψ₂.source
    rw [show Ψ₁.symm (Ψ₁ y) = y from Ψ₁.toPartialEquiv.left_inv hy₁]
    exact hy₂
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWo _ hu₀
  set B := ball (Ψ₁ y) r with hB
  have hBt : ∀ u ∈ B, u ∈ Ψ₁.target := fun u hu => (hball hu).1
  have hB1 : ∀ u ∈ B, Ψ₁.symm u ∈ Ψ₁.source := fun u hu =>
    Ψ₁.toPartialEquiv.map_target (hBt u hu)
  have hB2 : ∀ u ∈ B, Ψ₁.symm u ∈ Ψ₂.source := fun u hu => (hball hu).2
  have hBr : ∀ u ∈ B, Ψ₁ (Ψ₁.symm u) = u := fun u hu =>
    Ψ₁.toPartialEquiv.right_inv (hBt u hu)
  -- the transition is distance-preserving on the ball
  have hiso : ∀ u ∈ B, ∀ u' ∈ B,
      dist (Ψ₂ (Ψ₁.symm u)) (Ψ₂ (Ψ₁.symm u')) = dist u u' := by
    intro u hu u' hu'
    have he : edist (Ψ₂ (Ψ₁.symm u)) (Ψ₂ (Ψ₁.symm u')) = edist u u' := by
      rw [← hd₂ _ (hB2 u hu) _ (hB2 u' hu'), hd₁ _ (hB1 u hu) _ (hB1 u' hu'), hBr u hu,
        hBr u' hu']
    rw [dist_edist, dist_edist, he]
  obtain ⟨A, hA⟩ := hMU d B (fun u => Ψ₂ (Ψ₁.symm u)) isOpen_ball (convex_ball _ _) hiso
  set Lc : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    A.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap with hLc
  have hLn : ∀ v, ‖Lc v‖ = ‖v‖ := fun v => A.linearIsometryEquiv.norm_map v
  have hAu : ∀ u, A u = Lc u + A 0 := fun u => by
    have h := A.map_vsub u 0
    rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at h
    exact sub_eq_iff_eq_add.mp h.symm
  -- the chain rule on the ball
  have hrel : ∀ u ∈ B, S₂ (Lc u + A 0) + b₂ = Lc (S₁ u + b₁) := by
    intro u hu
    set z := Ψ₁.symm u with hz
    have hz1 : z ∈ Ψ₁.source := hB1 u hu
    have hz2 : z ∈ Ψ₂.source := hB2 u hu
    have hNo : IsOpen (Ψ₁.source ∩ Ψ₁ ⁻¹' B) :=
      Ψ₁.contMDiffOn.continuousOn.isOpen_inter_preimage Ψ₁.open_source isOpen_ball
    have hzN : z ∈ Ψ₁.source ∩ Ψ₁ ⁻¹' B := ⟨hz1, by
      change Ψ₁ z ∈ B
      rw [hBr u hu]
      exact hu⟩
    have heq : (fun w => Ψ₂ w) =ᶠ[𝓝 z] (fun w => Lc (Ψ₁ w) + A 0) := by
      filter_upwards [hNo.mem_nhds hzN] with w hw
      have hw' : Ψ₁.symm (Ψ₁ w) = w := Ψ₁.toPartialEquiv.left_inv hw.1
      have h := hA hw.2
      simp only [hw'] at h
      rw [h, hAu]
    have hd1 : HasMFDerivAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ₁ z
        (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ₁ z) :=
      (Ψ₁.mdifferentiableAt (by simp) hz1).hasMFDerivAt
    have hdA : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (fun v => Lc v + A 0) (Ψ₁ z) Lc :=
      (Lc.hasFDerivAt.add_const (A 0)).hasMFDerivAt
    have hcomp := (hdA.comp z hd1).congr_of_eventuallyEq heq
    have hm := DFunLike.congr_fun hcomp.mfderiv (X z)
    have hΨ2 : Ψ₂ z = Lc (Ψ₁ z) + A 0 := heq.eq_of_nhds
    rw [ContinuousLinearMap.comp_apply] at hm
    have e1 := h₁ z hz1
    have e2 := h₂ z hz2
    have hzu : Ψ₁ z = u := hBr u hu
    rw [hΨ2, hzu] at e2
    rw [hzu] at e1
    exact e2.symm.trans (hm.trans (congrArg Lc e1))
  -- the linear parts are conjugate
  have hsmall : ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < r → S₂ (Lc h) = Lc (S₁ h) := by
    intro h hh
    have hu0 : Ψ₁ y ∈ B := mem_ball_self hr
    have hu1 : Ψ₁ y + h ∈ B := by
      rw [hB, mem_ball, dist_self_add_left]
      exact hh
    have E0 := hrel _ hu0
    have E1 := hrel _ hu1
    simp only [map_add] at E0 E1
    calc S₂ (Lc h)
        = (S₂ (Lc (Ψ₁ y)) + S₂ (Lc h) + S₂ (A 0) + b₂) -
            (S₂ (Lc (Ψ₁ y)) + S₂ (A 0) + b₂) := by abel
      _ = (Lc (S₁ (Ψ₁ y)) + Lc (S₁ h) + Lc b₁) - (Lc (S₁ (Ψ₁ y)) + Lc b₁) := by
          rw [E1, E0]
      _ = Lc (S₁ h) := by abel
  have hconj : ∀ h : EuclideanSpace ℝ (Fin d), S₂ (Lc h) = Lc (S₁ h) := by
    intro h
    set s : ℝ := r / (2 * (‖h‖ + 1)) with hs
    have hs0 : 0 < s := by positivity
    have hsh : ‖s • h‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hs, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg h]
    have key := hsmall _ hsh
    simp only [map_smul] at key
    exact smul_right_injective _ hs0.ne' key
  -- the norms
  set O := A.linearIsometryEquiv with hO
  have hLO : ∀ v, Lc v = O v := fun _ => rfl
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
    calc ‖S₁ h‖ = ‖Lc (S₁ h)‖ := (hLn _).symm
      _ = ‖S₂ (Lc h)‖ := by rw [hconj]
      _ ≤ ‖S₂‖ * ‖Lc h‖ := S₂.le_opNorm _
      _ = ‖S₂‖ * ‖h‖ := by rw [hLn]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
    have hh : h = Lc (O.symm h) := by rw [hLO, LinearIsometryEquiv.apply_symm_apply]
    calc ‖S₂ h‖ = ‖S₂ (Lc (O.symm h))‖ := by rw [← hh]
      _ = ‖Lc (S₁ (O.symm h))‖ := by rw [hconj]
      _ = ‖S₁ (O.symm h)‖ := hLn _
      _ ≤ ‖S₁‖ * ‖O.symm h‖ := S₁.le_opNorm _
      _ = ‖S₁‖ * ‖h‖ := by rw [LinearIsometryEquiv.norm_map]

end RicciFlow.Bamler.Structure
