/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.UniformSpace.CompactFamilyBounds
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Low-order local hypotheses select a genuine quantitative ODE box. -/
noncomputable section
open Set Metric Filter Topology

namespace ParametricODE

variable {P W E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Only the field, its actual state derivative, and the initial data are needed to choose
one parameter neighborhood, a precompact initial neighborhood, and a strict escape margin. -/
theorem exists_local_box (F : P → ℝ → E → E) (ξ : P → W → E)
    {J : Set ℝ} {Ω : Set E} {W₀ : Set W}
    (hJ : IsOpen J) (hΩ : IsOpen Ω) (hW₀ : IsOpen W₀) (h0 : 0 ∈ J)
    (hF : ContinuousOn (fun q : P × (ℝ × E) => F q.1 q.2.1 q.2.2)
      (univ ×ˢ (J ×ˢ Ω)))
    (hd : ContinuousOn (fun q : P × (ℝ × E) => fderiv ℝ (F q.1 q.2.1) q.2.2)
      (univ ×ˢ (J ×ˢ Ω)))
    (hξ : ContinuousOn (fun q : P × W => ξ q.1 q.2) (univ ×ˢ W₀))
    (p₀ : P) (w₀ : W) (hw₀ : w₀ ∈ W₀) (hz₀ : ξ p₀ w₀ ∈ Ω) :
    ∃ U : Set P, ∃ V : Set W, ∃ R R₀ M L T : ℝ,
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen V ∧ w₀ ∈ V ∧ IsCompact (closure V) ∧
      closure V ⊆ W₀ ∧ 0 < R₀ ∧ R₀ < R ∧ 0 < M ∧ 0 < L ∧ 0 < T ∧
      Icc (-T) T ×ˢ closedBall (ξ p₀ w₀) R ⊆ J ×ˢ Ω ∧ T * M < R - R₀ ∧
      (∀ p ∈ U, ∀ w ∈ closure V, ‖ξ p w - ξ p₀ w₀‖ ≤ R₀) ∧
      (∀ p ∈ U, ∀ t ∈ Icc (-T) T, ∀ z ∈ closedBall (ξ p₀ w₀) R,
        ‖F p t z‖ ≤ M ∧ ‖fderiv ℝ (F p t) z‖ ≤ L) := by
  obtain ⟨δ, hδ, hδJ⟩ := Metric.isOpen_iff.mp hJ 0 h0
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩ (ξ p₀ w₀) hz₀
  let a : ℝ := δ / 2
  let R : ℝ := r / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have htime : Icc (-a) a ⊆ J := by
    intro t ht
    apply hδJ
    rw [mem_ball, Real.dist_eq, sub_zero]
    have hta : |t| ≤ a := abs_le.mpr ht
    dsimp [a] at *
    linarith
  have hstate : closedBall (ξ p₀ w₀) R ⊆ Ω := by
    intro z hz
    apply hrΩ
    rw [mem_ball] at *
    have hh := mem_closedBall.mp hz
    dsimp [R] at hh
    linarith
  let C := Icc (-a) a ×ˢ closedBall (ξ p₀ w₀) R
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨m, hm, U₁, A, hU₁, _, hp₁, hCA, hb⟩ :=
    ContinuousOn.exists_norm_lt_on_open_prod
      (H := fun p q => (F p q.1 q.2, fderiv ℝ (F p q.1) q.2))
      (hF.prodMk hd) (isOpen_univ.prod (hJ.prod hΩ))
      (p := p₀) hC (fun q hq => ⟨mem_univ _, htime hq.1, hstate hq.2⟩)
  obtain ⟨U₂, B, hU₂, hB, hp₂, hwB, hinit⟩ :=
    hξ.exists_open_prod_mapsTo (isOpen_univ.prod hW₀) (p := p₀)
      (K := {w₀}) isCompact_singleton (by
        intro w hw
        obtain rfl := mem_singleton_iff.mp hw
        exact ⟨mem_univ _, hw₀⟩)
      (O := ball (ξ p₀ w₀) (R / 2)) isOpen_ball (by
        intro w hw
        obtain rfl := mem_singleton_iff.mp hw
        exact mem_ball_self (by positivity))
  obtain ⟨C₁, hC₁, hwC₁, hC₁B⟩ := exists_compact_between
    isCompact_singleton hB hwB
  let V := interior C₁
  have hwV : w₀ ∈ V := hwC₁ (mem_singleton _)
  have hcl : closure V ⊆ C₁ := closure_minimal interior_subset hC₁.isClosed
  let T := min a ((R / 2) / (m + 1))
  have hT : 0 < T := lt_min ha (div_pos (by positivity) (by positivity))
  have hTa : T ≤ a := min_le_left _ _
  have hTm : T * (m + 1) ≤ R / 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨U₁ ∩ U₂, V, R, R / 2, m, m, T, hU₁.inter hU₂, ⟨hp₁, hp₂⟩,
    isOpen_interior, hwV, hC₁.of_isClosed_subset isClosed_closure hcl, ?_,
    by positivity, by linarith, hm, hm, hT, ?_, by nlinarith, ?_, ?_⟩
  · intro w hw
    exact (hinit p₀ hp₂ w (hC₁B (hcl hw))).1.2
  · rintro ⟨t, z⟩ ⟨ht, hz⟩
    exact ⟨htime ⟨by linarith [ht.1], by linarith [ht.2]⟩, hstate hz⟩
  · intro p hp w hw
    exact (mem_ball_iff_norm.mp (hinit p hp.2 w (hC₁B (hcl hw))).2).le
  · intro p hp t ht z hz
    have hh := (hb p hp.1 (t, z)
      (hCA ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hz⟩)).2
    exact ⟨(le_trans (le_max_left _ _) (le_of_lt hh)),
      (le_trans (le_max_right _ _) (le_of_lt hh))⟩

end ParametricODE
