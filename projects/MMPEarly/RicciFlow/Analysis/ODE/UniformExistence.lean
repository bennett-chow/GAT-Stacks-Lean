/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import RicciFlow.Topology.UniformSpace.LocalFamilyConvergence

/-! # Uniform ODE existence with actual image control

The Picard theorem used here contracts an iterate. Its time restriction is
the escape bound, with no smallness restriction on the Lipschitz constant.
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped NNReal

namespace IsPicardLindelof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax}
  {x₀ x : E} {a r L K : ℝ≥0}

/-- Picard existence retains the quantitative escape and the actual closed-ball image. -/
theorem exists_solution_with_escape (hf : IsPicardLindelof f t₀ x₀ a r L K)
    (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → E, α t₀ = x ∧ Continuous α ∧
      (∀ t ∈ Icc tmin tmax,
        HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t) ∧
      (∀ t ∈ Icc tmin tmax, ‖α t - x₀‖ ≤ r + L * |t - t₀|) ∧
      (∀ t, α t ∈ closedBall x₀ a) := by
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, ?_, α.continuous_compProj, ?_, ?_,
    fun _ => α.compProj_mem_closedBall hf.mul_max_le⟩
  · rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · intro t ht
    apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
      α.continuous_compProj.continuousOn
      (fun _ _ => α.compProj_mem_closedBall hf.mul_max_le) x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  · intro t ht
    rw [ODE.FunSpace.compProj_of_mem ht]
    calc
      ‖α ⟨t, ht⟩ - x₀‖ ≤ ‖α ⟨t, ht⟩ - α t₀‖ + ‖α t₀ - x₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ L * |t - t₀| + r := add_le_add
        (by simpa only [dist_eq_norm, Subtype.dist_eq, Real.norm_eq_abs] using
          α.lipschitzWith.dist_le_mul ⟨t, ht⟩ t₀)
        (mem_closedBall_iff_norm.mp α.mem_closedBall₀)
      _ = r + L * |t - t₀| := add_comm _ _

end IsPicardLindelof

namespace ParametricODE

variable {P W E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A common quantitative box produces actual solutions, even when the Lipschitz constant
multiplied by the time length is large. Parameter and initial-label spaces are arbitrary. -/
theorem exists_solution_family_of_bounds (F : P → ℝ → E → E) (ξ : P → W → E)
    (z₀ : E) (R R₀ M L : ℝ≥0) (T : ℝ) (hT : 0 < T)
    (hescape : M * T ≤ R - R₀)
    (hξ : ∀ p w, ξ p w ∈ closedBall z₀ R₀)
    (ht : ∀ p, ∀ z ∈ closedBall z₀ R, ContinuousOn (F p · z) (Icc (-T) T))
    (hd : ∀ p, ∀ t ∈ Icc (-T) T, ∀ z ∈ closedBall z₀ R,
      DifferentiableAt ℝ (F p t) z)
    (hM : ∀ p, ∀ t ∈ Icc (-T) T, ∀ z ∈ closedBall z₀ R, ‖F p t z‖ ≤ M)
    (hL : ∀ p, ∀ t ∈ Icc (-T) T, ∀ z ∈ closedBall z₀ R,
      ‖fderiv ℝ (F p t) z‖ ≤ L) :
    ∃ γ : P → W → ℝ → E,
      (∀ p w, γ p w 0 = ξ p w) ∧
      (∀ p w, Continuous (γ p w)) ∧
      (∀ p w, ∀ t ∈ Ioo (-T) T, HasDerivAt (γ p w) (F p t (γ p w t)) t) ∧
      (∀ p w, ∀ t ∈ Icc (-T) T, ‖γ p w t - z₀‖ ≤ R₀ + M * |t|) ∧
      (∀ p w t, γ p w t ∈ closedBall z₀ R) ∧
      (∀ p w (α : ℝ → E), α 0 = ξ p w →
        (∀ t ∈ Ioo (-T) T,
          HasDerivAt α (F p t (α t)) t ∧ α t ∈ closedBall z₀ R) →
        EqOn α (γ p w) (Ioo (-T) T)) := by
  have lip (p : P) (t : ℝ) (ht' : t ∈ Icc (-T) T) :
      LipschitzOnWith L (F p t) (closedBall z₀ R) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (hd p t ht')
      (fun z hz => hL p t ht' z hz) (convex_closedBall z₀ R)
  have hpic (p : P) :
      IsPicardLindelof (F p) (⟨0, by constructor <;> linarith⟩ : Icc (-T) T)
        z₀ R R₀ M L :=
    ⟨lip p, ht p, hM p, by simpa using hescape⟩
  choose γ hγ using fun p w => (hpic p).exists_solution_with_escape (hξ p w)
  refine ⟨γ, fun p w => (hγ p w).1, fun p w => (hγ p w).2.1,
    ?_, ?_, fun p w => (hγ p w).2.2.2.2, ?_⟩
  · intro p w t ht'
    exact ((hγ p w).2.2.1 t (Ioo_subset_Icc_self ht')).hasDerivAt
      (Icc_mem_nhds ht'.1 ht'.2)
  · intro p w t ht'
    simpa using (hγ p w).2.2.2.1 t ht'
  · intro p w α hα hα'
    apply ODE_solution_unique_of_mem_Ioo
      (fun t ht' => lip p t (Ioo_subset_Icc_self ht'))
      (show 0 ∈ Ioo (-T) T by constructor <;> linarith) hα'
    · intro t ht'
      exact ⟨((hγ p w).2.2.1 t (Ioo_subset_Icc_self ht')).hasDerivAt
        (Icc_mem_nhds ht'.1 ht'.2), (hγ p w).2.2.2.2 t⟩
    · exact hα.trans (hγ p w).1.symm

end ParametricODE

namespace ParametricODE

variable {P W E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A globally bounded field and derivative produce a family on any fixed finite interval.
The finite time need not be small compared with the derivative bound. -/
theorem exists_solution_family_of_global_bounds (F : P → ℝ → E → E) (ξ : P → W → E)
    (R₀ M L T : ℝ≥0) (hT : 0 < T)
    (hξ : ∀ p w, ‖ξ p w‖ ≤ R₀)
    (ht : ∀ p z, ContinuousOn (F p · z) (Icc (-(T : ℝ)) T))
    (hd : ∀ p, ∀ t ∈ Icc (-(T : ℝ)) T, Differentiable ℝ (F p t))
    (hM : ∀ p, ∀ t ∈ Icc (-(T : ℝ)) T, ∀ z, ‖F p t z‖ ≤ M)
    (hL : ∀ p, ∀ t ∈ Icc (-(T : ℝ)) T, ∀ z, ‖fderiv ℝ (F p t) z‖ ≤ L) :
    ∃ γ : P → W → ℝ → E,
      (∀ p w, γ p w 0 = ξ p w) ∧
      (∀ p w, Continuous (γ p w)) ∧
      (∀ p w, ∀ t ∈ Ioo (-(T : ℝ)) T, HasDerivAt (γ p w) (F p t (γ p w t)) t) ∧
      (∀ p w, ∀ t ∈ Icc (-(T : ℝ)) T, ‖γ p w t‖ ≤ R₀ + M * |t|) ∧
      (∀ p w (α : ℝ → E), α 0 = ξ p w →
        (∀ t ∈ Ioo (-(T : ℝ)) T, HasDerivAt α (F p t (α t)) t) →
        EqOn α (γ p w) (Ioo (-(T : ℝ)) T)) := by
  obtain ⟨γ, hinit, hcont, hderiv, hesc, _, _⟩ :=
    exists_solution_family_of_bounds F ξ (0 : E) (R₀ + M * T) R₀ M L T
      (by exact_mod_cast hT) (by simp)
      (fun p w => by simpa [mem_closedBall_iff_norm] using hξ p w)
      (fun p z _ => ht p z) (fun p t ht' z _ => hd p t ht' z)
      (fun p t ht' z _ => hM p t ht' z) (fun p t ht' z _ => hL p t ht' z)
  refine ⟨γ, hinit, hcont, hderiv, ?_, ?_⟩
  · simpa only [sub_zero] using hesc
  · intro p w α hα hα'
    have hlip (t : ℝ) (ht' : t ∈ Ioo (-(T : ℝ)) T) :
        LipschitzWith L (F p t) :=
      lipschitzWith_of_nnnorm_fderiv_le (hd p t (Ioo_subset_Icc_self ht'))
        (fun z => hL p t (Ioo_subset_Icc_self ht') z)
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun t ht' => (hlip t ht').lipschitzOnWith)
      (show 0 ∈ Ioo (-(T : ℝ)) T by exact ⟨neg_neg_of_pos hT, hT⟩)
      (fun t ht' => ⟨hα' t ht', mem_univ _⟩)
      (fun t ht' => ⟨hderiv p w t ht', mem_univ _⟩) (hα.trans (hinit p w).symm)

end ParametricODE
