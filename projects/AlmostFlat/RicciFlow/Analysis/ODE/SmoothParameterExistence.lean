/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.UniformExistence
import RicciFlow.Analysis.ODE.ParametricRegularity

/-! # Fixed-time smooth ODE families with parameters in the velocity

The escape bound controls the common time. Only the derivative in the state
variable is bounded; derivatives in the external parameter need not obey any
uniform estimate. Smooth parameter dependence follows from the actual frozen-
parameter augmented equation and the existing solution regularity theorem.
-/

noncomputable section
open Set Metric
open scoped ContDiff NNReal
namespace ParametricODE
variable {P Q : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
private local instance : CompleteSpace Q := FiniteDimensional.complete ℝ Q

/-- A smooth parameter-dependent velocity satisfying a state box bound produces
an actual jointly smooth solution family on that fixed interval. No smallness
condition on the Lipschitz bound, and no bound on parameter derivatives, occurs. -/
theorem exists_smooth_parameter_family_of_bounds (F : ℝ × P × Q → Q)
    (hF : ContDiff ℝ ∞ F) {A : Set P} (hA : IsOpen A)
    (z₀ : Q) (R M L : ℝ≥0) (T : ℝ) (hT : 0 < T) (hescape : (M : ℝ) * T ≤ R)
    (hM : ∀ x ∈ A, ∀ t ∈ Icc (-T) T, ∀ z ∈ closedBall z₀ R, ‖F (t, x, z)‖ ≤ M)
    (hL : ∀ x ∈ A, ∀ t ∈ Icc (-T) T, ∀ z ∈ closedBall z₀ R,
      ‖fderiv ℝ (fun y => F (t, x, y)) z‖ ≤ L) :
    ∃ γ : ℝ × P → Q, ContDiffOn ℝ ∞ γ (Ioo (-T) T ×ˢ A) ∧
      (∀ x ∈ A, γ (0, x) = z₀) ∧
      (∀ x ∈ A, ∀ t ∈ Ioo (-T) T,
        HasDerivAt (fun s => γ (s, x)) (F (t, x, γ (t, x))) t) ∧
      (∀ x ∈ A, ∀ t ∈ Icc (-T) T, ‖γ (t, x) - z₀‖ ≤ M * |t|) ∧
      (∀ x ∈ A, ∀ t, γ (t, x) ∈ closedBall z₀ R) := by
  classical
  obtain ⟨α, hi, _, hd, hb, hs, _⟩ := exists_solution_family_of_bounds
    (fun (x : A) t z => F (t, x.val, z)) (fun (_ : A) (_ : Unit) => z₀)
    z₀ R 0 M L T hT (by simpa using hescape)
    (fun _ _ => mem_closedBall_self le_rfl)
    (fun x z _ => (hF.continuous.comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn)
    (fun x t _ z _ =>
      (hF.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
        (by simp) z)
    (fun x t ht z hz => hM x x.property t ht z hz)
    (fun x t ht z hz => hL x x.property t ht z hz)
  let γ : ℝ × P → Q := fun q => if hx : q.2 ∈ A then α ⟨q.2, hx⟩ () q.1 else z₀
  have hγ (x : P) (hx : x ∈ A) (t : ℝ) : γ (t, x) = α ⟨x, hx⟩ () t := by
    simp only [γ, dite_eq_left hx]
  have hinit (x : P) (hx : x ∈ A) : γ (0, x) = z₀ := by rw [hγ x hx, hi]
  have hode (x : P) (hx : x ∈ A) (t : ℝ) (ht : t ∈ Ioo (-T) T) :
      HasDerivAt (fun s => γ (s, x)) (F (t, x, γ (t, x))) t := by
    simpa only [hγ x hx] using hd ⟨x, hx⟩ () t ht
  let V : Unit → ℝ → Q × P → Q × P := fun _ t z => (F (t, z.2, z.1), 0)
  let a : Unit → P → Q × P := fun _ x => (z₀, x)
  let Γ : Unit → P → ℝ → Q × P := fun _ x t => (γ (t, x), x)
  have hV : ∀ p, ContDiffOn ℝ ∞ (Function.uncurry (V p))
      ((univ : Set ℝ) ×ˢ (univ : Set (Q × P))) := by
    intro p
    exact ((hF.comp (contDiff_fst.prodMk
      (contDiff_snd.snd.prodMk contDiff_snd.fst))).prodMk contDiff_const).contDiffOn
  have hΓ : ContDiffOn ℝ ∞ (fun q : ℝ × P => Γ () q.2 q.1) (Ioo (-T) T ×ˢ A) :=
    contDiffOn_solution hA isOpen_Ioo (convex_Ioo _ _) ⟨neg_neg_of_pos hT, hT⟩
      isOpen_univ isOpen_univ (subset_univ _)
      hV (fun _ => (contDiff_const.prodMk contDiff_id).contDiffOn)
      (fun _ x hx => Prod.ext (hinit x hx) rfl)
      (fun _ x hx t ht => (hode x hx t ht).prodMk (hasDerivAt_const t x))
      (fun _ _ _ _ _ => mem_univ _) ()
  refine ⟨γ, hΓ.fst, hinit, hode, ?_, ?_⟩
  · intro x hx t ht
    simpa only [hγ x hx, NNReal.coe_zero, zero_add] using hb ⟨x, hx⟩ () t ht
  · intro x hx t
    rw [hγ x hx]
    exact hs ⟨x, hx⟩ () t

end ParametricODE
