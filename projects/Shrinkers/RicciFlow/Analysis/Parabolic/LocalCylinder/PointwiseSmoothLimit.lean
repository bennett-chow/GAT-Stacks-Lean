/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.CommonSmoothCylinders
import RicciFlow.Analysis.Parabolic.LocalCylinder.MixedJetEquationLimit
import RicciFlow.Analysis.Parabolic.LocalCylinder.TimeRestriction
import RicciFlow.Analysis.Parabolic.LocalCylinder.OperatorCommutation

/-! # An already identified pointwise limit inherits local closed-cylinder heat regularity -/
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology NNReal
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

/-- Local compactness proves smoothness and the actual equation for a supplied
pointwise limit. The compactness subsequence is local; uniqueness of pointwise
limits identifies it with the same already fixed function, including the top face. -/
theorem smooth_equation_of_pointwise_limit_and_mixed_bounds
    {a c b r : ℝ} (hac : a < c) (hcb : c < b) (hr : 0 < r)
    {U : Set E} (hU : IsOpen U) (x₀ : E) (hball : closedBall x₀ r ⊆ U)
    (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (f : ℕ → ℝ → E → ℝ) (u : ℝ → E → ℝ)
    (hf : ∀ n, ContDiffOn ℝ ∞ (Function.uncurry (f n)) (Icc a b ×ˢ U))
    (hb : ∀ k m, ∃ C : ℝ≥0, ∀ n, ∀ t ∈ Icc c b, ∀ x ∈ closedBall x₀ r,
      ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k
        (fun s => f n s y) (Icc c b) t) x‖ ≤ C)
    (heq : ∀ n, ∀ t ∈ Icc a b, ∀ x ∈ U, cylinderOperator a b e A drift (f n) t x = 0)
    (hlim : ∀ t ∈ Icc c b, ∀ x ∈ ball x₀ r,
      Tendsto (fun n => f n t x) atTop (𝓝 (u t x))) :
    ContDiffOn ℝ ∞ (Function.uncurry u) (Icc c b ×ˢ ball x₀ r) ∧
      ∀ t ∈ Icc c b, ∀ x ∈ ball x₀ r, cylinderOperator c b e A drift u t x = 0 := by
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc hac.le le_rfl
  obtain ⟨φ, v, hφ, hv⟩ :=
    RicciFlow.Analysis.Calculus.Compactness.exists_common_smooth_cylinder_limits
      (fun _ : Unit => c) (fun _ => b) (fun _ => hcb) (fun _ => U)
      (fun _ => closedBall x₀ r) (fun _ => hU) (fun _ => convex_closedBall _ _)
      (fun _ => isCompact_closedBall _ _) (fun _ => hball) (fun _ => f)
      (fun _ => Eventually.of_forall (fun n => (hf n).mono (Set.prod_mono hsub (Subset.refl U))))
      (fun _ k m => by
        obtain ⟨C, hC⟩ := hb k m
        exact ⟨C, Eventually.of_forall hC⟩)
  have hh := hv ()
  rw [interior_closedBall _ hr.ne'] at hh
  have hvu (t : ℝ) (ht : t ∈ Icc c b) (x : E) (hx : x ∈ ball x₀ r) : v () t x = u t x :=
    tendsto_nhds_unique (hh.2.1.tendsto_at (x := (t, x)) ⟨ht, hx⟩)
      ((hlim t ht x hx).comp hφ.tendsto_atTop)
  refine ⟨hh.1.congr (fun p hp => (hvu p.1 hp.1 p.2 hp.2).symm), ?_⟩
  intro t ht x hx
  have hjet (k m : ℕ) : Tendsto
      (fun n => iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k
        (fun s => f (φ n) s y) (Icc c b) t) x) atTop
      (𝓝 (iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k
        (fun s => v () s y) (Icc c b) t) x)) :=
    (hh.2.2 k m).tendsto_at (x := (t, x)) ⟨ht, hx⟩
  have hpde : ∀ᶠ n in atTop,
      cylinderOperator c b e A drift (f (φ n)) t x = (0 : ℝ) * f (φ n) t x := by
    apply Eventually.of_forall
    intro n
    have htime : DifferentiableWithinAt ℝ (fun s => f (φ n) s x) (Icc a b) t :=
      (((hf (φ n)).comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun _ hs => ⟨hs, hball (ball_subset_closedBall hx)⟩)) t (hsub ht)).differentiableWithinAt
          (by simp)
    rw [cylinderOperator_time_restrict hcb hsub ht e A drift (f (φ n)) x htime]
    simpa only [zero_mul] using heq (φ n) t (hsub ht) x (hball (ball_subset_closedBall hx))
  have hop : cylinderOperator c b e A drift (v ()) t x = 0 := by
    have hh' : cylinderOperator c b e A drift (v ()) t x = (0 : ℝ) * v () t x :=
      cylinder_equation_of_mixed_jet_limits c b e t x (fun _ => A) A
        (fun _ => drift) drift (fun _ _ _ => 0) (fun _ _ => 0)
        (fun n => f (φ n)) (v ()) (fun _ _ => tendsto_const_nhds) tendsto_const_nhds
        tendsto_const_nhds hjet hpde
    simpa only [zero_mul] using hh'
  rw [← cylinderOperator_congr_on isOpen_ball e A drift (v ()) u hvu ht hx]
  exact hop

end RicciFlow.Analysis.Parabolic.LocalCylinder
