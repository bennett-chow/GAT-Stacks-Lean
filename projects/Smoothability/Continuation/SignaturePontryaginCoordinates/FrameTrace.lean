import Continuation.DiracPontryagin.PontryaginForm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The original Pontryagin form evaluated on an arbitrary four-frame. -/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
private theorem sum_perm_fin_succ {n : ℕ} (f : Equiv.Perm (Fin (n + 1)) → ℝ) :
    ∑ σ, f σ = ∑ p : Fin (n + 1), ∑ e : Equiv.Perm (Fin n),
      f (Equiv.Perm.decomposeFin.symm (p, e)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv Equiv.Perm.decomposeFin.symm _ _ (fun _ => rfl)).symm

private theorem sum_perm_four (f : Equiv.Perm (Fin 4) → ℝ) :
    ∑ σ, f σ = ∑ p : Fin 4, ∑ e : Equiv.Perm (Fin 3),
      f (Equiv.Perm.decomposeFin.symm (p, e)) :=
  sum_perm_fin_succ f

private theorem sum_perm_three (f : Equiv.Perm (Fin 3) → ℝ) :
    ∑ σ, f σ = ∑ p : Fin 3, ∑ e : Equiv.Perm (Fin 2),
      f (Equiv.Perm.decomposeFin.symm (p, e)) :=
  sum_perm_fin_succ f

private theorem sum_perm_two (f : Equiv.Perm (Fin 2) → ℝ) :
    ∑ σ, f σ = ∑ p : Fin 2, f (Equiv.swap 0 p) := by
  rw [sum_perm_fin_succ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_unique, Equiv.Perm.default_eq, Equiv.Perm.decomposeFin_symm_of_one]

private theorem decomposeFin_symm_apply_two_four (e : Equiv.Perm (Fin 3)) (p : Fin 4) :
    Equiv.Perm.decomposeFin.symm (p, e) 2 = Equiv.swap 0 p (e 1).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ e p 1

private theorem decomposeFin_symm_apply_three_four (e : Equiv.Perm (Fin 3)) (p : Fin 4) :
    Equiv.Perm.decomposeFin.symm (p, e) 3 = Equiv.swap 0 p (e 2).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ e p 2

private theorem decomposeFin_symm_apply_two_three (e : Equiv.Perm (Fin 2)) (p : Fin 3) :
    Equiv.Perm.decomposeFin.symm (p, e) 2 = Equiv.swap 0 p (e 1).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ e p 1

/-- The full antisymmetrization of a pair-antisymmetric, pair-symmetric
four-index function collapses to the three pairings, each counted eight times. -/
private theorem alt_sum_four (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ a b c d, F b a c d = -F a b c d) (h2 : ∀ a b c d, F c d a b = F a b c d) :
    ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * F (σ 0) (σ 1) (σ 2) (σ 3) =
      8 * (F 0 1 2 3 - F 0 2 1 3 + F 0 3 1 2) := by
  simp only [sum_perm_four, sum_perm_three, sum_perm_two, Fin.sum_univ_four,
    Fin.sum_univ_three, Fin.sum_univ_two, Equiv.Perm.decomposeFin.symm_sign,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_one,
    decomposeFin_symm_apply_two_four, decomposeFin_symm_apply_three_four,
    decomposeFin_symm_apply_two_three]
  simp [Equiv.swap_apply_def, Equiv.Perm.sign_swap']
  linarith [h1 0 1 2 3, h2 0 1 2 3, h1 0 1 3 2, h2 0 1 3 2, h1 0 2 1 3, h2 0 2 1 3,
    h1 0 2 3 1, h2 0 2 3 1, h1 0 3 1 2, h2 0 3 1 2, h1 0 3 2 1, h2 0 3 2 1,
    h1 1 0 2 3, h2 1 0 2 3, h1 1 0 3 2, h2 1 0 3 2, h1 1 2 0 3, h2 1 2 0 3,
    h1 1 2 3 0, h2 1 2 3 0, h1 1 3 0 2, h2 1 3 0 2, h1 1 3 2 0, h2 1 3 2 0,
    h1 2 0 1 3, h2 2 0 1 3, h1 2 0 3 1, h2 2 0 3 1, h1 2 1 0 3, h2 2 1 0 3,
    h1 2 1 3 0, h2 2 1 3 0, h1 2 3 0 1, h2 2 3 0 1, h1 2 3 1 0, h2 2 3 1 0,
    h1 3 0 1 2, h2 3 0 1 2, h1 3 0 2 1, h2 3 0 2 1, h1 3 1 0 2, h2 3 1 0 2,
    h1 3 1 2 0, h2 3 1 2 0, h1 3 2 0 1, h2 3 2 0 1, h1 3 2 1 0, h2 3 2 1 0]

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

private theorem riemannOp_toLinearMap_swap (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (x : M) (u w : TangentSpace 𝓘(ℝ, Euclidean4) x) :
    (riemannOp (LeviCivita g) x u w).toLinearMap =
      -(riemannOp (LeviCivita g) x w u).toLinearMap := by
  ext z
  rw [LinearMap.neg_apply]
  exact riemannOp_swap (LeviCivita g) x u w z

/-- On any frame, the permutation sum collapses to the three pairings. -/
theorem pontryaginFormAt_apply_frame (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (x : M) (e : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) :
    pontryaginFormAt g x e = -(1 / (4 * Real.pi ^ 2)) *
      (LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
          ((riemannOp (LeviCivita g) x (e 0) (e 1)).toLinearMap.comp
            (riemannOp (LeviCivita g) x (e 2) (e 3)).toLinearMap) -
        LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
          ((riemannOp (LeviCivita g) x (e 0) (e 2)).toLinearMap.comp
            (riemannOp (LeviCivita g) x (e 1) (e 3)).toLinearMap) +
        LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
          ((riemannOp (LeviCivita g) x (e 0) (e 3)).toLinearMap.comp
            (riemannOp (LeviCivita g) x (e 1) (e 2)).toLinearMap)) := by
  let F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun k l m n =>
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
      ((riemannOp (LeviCivita g) x (e k) (e l)).toLinearMap.comp
        (riemannOp (LeviCivita g) x (e m) (e n)).toLinearMap)
  have h1 : ∀ a b c d, F b a c d = -F a b c d := fun a b c d => by
    change LinearMap.trace ℝ _ (_ ∘ₗ _) = -LinearMap.trace ℝ _ (_ ∘ₗ _)
    rw [riemannOp_toLinearMap_swap g x (e b) (e a), LinearMap.neg_comp, map_neg]
  have h2 : ∀ a b c d, F c d a b = F a b c d := fun a b c d =>
    LinearMap.trace_comp_comm' _ _
  rw [pontryaginFormAt_apply]
  change -(1 / (8 * Real.pi ^ 2)) * (1 / 4) *
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * F (σ 0) (σ 1) (σ 2) (σ 3) =
    -(1 / (4 * Real.pi ^ 2)) * (F 0 1 2 3 - F 0 2 1 3 + F 0 3 1 2)
  rw [alt_sum_four F h1 h2]
  ring

end IndexTheory
