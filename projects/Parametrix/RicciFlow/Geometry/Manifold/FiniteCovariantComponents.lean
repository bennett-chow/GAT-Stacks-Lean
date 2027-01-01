/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Components
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Finite regularity of the actual covariant component recurrence

The pinned coordinate recurrence already accepts unbundled component functions.
Each covariant differentiation uses exactly one derivative of those functions.
Here its regularity is proved at finite orders, without replacing a Cm input
by a smooth input. The flat recurrence is identified with actual Frechet jets.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
namespace FiniteCovariantComponents
variable {E Idx : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype Idx]

/-- The constant coordinate frame determined by the selected model vectors. -/
def coordinateFrame (v : Idx → E) : Idx → (x : E) → TangentSpace 𝓘(ℝ, E) x :=
  fun i _ => v i

/-- The original pinned covariant component recurrence in the constant
coordinate frame; the input components need not be smooth. -/
def coordinateIterate {r : ℕ} (v : Idx → E) (Γ : E → Idx → Idx → Idx → ℝ)
    (A : E → (Fin r → Idx) → ℝ) (m : ℕ) : E → (Fin (r + m) → Idx) → ℝ :=
  iterCovComp (I := 𝓘(ℝ, E)) (coordinateFrame v) Γ A m

/-- The zeroth iterate is the original component field. -/
@[simp]
theorem coordinateIterate_zero {r : ℕ} (v : Idx → E) (Γ : E → Idx → Idx → Idx → ℝ)
    (A : E → (Fin r → Idx) → ℝ) : coordinateIterate v Γ A 0 = A := rfl

/-- The genuine coordinate recurrence uses ordinary derivatives and the
usual one Christoffel correction for each covariant slot. -/
theorem coordinateIterate_succ {r : ℕ} (v : Idx → E) (Γ : E → Idx → Idx → Idx → ℝ)
    (A : E → (Fin r → Idx) → ℝ) (m : ℕ) (x : E) (a : Fin (r + (m + 1)) → Idx) :
    coordinateIterate v Γ A (m + 1) x a =
      fderiv ℝ (fun y => coordinateIterate v Γ A m y (Fin.tail a)) x (v (a 0)) -
        ∑ j : Fin (r + m), ∑ k : Idx,
          Γ x (a 0) (Fin.tail a j) k * coordinateIterate v Γ A m x
            (Function.update (Fin.tail a) j k) := by
  classical
  simp only [coordinateIterate, iterCovComp_succ, covDerivStepComp,
    frameDirectionalDerivatives, coordinateFrame]
  simp only [mvfderiv, mfderiv_eq_fderiv]
  rfl

/-- Exactly m+n derivatives of the input components give n derivatives of
the mth covariant component recurrence. Connection coefficients of the same
finite regularity suffice. -/
theorem contDiffOn_coordinateIterate {U : Set E} (hU : IsOpen U)
    {r : ℕ} (v : Idx → E) (Γ : E → Idx → Idx → Idx → ℝ)
    (A : E → (Fin r → Idx) → ℝ) (m n : ℕ)
    (hΓ : ∀ i j k, ContDiffOn ℝ (m + n : ℕ) (fun x => Γ x i j k) U)
    (hA : ∀ a, ContDiffOn ℝ (m + n : ℕ) (fun x => A x a) U)
    (a : Fin (r + m) → Idx) :
    ContDiffOn ℝ n (fun x => coordinateIterate v Γ A m x a) U := by
  classical
  induction m generalizing n with
  | zero => simpa only [coordinateIterate_zero, Nat.zero_add] using hA a
  | succ m ih =>
    have hΓ' : ∀ i j k, ContDiffOn ℝ (m + (n + 1) : ℕ) (fun x => Γ x i j k) U := by
      simpa only [Nat.succ_add, Nat.add_succ] using hΓ
    have hA' : ∀ a, ContDiffOn ℝ (m + (n + 1) : ℕ) (fun x => A x a) U := by
      simpa only [Nat.succ_add, Nat.add_succ] using hA
    have hc := ih (n + 1) hΓ' hA'
    have hd : ContDiffOn ℝ n
        (fun x => fderiv ℝ (fun y => coordinateIterate v Γ A m y (Fin.tail a)) x
          (v (a 0))) U :=
      ((hc (Fin.tail a)).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    have hs : ContDiffOn ℝ n
        (fun x => ∑ j : Fin (r + m), ∑ k : Idx,
          Γ x (a 0) (Fin.tail a j) k * coordinateIterate v Γ A m x
            (Function.update (Fin.tail a) j k)) U := by
      apply ContDiffOn.sum
      intro j _
      apply ContDiffOn.sum
      intro k _
      exact ((hΓ (a 0) (Fin.tail a j) k).of_le (by exact_mod_cast (by omega : n ≤ m + 1 + n))).mul
        ((hc _).of_le (by simp))
    simpa only [coordinateIterate_succ] using hd.sub hs

/-- For a finite Cm scalar input, the flat recurrence through order m is
exactly its actual mth Frechet derivative evaluated on the coordinate vectors. -/
theorem coordinateIterate_flat_eq {U : Set E} (hU : IsOpen U)
    (v : Idx → E) {f : E → ℝ} {m : ℕ} (hf : ContDiffOn ℝ m f U) :
    ∀ x ∈ U, ∀ a : Fin (0 + m) → Idx,
      coordinateIterate v (fun _ _ _ _ => 0) (fun y (_ : Fin 0 → Idx) => f y) m x a =
        iteratedFDeriv ℝ (0 + m) f x (fun j => v (a j)) := by
  classical
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro x hx a
    have hfm : ContDiffOn ℝ m f U := hf.of_le (by simp)
    have he : (fun y => coordinateIterate v (fun _ _ _ _ => 0)
        (fun z (_ : Fin 0 → Idx) => f z) m y (Fin.tail a)) =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℝ (0 + m) f y (fun j => v (Fin.tail a j))) :=
      eventually_of_mem (hU.mem_nhds hx) (fun y hy => ih hfm y hy (Fin.tail a))
    rw [coordinateIterate_succ]
    simp only [zero_mul, Finset.sum_const_zero, sub_zero]
    rw [he.fderiv_eq]
    have hd := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := 0 + m) (by exact_mod_cast (show 0 + m < m + 1 by omega))
    exact (hd.iteratedFDeriv_succ_apply_left' (m := fun j => v (a j))).symm


end FiniteCovariantComponents
