/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Tensor.Exterior.Defs
import DifferentialGeometry.Geometry.Connection.TensorNabla.Alternating

/-!
# Smooth insertion and its covariant derivative

Insertion of a smooth vector field in the first slot is an actual smooth form.
Its derivative obeys the covariant Leibniz rule for every connection. The proof
uses the induced connection's evaluation formula in smooth extension fields;
it does not require metric compatibility, torsion freeness, or smoothness of the
connection itself.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Insertion of a smooth vector field in the first alternating slot. -/
def insertion {k : ℕ} (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : DifferentialForm I M (k + 1)) : DifferentialForm I M k where
  toFun x := (α x).curryLeft (Y x)
  contMDiff_toFun := by
    have hα := ContinuousAlternatingMap.contMDiffOn_curryLeft (W := Set.univ)
      (form := fun x => α x) α.contMDiff_toFun.contMDiffOn
    exact (contMDiffOn_univ.mp hα).clm_bundle_apply Y.contMDiff_toFun

@[simp]
theorem insertion_apply {k : ℕ} (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : DifferentialForm I M (k + 1)) (x : M) : insertion Y α x = (α x).curryLeft (Y x) := rfl

/-- Covariant differentiation commutes with insertion by the Leibniz rule. -/
theorem alternating_insertion [FiniteDimensional ℝ E] [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I)) {k : ℕ}
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : DifferentialForm I M (k + 1)) (x : M) (X : TangentSpace I x) :
    cov.alternating k (insertion Y α) x X =
      (cov.alternating (k + 1) α x X).curryLeft (Y x) + (α x).curryLeft (cov Y x X) := by
  classical
  ext v
  choose Z hZ using fun i : Fin k => ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (v i)
  have hc := CovariantDerivative.alternating_apply_of_mdifferentiableAt cov k
    (fun i y => Z i y) (insertion Y α).mdifferentiableAt (fun i => (Z i).mdifferentiableAt) X
  have hb := CovariantDerivative.alternating_apply_of_mdifferentiableAt cov (k + 1)
    (Fin.cons (fun y => Y y) (fun i y => Z i y)) α.mdifferentiableAt
    (fun i => Fin.cases Y.mdifferentiableAt (fun j => (Z j).mdifferentiableAt) i) X
  have hcons (y : M) : (fun i => (Fin.cons (fun y => Y y) (fun i y => Z i y) :
      Fin (k + 1) → ∀ y : M, TangentSpace I y) i y) =
      Fin.cons (Y y) (fun i => Z i y) := by
    ext i
    cases i using Fin.cases <;> rfl
  simp only [hcons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.update_cons_zero, ← Fin.cons_update] at hb
  simp only [insertion_apply, ContinuousAlternatingMap.curryLeft_apply_apply] at hc
  simp only [hZ] at hc hb
  change cov.alternating k (insertion Y α) x X v =
    cov.alternating (k + 1) α x X (Fin.cons (Y x) v) + α x (Fin.cons (cov Y x X) v)
  change cov.alternating k (insertion Y α) x X v =
    mvfderiv I (fun y => α y (Fin.cons (Y y) (fun i => Z i y))) x X -
      ∑ j, α x (Fin.cons (Y x) (Function.update v j (cov (Z j) x X))) at hc
  linear_combination hc - hb

end DifferentialGeometry.DifferentialForm
