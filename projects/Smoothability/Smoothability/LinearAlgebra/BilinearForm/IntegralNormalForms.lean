/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.IntegralSplitting
public import Smoothability.LinearAlgebra.BilinearForm.HyperbolicUnit

/-! # Integral diagonal and hyperbolic normal-form predicates -/

public section

namespace LinearMap.BilinForm

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- An actual integral isometry to a diagonal whose entries are all units of `ℤ`. -/
@[expose] def HasUnitDiagonalization (B : LinearMap.BilinForm ℤ M) : Prop :=
  ∃ (n : ℕ) (d : Fin n → ℤ), (∀ i, IsUnit (d i)) ∧
    Nonempty ((integralDiagonal d).IsometryEquiv B)

/-- An actual integral isometry to a finite orthogonal sum of hyperbolic planes. -/
@[expose] def IsIntegrallyHyperbolic (B : LinearMap.BilinForm ℤ M) : Prop :=
  ∃ n : ℕ, Nonempty ((integralHyperbolic n).IsometryEquiv B)

/-- Diagonalization transports through an integral form isometry. -/
theorem HasUnitDiagonalization.of_isometry {B : LinearMap.BilinForm ℤ M}
    {C : LinearMap.BilinForm ℤ N} (hB : B.HasUnitDiagonalization) (e : B.IsometryEquiv C) :
    C.HasUnitDiagonalization := by
  obtain ⟨n, d, hd, ⟨f⟩⟩ := hB
  exact ⟨n, d, hd, ⟨f.trans e⟩⟩

/-- Hyperbolicity transports through an integral form isometry. -/
theorem IsIntegrallyHyperbolic.of_isometry {B : LinearMap.BilinForm ℤ M}
    {C : LinearMap.BilinForm ℤ N} (hB : B.IsIntegrallyHyperbolic) (e : B.IsometryEquiv C) :
    C.IsIntegrallyHyperbolic := by
  obtain ⟨n, ⟨f⟩⟩ := hB
  exact ⟨n, ⟨f.trans e⟩⟩

/-- A standard hyperbolic sum, and hence every integrally hyperbolic form, is even. -/
theorem IsIntegrallyHyperbolic.even {B : LinearMap.BilinForm ℤ M}
    (hB : B.IsIntegrallyHyperbolic) (x : M) : Even (B x x) := by
  obtain ⟨n, ⟨e⟩⟩ := hB
  obtain ⟨y, hy⟩ := e.toLinearEquiv.surjective x
  have hy' : e y = x := by simpa only [IsometryEquiv.coe_toLinearEquiv] using hy
  rw [← hy', e.map_app]
  exact integralHyperbolic_even n y

/-- A unit line can be prepended to any unit diagonalization. -/
theorem HasUnitDiagonalization.line_prod {B : LinearMap.BilinForm ℤ M}
    (hB : B.HasUnitDiagonalization) (a : ℤ) (ha : IsUnit a) :
    ((integralLine a).prod B).HasUnitDiagonalization := by
  obtain ⟨n, d, hd, ⟨f⟩⟩ := hB
  refine ⟨n + 1, Fin.cons a d, ?_,
    ⟨(integralDiagonalConsIsometry a d).symm.trans ((IsometryEquiv.refl _).prodCongr f)⟩⟩
  intro i
  exact Fin.cases ha hd i

/-- A hyperbolic plane can be prepended to any hyperbolic sum. -/
theorem IsIntegrallyHyperbolic.plane_prod {B : LinearMap.BilinForm ℤ M}
    (hB : B.IsIntegrallyHyperbolic) :
    (Smoothability.EvenCore.hyperbolicPlane.prod B).IsIntegrallyHyperbolic := by
  obtain ⟨n, ⟨f⟩⟩ := hB
  unfold integralHyperbolic at f
  refine ⟨n + 1, ?_⟩
  unfold integralHyperbolic
  exact ⟨(piConsIsometry Smoothability.EvenCore.hyperbolicPlane n).symm.trans
    ((IsometryEquiv.refl _).prodCongr f)⟩

/-- The diagonal normal form and the matrix-diagonal normal form agree. -/
def integralDiagonalMatrixIsometry {n : ℕ} (d : Fin n → ℤ) :
    (integralDiagonal d).IsometryEquiv (Matrix.toBilin' (Matrix.diagonal d)) where
  toLinearEquiv := LinearEquiv.refl ℤ _
  map_app' x y := by
    change (Matrix.diagonal d).toBilin' x y = integralDiagonal d x y
    simp only [Matrix.toBilin'_apply', Matrix.mulVec_diagonal,
      integralDiagonal_apply, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Three matrix coordinates separate into the unit line and the hyperbolic plane. -/
def integralUnitHyperbolicCoordinates (a : ℤ) :
    (Matrix.toBilin' !![a, 0, 0; 0, 0, 1; 0, 1, 0]).IsometryEquiv
      ((integralLine a).prod Smoothability.EvenCore.hyperbolicPlane) where
  toLinearEquiv := (Fin.consLinearEquiv ℤ (fun _ : Fin 3 => ℤ)).symm.trans
    ((LinearEquiv.refl ℤ ℤ).prodCongr (LinearEquiv.piFinTwo ℤ (fun _ => ℤ)))
  map_app' x y := by
    simp [Matrix.toBilin'_apply, Fin.sum_univ_succ, prod_apply, integralLine_apply,
      Smoothability.EvenCore.hyperbolicPlane_apply, Fin.consLinearEquiv, LinearEquiv.piFinTwo,
      Fin.tail]
    ring

/-- A unit line plus one hyperbolic plane has an integral unit diagonalization. -/
theorem hasUnitDiagonalization_line_hyperbolic (a : ℤ) (ha : IsUnit a) :
    ((integralLine a).prod Smoothability.EvenCore.hyperbolicPlane).HasUnitDiagonalization := by
  have haa : a * a = 1 := by
    rcases Int.isUnit_iff.mp ha with h | h <;> simp [h]
  let d : Fin 3 → ℤ := ![a, a, -a]
  have hm : Matrix.diagonal d = !![a, 0, 0; 0, a, 0; 0, 0, -a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have f : (integralDiagonal d).IsometryEquiv
      (Matrix.toBilin' !![a, 0, 0; 0, a, 0; 0, 0, -a]) := by
    rw [← hm]
    exact integralDiagonalMatrixIsometry d
  refine ⟨3, d, ?_, ⟨(f.trans (hyperbolicUnitDiagonalization a haa)).trans
    (integralUnitHyperbolicCoordinates a)⟩⟩
  intro i
  fin_cases i
  · exact ha
  · exact ha
  · exact ha.neg

/-- The zero-dimensional integral form is unit-diagonal, with an empty basis. -/
theorem hasUnitDiagonalization_of_subsingleton [Subsingleton M]
    (B : LinearMap.BilinForm ℤ M) : B.HasUnitDiagonalization := by
  refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ⟨?_⟩⟩
  refine { toLinearEquiv := LinearEquiv.ofSubsingleton (Fin 0 → ℤ) M, map_app' := ?_ }
  intro x y
  rw [show x = 0 from Subsingleton.elim _ _]
  simp

/-- The zero-dimensional integral form is the empty hyperbolic sum. -/
theorem isIntegrallyHyperbolic_of_subsingleton [Subsingleton M]
    (B : LinearMap.BilinForm ℤ M) : B.IsIntegrallyHyperbolic := by
  refine ⟨0, ⟨?_⟩⟩
  refine { toLinearEquiv := LinearEquiv.ofSubsingleton (Fin 0 → ℤ × ℤ) M, map_app' := ?_ }
  intro x y
  rw [show x = 0 from Subsingleton.elim _ _]
  simp

/-- One hyperbolic block is the original integral hyperbolic plane. -/
def integralHyperbolicOneIsometry :
    (integralHyperbolic 1).IsometryEquiv Smoothability.EvenCore.hyperbolicPlane where
  toLinearEquiv := LinearEquiv.funUnique (Fin 1) ℤ (ℤ × ℤ)
  map_app' x y := by
    simp [integralHyperbolic_apply, LinearEquiv.funUnique_apply,
      Smoothability.EvenCore.hyperbolicPlane_apply]

/-- In rank at most three a hyperbolic form, with one unit line adjoined, diagonalizes. -/
theorem IsIntegrallyHyperbolic.line_prod_of_rank_le_three
    [Module.Free ℤ M] [Module.Finite ℤ M] {B : LinearMap.BilinForm ℤ M}
    (hB : B.IsIntegrallyHyperbolic) (hr : Module.finrank ℤ M ≤ 3)
    (a : ℤ) (ha : IsUnit a) : ((integralLine a).prod B).HasUnitDiagonalization := by
  obtain ⟨n, ⟨e⟩⟩ := hB
  have hn : 2 * n = Module.finrank ℤ M := by
    simpa only [finrank_integralHyperbolic] using e.toLinearEquiv.finrank_eq
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · let : Subsingleton M := (Module.finrank_zero_iff (R := ℤ)).mp (by omega)
    exact (hasUnitDiagonalization_of_subsingleton B).line_prod a ha
  · exact (hasUnitDiagonalization_line_hyperbolic a ha).of_isometry
      ((IsometryEquiv.refl _).prodCongr (integralHyperbolicOneIsometry.symm.trans e))

end LinearMap.BilinForm
