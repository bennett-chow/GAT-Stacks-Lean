import IndexTheory.Index.EquivariantOrthogonalRightInverse
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OriginalProductCircleAction

/-- The weight-one Circle action is a real linear isometry of the original norm. -/
def weightOne (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] : Circle →* E ≃ₗᵢ[ℝ] E where
  toFun z :=
    { toFun := fun x => (z : ℂ) • x
      invFun := fun x => ((z⁻¹ : Circle) : ℂ) • x
      left_inv := by intro x; simp [smul_smul]
      right_inv := by intro x; simp [smul_smul]
      map_add' := smul_add (z : ℂ)
      map_smul' := by intro r x; exact smul_comm (z : ℂ) r x
      norm_map' := by
        intro x
        change ‖(z : ℂ) • x‖ = ‖x‖
        rw [norm_smul,Circle.norm_coe,one_mul] }
  map_one' := by ext x; simp
  map_mul' z w := by ext x; simp [smul_smul]

@[simp] theorem weightOne_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (z : Circle) (x : E) :
    weightOne E z x = (z : ℂ) • x := rfl

/-- Product actions retain the ordinary maximum product norm. -/
def product {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Circle →* P ≃ₗᵢ[ℝ] P) (V : Circle →* E ≃ₗᵢ[ℝ] E) :
    Circle →* (P × E) ≃ₗᵢ[ℝ] (P × E) where
  toFun z :=
    { (U z).toLinearEquiv.prodCongr (V z).toLinearEquiv with
      norm_map' := by intro x; exact congrArg₂ max ((U z).norm_map x.1) ((V z).norm_map x.2) }
  map_one' := by ext x <;> simp
  map_mul' z w := by ext x <;> simp

@[simp] theorem product_apply {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Circle →* P ≃ₗᵢ[ℝ] P) (V : Circle →* E ≃ₗᵢ[ℝ] E)
    (z : Circle) (x : P × E) : product U V z x = (U z x.1,V z x.2) := rfl

/-- The original connection factor is fixed and the physical spinor has weight one. -/
def fixedFirst (P E : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] : Circle →* (P × E) ≃ₗᵢ[ℝ] (P × E) :=
  product 1 (weightOne E)

@[simp] theorem fixedFirst_apply (P E : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] (z : Circle) (x : P × E) :
    fixedFirst P E z x = (x.1,(z : ℂ) • x.2) := rfl

/-- The Dirac target has weight one and the curvature target is fixed. -/
def fixedSecond (F Z : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    Circle →* (F × Z) ≃ₗᵢ[ℝ] (F × Z) := product (weightOne F) 1

@[simp] theorem fixedSecond_apply (F Z : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (z : Circle) (x : F × Z) : fixedSecond F Z z x = ((z : ℂ) • x.1,x.2) := rfl
end IndexTheory.Index.OriginalProductCircleAction
#lint- only unusedArguments simpNF synTaut
