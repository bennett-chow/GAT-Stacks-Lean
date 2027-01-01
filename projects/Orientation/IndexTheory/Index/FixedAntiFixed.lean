import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Tactic.Linter

/-! Multiplication by i identifies the actual fixed and anti-fixed real subspaces.
All norms and topologies are inherited from the supplied complex normed space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace IndexTheory.Index.FixedAntiFixed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The actual fixed real submodule, with its inherited norm. -/
def fixedSubspace (J : X →ₗᵢ[ℝ] X) : Submodule ℝ X :=
  LinearMap.ker (J.toLinearMap - LinearMap.id)

/-- The actual anti-fixed real submodule, with its inherited norm. -/
def antiFixedSubspace (J : X →ₗᵢ[ℝ] X) : Submodule ℝ X :=
  LinearMap.ker (J.toLinearMap + LinearMap.id)

theorem mem_fixedSubspace (J : X →ₗᵢ[ℝ] X) (x : X) :
    x ∈ fixedSubspace J ↔ J x = x := by
  change J x - x = 0 ↔ _
  exact sub_eq_zero

theorem mem_antiFixedSubspace (J : X →ₗᵢ[ℝ] X) (x : X) :
    x ∈ antiFixedSubspace J ↔ J x = -x := by
  change J x + x = 0 ↔ _
  exact add_eq_zero_iff_eq_neg

theorem isClosed_fixedSubspace (J : X →ₗᵢ[ℝ] X) :
    IsClosed (fixedSubspace J : Set X) := by
  have h : (fixedSubspace J : Set X) = {x | J x = x} :=
    Set.ext (mem_fixedSubspace J)
  exact (congrArg IsClosed h).mpr (isClosed_eq J.continuous continuous_id)

theorem isClosed_antiFixedSubspace (J : X →ₗᵢ[ℝ] X) :
    IsClosed (antiFixedSubspace J : Set X) := by
  have h : (antiFixedSubspace J : Set X) = {x | J x = -x} :=
    Set.ext (mem_antiFixedSubspace J)
  exact (congrArg IsClosed h).mpr (isClosed_eq J.continuous continuous_neg)

instance fixedSubspace_complete (J : X →ₗᵢ[ℝ] X) [CompleteSpace X] :
    CompleteSpace (fixedSubspace J) :=
  (isClosed_fixedSubspace J).completeSpace_coe

instance antiFixedSubspace_complete (J : X →ₗᵢ[ℝ] X) [CompleteSpace X] :
    CompleteSpace (antiFixedSubspace J) :=
  (isClosed_antiFixedSubspace J).completeSpace_coe

variable [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X]

/-- Multiplication by i is a real isometric equivalence, with inverse multiplication by -i.
Only the explicit anticommutation law is needed; involutivity need not be assumed. -/
def mulIEquiv (J : X →ₗᵢ[ℝ] X)
    (hJ : ∀ x, J (Complex.I • x) = (-Complex.I) • J x) :
    fixedSubspace J ≃ₗᵢ[ℝ] antiFixedSubspace J where
  toLinearEquiv := {
    toFun := fun u => ⟨Complex.I • (u : X), (mem_antiFixedSubspace J _).mpr (by
      rw [hJ, (mem_fixedSubspace J u).mp u.property]
      exact neg_smul Complex.I (u : X))⟩
    invFun := fun v => ⟨(-Complex.I) • (v : X), (mem_fixedSubspace J _).mpr (by
      have hv : J (v : X) = -(v : X) := (mem_antiFixedSubspace J v).mp v.property
      calc
        J ((-Complex.I) • (v : X)) = -J (Complex.I • (v : X)) := by rw [neg_smul, map_neg]
        _ = -((-Complex.I) • J (v : X)) := congrArg Neg.neg (hJ v)
        _ = (-Complex.I) • (v : X) := by rw [hv, smul_neg, neg_neg])⟩
    left_inv := fun u => Subtype.ext (by
      simp only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul])
    right_inv := fun v => Subtype.ext (by
      simp only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul])
    map_add' := fun u v => Subtype.ext (smul_add Complex.I (u : X) (v : X))
    map_smul' := fun c u => Subtype.ext (smul_comm Complex.I c (u : X)) }
  norm_map' u := by
    change ‖Complex.I • (u : X)‖ = ‖(u : X)‖
    rw [norm_smul, Complex.norm_I, one_mul]

theorem mulIEquiv_apply_coe (J : X →ₗᵢ[ℝ] X)
    (hJ : ∀ x, J (Complex.I • x) = (-Complex.I) • J x) (u : fixedSubspace J) :
    (mulIEquiv J hJ u : X) = Complex.I • (u : X) := rfl

theorem mulIEquiv_symm_apply_coe (J : X →ₗᵢ[ℝ] X)
    (hJ : ∀ x, J (Complex.I • x) = (-Complex.I) • J x) (v : antiFixedSubspace J) :
    ((mulIEquiv J hJ).symm v : X) = (-Complex.I) • (v : X) := rfl

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]

/-- Restriction of an actual complex lower map to fixed real subspaces. -/
def mapFixed (J : X →ₗᵢ[ℝ] X) (K : Y →ₗᵢ[ℝ] Y) (T : X →L[ℂ] Y)
    (hcomm : ∀ x, K (T x) = T (J x)) : fixedSubspace J →L[ℝ] fixedSubspace K :=
  ((T.restrictScalars ℝ).comp (fixedSubspace J).subtypeL).codRestrict (fixedSubspace K) (by
    intro u
    apply (mem_fixedSubspace K _).mpr
    exact (hcomm u).trans (congrArg T ((mem_fixedSubspace J u).mp u.property)))

/-- Restriction of the same actual lower map to anti-fixed real subspaces. -/
def mapAntiFixed (J : X →ₗᵢ[ℝ] X) (K : Y →ₗᵢ[ℝ] Y) (T : X →L[ℂ] Y)
    (hcomm : ∀ x, K (T x) = T (J x)) : antiFixedSubspace J →L[ℝ] antiFixedSubspace K :=
  ((T.restrictScalars ℝ).comp (antiFixedSubspace J).subtypeL).codRestrict (antiFixedSubspace K) (by
    intro u
    apply (mem_antiFixedSubspace K _).mpr
    exact (hcomm u).trans ((congrArg T ((mem_antiFixedSubspace J u).mp u.property)).trans
      (T.map_neg (u : X))))

theorem mapFixed_apply_coe (J : X →ₗᵢ[ℝ] X) (K : Y →ₗᵢ[ℝ] Y) (T : X →L[ℂ] Y)
    (hcomm : ∀ x, K (T x) = T (J x)) (u : fixedSubspace J) :
    (mapFixed J K T hcomm u : Y) = T (u : X) := rfl

theorem mapAntiFixed_apply_coe (J : X →ₗᵢ[ℝ] X) (K : Y →ₗᵢ[ℝ] Y) (T : X →L[ℂ] Y)
    (hcomm : ∀ x, K (T x) = T (J x)) (u : antiFixedSubspace J) :
    (mapAntiFixed J K T hcomm u : Y) = T (u : X) := rfl

/-- Multiplication by i commutes with every supplied complex lower map intertwining J and K. -/
theorem map_mulIEquiv (J : X →ₗᵢ[ℝ] X) (K : Y →ₗᵢ[ℝ] Y) (T : X →L[ℂ] Y)
    (hJ : ∀ x, J (Complex.I • x) = (-Complex.I) • J x)
    (hK : ∀ y, K (Complex.I • y) = (-Complex.I) • K y)
    (hcomm : ∀ x, K (T x) = T (J x)) (u : fixedSubspace J) :
    mapAntiFixed J K T hcomm (mulIEquiv J hJ u) =
      mulIEquiv K hK (mapFixed J K T hcomm u) := by
  apply Subtype.ext
  exact T.map_smul Complex.I (u : X)

end IndexTheory.Index.FixedAntiFixed
#lint- only unusedArguments simpNF synTaut
