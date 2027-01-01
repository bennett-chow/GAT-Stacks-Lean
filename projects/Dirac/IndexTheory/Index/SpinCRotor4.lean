import IndexTheory.Index.SpinCKernel4
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Constructive local spin rotors

A nonzero bisector gives an actual unit-Clifford spin element. Its canonical
matrix is smooth away from the antipodal locus, so this supplies a local-lift
building block without assuming a smooth structure on the abstract spin group.
-/

namespace IndexTheory.Index.Spin4
noncomputable section
open scoped Matrix ComplexConjugate
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Normalization does not change the hyperplane reflection of a nonzero vector. -/
theorem reflection_normalize (v : EuclideanSpace ℝ (Fin 4)) (hv : v ≠ 0) :
    Submodule.reflection (ℝ ∙ NormedSpace.normalize v)ᗮ =
      Submodule.reflection (ℝ ∙ v)ᗮ := by
  congr 2
  exact Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))) v

/-- The actual Clifford rotor built from a nonzero bisector and a unit vector.
The scalar minus sign makes the rotor equal to one when the target equals the source. -/
def spinRotor (u v : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1) (h : u + v ≠ 0) :
    CliffordSpin4 :=
  spinNegOne * spinReflectionPair (NormedSpace.normalize (u + v)) u
    (NormedSpace.norm_normalize h) hu

/-- Canonical tangent action of the actual rotor. -/
theorem spinRotor_tangent (u v : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1)
    (h : u + v ≠ 0) :
    spinTangentIsometry (spinRotor u v hu h) =
      Submodule.reflection (ℝ ∙ (u + v))ᗮ * Submodule.reflection (ℝ ∙ u)ᗮ := by
  rw [spinRotor, map_mul, spinTangentIsometry_negOne, one_mul,
    spinReflectionPair_tangent, reflection_normalize (u + v) h]

/-- The bisector rotor sends its unit source to its unit target. -/
theorem spinRotor_maps_unit (u v : EuclideanSpace ℝ (Fin 4))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : u + v ≠ 0) :
    spinTangentIsometry (spinRotor u v hu h) u = v := by
  rw [spinRotor_tangent]
  change (Submodule.reflection (ℝ ∙ (u + v))ᗮ)
    ((Submodule.reflection (ℝ ∙ u)ᗮ) u) = v
  rw [Submodule.reflection_orthogonalComplement_singleton_eq_neg, map_neg]
  have hs := Submodule.reflection_sub (v := u) (w := -v) (by simp [hu, hv])
  simp only [sub_neg_eq_add] at hs
  rw [hs, neg_neg]

/-- The rotor fixes the common orthogonal complement of source and target. -/
theorem spinRotor_fixes_orthogonal (u v x : EuclideanSpace ℝ (Fin 4))
    (hu : ‖u‖ = 1) (h : u + v ≠ 0)
    (hux : inner ℝ u x = 0) (hvx : inner ℝ v x = 0) :
    spinTangentIsometry (spinRotor u v hu h) x = x := by
  rw [spinRotor_tangent]
  change (Submodule.reflection (ℝ ∙ (u + v))ᗮ)
    ((Submodule.reflection (ℝ ∙ u)ᗮ) x) = x
  rw [Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hux)]
  exact Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by simp [inner_add_left, hux, hvx]))

/-- Explicit canonical matrix of a genuine rotor. -/
theorem spinRotor_matrix (u v : EuclideanSpace ℝ (Fin 4))
    (hu : ‖u‖ = 1) (h : u + v ≠ 0) :
    (spinMatrixRepresentation (spinRotor u v hu h) : SpinMatrix) =
      -(symbol (NormedSpace.normalize (u + v)) * symbol u) := by
  change representation ((spinRotor u v hu h : CliffordSpin4) : RealClifford4) = _
  change representation ((-1 : RealClifford4) *
    (cliffordSymbol (NormedSpace.normalize (u + v)) * cliffordSymbol u)) = _
  simp only [map_mul, map_neg, representation_symbol, neg_one_mul]

/-- Total rotor choice: the antipodal locus is assigned the identity. The local
smooth-lift theorems only use the open non-antipodal region. -/
def spinRotorOrOne (u v : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1) : CliffordSpin4 :=
  if h : u + v ≠ 0 then spinRotor u v hu h else 1

@[simp] theorem spinRotorOrOne_eq (u v : EuclideanSpace ℝ (Fin 4))
    (hu : ‖u‖ = 1) (h : u + v ≠ 0) :
    spinRotorOrOne u v hu = spinRotor u v hu h := dite_eq_left h

/-- The canonical rotor matrix, written as a smooth expression away from a zero bisector. -/
def spinRotorMatrix (u v : EuclideanSpace ℝ (Fin 4)) : SpinMatrix :=
  -(symbol (NormedSpace.normalize (u + v)) * symbol u)

theorem spinRotorOrOne_matrix (u v : EuclideanSpace ℝ (Fin 4))
    (hu : ‖u‖ = 1) (h : u + v ≠ 0) :
    (spinMatrixRepresentation (spinRotorOrOne u v hu) : SpinMatrix) = spinRotorMatrix u v := by
  rw [spinRotorOrOne_eq u v hu h, spinRotor_matrix]
  rfl

/-- The chosen rotor is the identity on the diagonal, not the other scalar lift. -/
@[simp] theorem spinRotorOrOne_self (u : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1) :
    spinRotorOrOne u u hu = 1 := by
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  have hp : u + u ≠ 0 := by
    rw [← two_smul ℝ u]
    exact smul_ne_zero (by norm_num) hn
  have hnorm : NormedSpace.normalize (u + u) = u := by
    rw [← two_smul ℝ u, NormedSpace.normalize_smul_of_pos (by norm_num : (0 : ℝ) < 2),
      NormedSpace.normalize_eq_self_of_norm_eq_one hu]
  rw [spinRotorOrOne_eq u u hu hp]
  apply Subtype.ext
  change (-1 : RealClifford4) * (cliffordSymbol (NormedSpace.normalize (u + u)) *
    cliffordSymbol u) = 1
  rw [hnorm, cliffordSymbol_sq]
  simp [hu]

/-- A continuous real linear left inverse to the actual Clifford symbol. -/
def spinSymbolLeftInverse : SpinMatrix →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  symbol.leftInverse.toContinuousLinearMap

@[simp] theorem spinSymbolLeftInverse_symbol (v : EuclideanSpace ℝ (Fin 4)) :
    spinSymbolLeftInverse (symbol v) = v :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr symbol_injective) v

/-- Hermitian adjoint as a continuous real-linear matrix map. -/
def spinAdjointCLM : SpinMatrix →L[ℝ] SpinMatrix :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A => by simp }

/-- Polynomial reconstruction of the canonical tangent representation from its
actual spinor matrices. -/
theorem spinCTangentCLM_from_matrix (g : CliffordSpinC4) (v : EuclideanSpace ℝ (Fin 4)) :
    spinCTangentCLM g v =
      spinSymbolLeftInverse ((spinCMatrixRepresentation g : SpinMatrix) * symbol v *
        (spinCMatrixRepresentation g : SpinMatrix)ᴴ) := by
  have hu : (spinCMatrixRepresentation g : SpinMatrix) *
      (spinCMatrixRepresentation g : SpinMatrix)ᴴ = 1 :=
    (spinCMatrixRepresentation g).property.2
  have h := congrArg (fun A : SpinMatrix => A * (spinCMatrixRepresentation g : SpinMatrix)ᴴ)
    (spinCMatrixRepresentation_covariance g v)
  rw [mul_assoc (symbol (spinCTangentIsometry g v)), hu, mul_one] at h
  rw [h, spinSymbolLeftInverse_symbol]
  rfl

/-- The canonical spin tangent map as a continuous real-linear map. -/
def spinTangentCLM (s : CliffordSpin4) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (spinTangentIsometry s).toContinuousLinearEquiv.toContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The canonical rotor matrix is smooth along any smooth vector field with a
nonzero bisector. -/
theorem contDiffAt_spinRotorMatrix {n : WithTop ℕ∞} (u : EuclideanSpace ℝ (Fin 4))
    {v : V → EuclideanSpace ℝ (Fin 4)} {x : V}
    (hv : ContDiffAt ℝ n v x) (h : u + v x ≠ 0) :
    ContDiffAt ℝ n (fun y => spinRotorMatrix u (v y)) x := by
  have hb : ContDiffAt ℝ n (fun y => u + v y) x := contDiffAt_const.add hv
  have hn : ContDiffAt ℝ n (fun y => NormedSpace.normalize (u + v y)) x :=
    ((hb.norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul hb
  have hs : ContDiffAt ℝ n (fun y => symbol (NormedSpace.normalize (u + v y))) x :=
    symbol.toContinuousLinearMap.contDiff.comp_contDiffAt x hn
  exact (((complexMatrixMulCLM 4).contDiff.comp_contDiffAt x hs).clm_apply contDiffAt_const).neg

/-- Smoothness of the canonical matrix of the actual total rotor on its open
non-antipodal region. -/
theorem contDiffAt_spinRotorOrOne_matrix {n : WithTop ℕ∞}
    (u : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1)
    {v : V → EuclideanSpace ℝ (Fin 4)} {x : V}
    (hv : ContDiffAt ℝ n v x) (h : u + v x ≠ 0) :
    ContDiffAt ℝ n (fun y => (spinMatrixRepresentation (spinRotorOrOne u (v y) hu) : SpinMatrix)) x := by
  have hn : ∀ᶠ y in nhds x, u + v y ≠ 0 :=
    (contDiffAt_const.add hv).continuousAt.eventually_ne h
  apply (contDiffAt_spinRotorMatrix u hv h).congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  exact spinRotorOrOne_matrix u (v y) hu hy

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness of genuine spin-c matrices implies smoothness of their canonical
tangent maps, by finite-dimensional polynomial reconstruction. -/
theorem contDiffAt_spinCTangentCLM_of_matrix {n : WithTop ℕ∞}
    {g : V → CliffordSpinC4} {x : V}
    (hU : ContDiffAt ℝ n (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x) :
    ContDiffAt ℝ n (fun y => spinCTangentCLM (g y)) x := by
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro v
  apply ContDiffAt.contDiffWithinAt
  have ha : ContDiffAt ℝ n
      (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)ᴴ) x :=
    spinAdjointCLM.contDiff.comp_contDiffAt x hU
  have hl : ContDiffAt ℝ n (fun y =>
      (spinCMatrixRepresentation (g y) : SpinMatrix) * symbol v) x := by
    exact ((complexMatrixMulCLM 4).contDiff.comp_contDiffAt x hU).clm_apply
      (show ContDiffAt ℝ n (fun _ : V => symbol v) x from contDiffAt_const)
  have hm : ContDiffAt ℝ n (fun y =>
      (spinCMatrixRepresentation (g y) : SpinMatrix) * symbol v *
        (spinCMatrixRepresentation (g y) : SpinMatrix)ᴴ) x := by
    exact ((complexMatrixMulCLM 4).contDiff.comp_contDiffAt x hl).clm_apply ha
  have hf := spinSymbolLeftInverse.contDiff.comp_contDiffAt x hm
  simpa only [Function.comp_def, spinCTangentCLM_from_matrix] using hf

/-- Smoothness of genuine spin matrices also supplies the canonical tangent-map regularity. -/
theorem contDiffAt_spinTangentCLM_of_matrix {n : WithTop ℕ∞}
    {s : V → CliffordSpin4} {x : V}
    (hU : ContDiffAt ℝ n (fun y => (spinMatrixRepresentation (s y) : SpinMatrix)) x) :
    ContDiffAt ℝ n (fun y => spinTangentCLM (s y)) x := by
  have hU' : ContDiffAt ℝ n (fun y =>
      (spinCMatrixRepresentation (QuotientGroup.mk (s y, (1 : Circle))) : SpinMatrix)) x := by
    simpa only [spinCMatrixRepresentation_mk, Circle.coe_one, one_smul] using hU
  exact contDiffAt_spinCTangentCLM_of_matrix hU'

end
end IndexTheory.Index.Spin4
