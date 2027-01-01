import IndexTheory.Index.MetricComplexTwoFormCore4
import IndexTheory.Index.QuadraticPolarization4
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.MetricTwoFormRange4
open MetricComplexTwoForm4 Spin4 Spin4.QuadraticPolarization4
open scoped Matrix

/-- Complex conjugation in the actual Euclidean exterior coefficient model. -/
def conjugation : C6 →L[ℝ] C6 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun p => star (z p))
      map_add' := by intro z w; ext p; simp
      map_smul' := by intro r z; ext p; simp }

@[simp] theorem conjugation_apply (z : C6) (p : Fin 6) :
    conjugation z p = star (z p) := rfl

/-- The existing increasing-pair star, with the spin-frame orientation. -/
def starOperator : C6 →L[ℂ] C6 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 ![z 5,-z 4,z 3,z 2,-z 1,z 0]
      map_add' := by intro z w; ext p; fin_cases p <;> simp [add_comm]
      map_smul' := by intro r z; ext p; fin_cases p <;> simp }

theorem starOperator_apply (z : C6) :
    starOperator z = WithLp.toLp 2 ![z 5,-z 4,z 3,z 2,-z 1,z 0] := rfl

/-- The actual imaginary self-dual range, with inherited C6 norm. -/
def imaginarySelfDual : Submodule ℝ C6 :=
  (conjugation + ContinuousLinearMap.id ℝ C6).ker ⊓
    (starOperator.restrictScalars ℝ - ContinuousLinearMap.id ℝ C6).ker

theorem mem_imaginarySelfDual (z : C6) :
    z ∈ imaginarySelfDual ↔ (∀ p, star (z p) = -z p) ∧ starOperator z = z := by
  change (conjugation z + z = 0 ∧ starOperator z - z = 0) ↔ _
  rw [sub_eq_zero,add_eq_zero_iff_eq_neg]
  constructor
  · rintro ⟨h,hstar⟩
    exact ⟨fun p => congrArg (fun w : C6 => w p) h,hstar⟩
  · rintro ⟨h,hstar⟩
    exact ⟨by ext p; exact h p,hstar⟩

theorem isClosed_imaginarySelfDual : IsClosed (imaginarySelfDual : Set C6) :=
  (conjugation + ContinuousLinearMap.id ℝ C6).isClosed_ker.inter
    (starOperator.restrictScalars ℝ - ContinuousLinearMap.id ℝ C6).isClosed_ker

instance imaginarySelfDualComplete : CompleteSpace imaginarySelfDual :=
  isClosed_imaginarySelfDual.completeSpace_coe

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance

theorem quadratic_mem (ψ : positiveSpinors) :
    WithLp.toLp 2 (swQuadratic ψ) ∈ imaginarySelfDual := by
  rw [mem_imaginarySelfDual]
  refine ⟨swQuadratic_imaginary ψ,?_⟩
  ext p
  fin_cases p <;> simp [starOperator_apply,swQuadratic,swQuadraticReal]

/-- Every polarized pair, not only its diagonal, lands in the actual range. -/
theorem polarization_mem (ψ φ : positiveSpinors) :
    polarization ψ φ ∈ imaginarySelfDual := by
  have hd (u : positiveSpinors) : polarization u u = WithLp.toLp 2 (swQuadratic u) := by
    ext p
    exact polarization_diagonal u p
  have hcross : (2 : ℝ) • polarization ψ φ =
      WithLp.toLp 2 (swQuadratic (ψ+φ)) - WithLp.toLp 2 (swQuadratic ψ) -
        WithLp.toLp 2 (swQuadratic φ) := by
    rw [← hd,← hd,← hd]
    simp only [map_add,add_apply]
    rw [polarization_symmetric φ ψ,two_smul]
    abel
  have hmem := imaginarySelfDual.sub_mem
    (imaginarySelfDual.sub_mem (quadratic_mem (ψ+φ)) (quadratic_mem ψ)) (quadratic_mem φ)
  rw [← hcross] at hmem
  have h := imaginarySelfDual.smul_mem (1/2 : ℝ) hmem
  simpa only [smul_smul,one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),one_smul] using h

/-- This is precisely the pre-existing real star matrix, complexified. -/
theorem starOperator_matrix (z : C6) :
    (starOperator z).ofLp =
      (TwoFormRepresentation4.star.map Complex.ofRealHom).mulVec z.ofLp := by
  funext p
  fin_cases p <;> simp [starOperator_apply,TwoFormRepresentation4.star,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.map]

private theorem tangent_orthogonal (g : CliffordSpinC4) :
    (realEndMatrix (spinCTangentCLM g))ᵀ * realEndMatrix (spinCTangentCLM g) = 1 := by
  rw [← IntrinsicCurvatureAction4.tangentMatrix_inverse,← realEndMatrix_comp]
  have he : (spinCTangentCLM g⁻¹).comp (spinCTangentCLM g) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
    apply ContinuousLinearMap.ext
    intro v
    change spinCTangentIsometry g⁻¹ (spinCTangentIsometry g v) = v
    rw [map_inv]
    exact (spinCTangentIsometry g).symm_apply_apply v
  rw [he]
  ext i j
  simp [realEndMatrix,Matrix.one_apply]

/-- The actual spin-c transitions preserve the chosen star. -/
theorem starOperator_action (g : CliffordSpinC4) (z : C6) :
    starOperator (MetricComplexTwoForm4.action g z) =
      MetricComplexTwoForm4.action g (starOperator z) := by
  have h := TwoFormRepresentation4.exteriorSquare_commutes_star
    (realEndMatrix (spinCTangentCLM g)) (tangent_orthogonal g) (spinCTangentIsometry_det g)
  have hc := congrArg (fun A : Matrix (Fin 6) (Fin 6) ℝ => A.map Complex.ofRealHom) h
  simp only [Matrix.map_mul] at hc
  apply PiLp.ext
  intro p
  have hh := congrArg (fun A : Matrix (Fin 6) (Fin 6) ℂ => A.mulVec z.ofLp) hc
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at hh
  simpa only [starOperator_matrix,MetricComplexTwoForm4.action_apply,
    WithLp.ofLp_toLp,spinCTwoFormAction] using congrFun hh.symm p

/-- Real exterior-square transitions preserve imaginary coefficients. -/
theorem conjugation_action (g : CliffordSpinC4) (z : C6) :
    conjugation (MetricComplexTwoForm4.action g z) =
      MetricComplexTwoForm4.action g (conjugation z) := by
  ext p
  simp [conjugation_apply,MetricComplexTwoForm4.action_apply,
    spinCTwoFormAction,Matrix.mulVec,dotProduct,star_mul,mul_comm]

/-- Range invariance uses genuine spin transitions and their positive orientation. -/
theorem action_mem (g : CliffordSpinC4) {z : C6} (hz : z ∈ imaginarySelfDual) :
    MetricComplexTwoForm4.action g z ∈ imaginarySelfDual := by
  obtain ⟨him,hs⟩ := (mem_imaginarySelfDual z).mp hz
  have hc : conjugation z = -z := by ext p; exact him p
  apply (mem_imaginarySelfDual _).mpr
  refine ⟨?_,?_⟩
  · have h := conjugation_action g z
    rw [hc,map_neg] at h
    exact fun p => congrArg (fun w : C6 => w p) h
  · rw [starOperator_action,hs]

end IndexTheory.Index.MetricTwoFormRange4
