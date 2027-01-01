import IndexTheory.Index.RetainedHalfspaceQuotient
import IndexTheory.Index.LocalGraphExcision
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.RetainedRadiusLocalization
open Set Metric Topology
open EquivariantRadiusPhaseChart EquivariantRadialRegularity SplitSubmersionLevelSet
open scoped ContDiff

variable {A E F K : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The literal ambient realization of the SAME retained exterior. -/
def retainedSet (f : A × E → F) (P : (A × E) →L[ℝ] K) (δ r : ℝ) : Set (A × E) :=
  {x | f x=0 ∧ ¬(x ∈ ball 0 δ ∧ ‖P x‖<r)}

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] in
theorem retainedSet_eq_image_exterior (f : A × E → F) (P : (A × E) →L[ℝ] K) (δ r : ℝ) :
    retainedSet f P δ r=Subtype.val '' LocalGraphExcision.exterior f P δ r := by
  ext x
  constructor
  · rintro ⟨hx,hr⟩
    exact ⟨⟨x,hx⟩,hr,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,hx⟩

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] in
/-- Inside the SAME recovery ball, the retained exterior is exactly the signed
radius halfspace. No new excision neighborhood or radius is introduced. -/
theorem retainedSet_on_ball (f : A × E → F) (P : (A × E) →L[ℝ] K)
    (δ r : ℝ) (hr : 0≤r) {x : A × E} (hx : x ∈ ball 0 δ) :
    x ∈ retainedSet f P δ r ↔ f x=0 ∧ r^2≤radiusSq P x := by
  change (f x=0 ∧ ¬(x ∈ ball 0 δ ∧ ‖P x‖<r)) ↔ _
  simp only [hx,true_and,not_lt]
  unfold radiusSq
  constructor
  · rintro ⟨hf,hle⟩
    exact ⟨hf,by nlinarith [norm_nonneg (P x)]⟩
  · rintro ⟨hf,hle⟩
    exact ⟨hf,by nlinarith [norm_nonneg (P x)]⟩

/-- Restrict an actual triple chart to the SAME recovery ball. Its whole-function
coordinate map and inverse remain unchanged. -/
def recoveryChart {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ))) (δ : ℝ) :=
  e.restrOpen (ball 0 δ) isOpen_ball

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
@[simp] theorem recoveryChart_source {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ))) (δ : ℝ) :
    (recoveryChart e δ).source=e.source ∩ ball 0 δ := rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
@[simp] theorem recoveryChart_coe {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ))) (δ : ℝ) :
    (recoveryChart e δ : (A × E) → D.ker × ((F × ℝ) × ℝ))=e := rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
@[simp] theorem recoveryChart_symm_coe {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ))) (δ : ℝ) :
    ((recoveryChart e δ).symm : D.ker × ((F × ℝ) × ℝ) → A × E)=e.symm := rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem recoveryChart_inverse_smooth {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ))) (δ : ℝ)
    (hei : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (recoveryChart e δ).symm (recoveryChart e δ).target :=
  hei.mono (fun _ hp => hp.1)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem retainedSet_on_recoveryChart {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
    (f : A × E → F) (P : (A × E) →L[ℝ] K) (δ r : ℝ) (hr : 0≤r) :
    ∀ x ∈ (recoveryChart e δ).source,
      x ∈ retainedSet f P δ r ↔ f x=0 ∧ r^2≤radiusSq P x :=
  fun _ hx => retainedSet_on_ball f P δ r hr hx.2

omit [NormedSpace ℝ A] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedSpace ℝ F] [NormedSpace ℝ K] in
/-- The physical zero shift preserves the original maximum product norm. -/
theorem norm_shift_zero (z : Circle) (x : A × E) :
    ‖UniversalCircle4.shiftCircle (0:E) z x‖=‖x‖ := by
  simp [UniversalCircle4.shiftCircle,Prod.norm_def,norm_smul]

omit [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] in
/-- Actual equation-zero and kernel-radius invariance produce invariance of
this SAME retained exterior under the genuine physical action. -/
theorem retainedSet_invariant (f : A × E → F) (P : (A × E) →L[ℝ] K) (δ r : ℝ)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖) :
    ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ retainedSet f P δ r ↔
      x ∈ retainedSet f P δ r := by
  intro z x
  simp only [retainedSet,mem_ofPred_eq,mem_ball_zero_iff,norm_shift_zero,hf,hP]

end IndexTheory.Index.RetainedRadiusLocalization
#lint- only unusedArguments simpNF synTaut
