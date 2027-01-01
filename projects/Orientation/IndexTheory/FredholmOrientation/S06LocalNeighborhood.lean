import IndexTheory.FredholmOrientation.LocalRegularNeighborhoodField
import IndexTheory.FredholmOrientation.DiracSliceSplit
import IndexTheory.FredholmOrientation.CurvatureIndexFromDirac
import IndexTheory.FredholmOrientation.PhysicalSplitLocus
import IndexTheory.FredholmOrientation.AmbientNeighborhood
import IndexTheory.FredholmOrientation.CoulombInverseCompleteness
import Mathlib.Tactic.Linter

/-! Generic upstairs S06 handoff with NO global dG splitting premise.
Regularity is required only on K. Its genuine Fredholm Dirac slice supplies
bounded right inverses there, and every later splitting is local to B.
The result is an ambient open O and the owner's actual continuous orientation
field on O intersected with the original equation fiber. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace IndexTheory.FredholmOrientation.S06LocalNeighborhood

open Set Topology IndexTheory.Index
open scoped ContDiff
open LevelSetFredholmCriticalValues S06FieldInterface

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The original smooth Dirac slice and compact curvature correction suffice.
There is no dG surjectivity or splitting premise. The conclusion's regularity is local
to K; there is no globally regular-value hypothesis. The input includes no
stabilizer, bundle, orientation, or orientation equivariance. -/
theorem kernelOrientationNear
    (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (f₁ f₂ : P × E → Z) (L : P →L[ℝ] Z)
    (hG : ContDiff ℝ ∞ G)
    (hslice : ∀ x, (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) =
      (D x).restrictScalars ℝ)
    (hD : ∀ x, (D x).IsFredholm)
    (hsecond : ∀ x, HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (k : ℤ) (hindex : ∀ x, (D x).toLinearMap.index = k)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P)
    (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    (hcompact : ∀ x, IsCompactOperator (fderiv ℝ f₁ x - fderiv ℝ f₂ x))
    (hGcircle : ∀ (z : Circle) x, G (UniversalCircle4.shiftCircle u z x) = (z : ℂ) • G x)
    (hfcircle : ∀ (z : Circle) x, f₁ (UniversalCircle4.shiftCircle u z x) = f₁ x)
    (η : Z) : KernelOrientationNear G f₁ u η := by
  let : CompleteSpace Z := CoulombInverseCompleteness.complete_target L T3 hr hl
  intro K hK hKfiber hKnonzero hKinv hKonto
  let U := PhysicalSplitLocus.openSet G f₁ u
  let S := equationFiber G f₁ η
  let B : Set (P × E) := U ∩ S
  have hU : IsOpen U := PhysicalSplitLocus.isOpen G f₁ u hG h₁
  have hBinv (z : Circle) (x : P × E) :
      UniversalCircle4.shiftCircle u z x ∈ B ↔ x ∈ B := by
    have hUi := PhysicalSplitLocus.invariant G f₁ u
      (hG.differentiable (by simp)) (h₁.differentiable (by simp)) hGcircle hfcircle z x
    change (_ ∈ U ∧ G (UniversalCircle4.shiftCircle u z x) = 0 ∧
      f₁ (UniversalCircle4.shiftCircle u z x) = η) ↔ _
    rw [hUi, hGcircle, hfcircle]
    simp only [smul_eq_zero, Circle.coe_ne_zero, false_or]
    rfl
  let act : MulAction Circle B := {
    smul := fun z x => ⟨UniversalCircle4.shiftCircle u z x.val, (hBinv z x.val).mpr x.property⟩
    one_smul := fun x => Subtype.ext (PhysicalSplitLocus.shift_one u x.val)
    mul_smul := fun z t x => Subtype.ext (PhysicalSplitLocus.shift_mul u z t x.val) }
  let : MulAction Circle B := act
  let : ContinuousSMul Circle B := by
    constructor
    apply Continuous.subtype_mk
    change Continuous (fun p : Circle × B => UniversalCircle4.shiftCircle u p.1 p.2.val)
    unfold UniversalCircle4.shiftCircle
    fun_prop
  have hKB : K ⊆ B := by
    intro x hx
    have hxS := hKfiber hx
    have hsG : Function.Surjective (fderiv ℝ G x) := by
      intro y
      obtain ⟨v, hv⟩ := hKonto x hx (y, 0)
      exact ⟨v, congrArg Prod.fst hv⟩
    obtain ⟨R, hR⟩ := DiracSliceSplit.of_surjective (D x) (fderiv ℝ G x)
      (hD x) (hslice x) hsG
    have ht := CurvatureIndexFromDirac.curvature_pair G f₁ f₂ L T3 hr hl x
      (D x) (hD x) (hslice x) hsG (hsecond x) (hcompact x)
    have hs : Function.Surjective (restrictedDerivative G f₁ x) := by
      intro z
      obtain ⟨v, hv⟩ := hKonto x hx (0, z)
      exact ⟨⟨v, congrArg Prod.fst hv⟩, congrArg Prod.snd hv⟩
    have hj := JointRegularFredholm.joint_regular (fderiv ℝ G x) (fderiv ℝ f₁ x)
      R hR ht.1 hs
    exact ⟨⟨hKnonzero x hx, SplitRegularLocus.of_fredholm hj.1 (hKonto x hx)⟩, hxS⟩
  let KB : Set B := Subtype.val ⁻¹' K
  have hKBcompact : IsCompact KB := AmbientNeighborhood.compact_preimage hK hKB
  have hKBinv : ∀ (z : Circle) x, x ∈ KB → z • x ∈ KB := by
    intro z x hx
    exact hKinv z x.val hx
  have hsplitB (x : P × E) (hx : x ∈ B) : ∃ S : F →L[ℝ] P × E,
      (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F := by
    obtain ⟨R, hR⟩ := hx.1.2
    refine ⟨R.comp (ContinuousLinearMap.inl ℝ F Z), ?_⟩
    apply ContinuousLinearMap.ext
    intro y
    exact congrArg Prod.fst (congrArg (fun A : F × Z →L[ℝ] F × Z => A (y, 0)) hR)
  have hcurv (x : P × E) (hx : x ∈ B) :
      (restrictedDerivative G f₂ x).IsFredholm ∧
      (restrictedDerivative G f₂ x).toLinearMap.index = 2 * k := by
    obtain ⟨R, hR⟩ := hsplitB x hx
    have hsG : Function.Surjective (fderiv ℝ G x) := fun y =>
      ⟨R y, congrArg (fun A : F →L[ℝ] F => A y) hR⟩
    have hi := CurvatureIndexFromDirac.curvature_pair G f₁ f₂ L T3 hr hl x
      (D x) (hD x) (hslice x) hsG (hsecond x) (hcompact x)
    exact ⟨hi.2.1, by simpa only [hindex] using hi.2.2.2⟩
  have hη : η ∈ regularValuesWithin G f₁ B 0 := by
    intro x hx _ _ z
    obtain ⟨v, hv⟩ := SplitRegularLocus.surjective hx.1.2 (0, z)
    exact ⟨⟨v, congrArg Prod.fst hv⟩, congrArg Prod.snd hv⟩
  obtain ⟨N, hN, hKN, hNinv, hfield⟩ :=
    LocalRegularNeighborhoodField.exists_invariant G D f₁ f₂ L hG B
      (fun x _ => hslice x) hsplitB (fun x _ => hD x) (fun x _ => hsecond x)
      k (fun x _ => hindex x) T3 hr hl h₁ h₂ (fun _ hx => hx.2.1)
      η (fun _ hx => hx.2.2) hη (fun x hx => (hcurv x hx).1) (fun x _ => hcompact x)
      (2 * k) (fun x hx => (hcurv x hx).2) KB hKBcompact hKBinv
  obtain ⟨O, hO, hOU, htrace⟩ := AmbientNeighborhood.exists_open_trace S U hU N hN
  have hKO : K ⊆ O := by
    intro x hx
    have hm : x ∈ Subtype.val '' N := ⟨⟨x, hKB hx⟩, hKN hx, rfl⟩
    rw [← htrace] at hm
    exact hm.1
  refine ⟨O, hO, hKO, (fun x hx => (hOU hx.1).1), ?_, ?_⟩
  · intro z x hx
    have hm : x ∈ Subtype.val '' N := by rw [← htrace]; exact hx
    obtain ⟨y, hy, rfl⟩ := hm
    have hz : UniversalCircle4.shiftCircle u z y.val ∈ Subtype.val '' N :=
      ⟨z • y, (hNinv z y).mpr hy, rfl⟩
    rw [← htrace] at hz
    exact hz.1
  · rw [← htrace] at hfield
    exact of_actual _ (2 * k) hfield

end IndexTheory.FredholmOrientation.S06LocalNeighborhood

#lint- only unusedArguments simpNF checkType synTaut
