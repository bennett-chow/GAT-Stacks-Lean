import IndexTheory.Index.RealComplexStableOrientation
import IndexTheory.Index.StabilizationChoice
import Mathlib.Tactic.Linter

/-! Actual bounded-right-inverse choice coherence for the stable kernel
orientation. The comparison changes by two genuine determinant-one shears
on the same literal kernel products. The stabilizers and finite index
convention remain fixed. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.StableOrientationChoice
open Module

theorem orientation_map_trans {A B C : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] (ι : Type*)
    (e : A ≃ₗ[ℝ] B) (f : B ≃ₗ[ℝ] C) :
    (Orientation.map ι e).trans (Orientation.map ι f) = Orientation.map ι (e.trans f) := by
  apply Equiv.ext
  intro o
  induction o using Module.Ray.ind with | h g hg => rfl

section RealComparison
variable {E F V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (D : E →L[ℝ] F) (C : W →L[ℝ] F) (J : V →L[ℝ] F)
  (R R' : F →L[ℝ] E × W) (S S' : F →L[ℝ] E × V)
  (hR : (D.coprod C).comp R = ContinuousLinearMap.id ℝ F)
  (hR' : (D.coprod C).comp R' = ContinuousLinearMap.id ℝ F)
  (hS : (D.coprod J).comp S = ContinuousLinearMap.id ℝ F)
  (hS' : (D.coprod J).comp S' = ContinuousLinearMap.id ℝ F)

/-- This identity compares actual maps on the original max-norm products;
the two choice changes are the already computed determinant-one shears. -/
theorem equivalence_change :
    StableKernelComparison.equivalence D C J R' S' hR' hS' =
      ((StabilizationChoice.changeEquiv (D.coprod C) R' R hR' hR J).trans
        (StableKernelComparison.equivalence D C J R S hR hS)).trans
          (StabilizationChoice.changeEquiv (D.coprod J) S S' hS hS' C) := by
  ext x <;> simp [StableKernelComparison.equivalence,StabilizationChoice.changeEquiv]

/-- Both genuine right-inverse choices disappear on orientations. The
proof uses their actual determinant-one shear formulas, including rank
zero, on the original finite kernel products. -/
theorem orientation_map_independent
    [FiniteDimensional ℝ (D.coprod C).ker] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ (D.coprod J).ker] [FiniteDimensional ℝ W]
    (ι : Type*) [Fintype ι]
    (hi : Fintype.card ι = finrank ℝ ((D.coprod C).ker × V)) :
    Orientation.map ι (StableKernelComparison.equivalence D C J R S hR hS).toLinearEquiv =
      Orientation.map ι (StableKernelComparison.equivalence D C J R' S' hR' hS').toLinearEquiv := by
  let e := StableKernelComparison.equivalence D C J R S hR hS
  let cR := StabilizationChoice.changeEquiv (D.coprod C) R' R hR' hR J
  let cS := StabilizationChoice.changeEquiv (D.coprod J) S S' hS hS' C
  have hcR (o : Orientation ℝ ((D.coprod C).ker × V) ι) :
      Orientation.map ι cR.toLinearEquiv o = o := by
    apply (Orientation.map_eq_iff_det_pos o cR.toLinearEquiv hi).mpr
    change 0 < (StabilizationChoice.changeEquiv (D.coprod C) R' R hR' hR J).toLinearEquiv.toLinearMap.det
    rw [StabilizationChoice.det_changeEquiv]
    exact zero_lt_one
  have hj : Fintype.card ι = finrank ℝ ((D.coprod J).ker × W) := hi.trans e.toLinearEquiv.finrank_eq
  have hcS (o : Orientation ℝ ((D.coprod J).ker × W) ι) :
      Orientation.map ι cS.toLinearEquiv o = o := by
    apply (Orientation.map_eq_iff_det_pos o cS.toLinearEquiv hj).mpr
    change 0 < (StabilizationChoice.changeEquiv (D.coprod J) S S' hS hS' C).toLinearEquiv.toLinearMap.det
    rw [StabilizationChoice.det_changeEquiv]
    exact zero_lt_one
  apply Equiv.ext
  intro o
  rw [equivalence_change D C J R R' S S' hR hR' hS hS']
  change Orientation.map ι e.toLinearEquiv o =
    Orientation.map ι ((cR.toLinearEquiv.trans e.toLinearEquiv).trans cS.toLinearEquiv) o
  rw [← orientation_map_trans,← orientation_map_trans]
  change Orientation.map ι e.toLinearEquiv o =
    Orientation.map ι cS.toLinearEquiv (Orientation.map ι e.toLinearEquiv
      (Orientation.map ι cR.toLinearEquiv o))
  rw [hcR,hcS]
end RealComparison

section ComplexReference
variable {E F W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (D : E →L[ℂ] F) (C : W →L[ℝ] F) (U : Submodule ℂ F)
  (R R' : F →L[ℝ] E × W) (S S' : F →L[ℂ] E × U)
  (hR : ((D.restrictScalars ℝ).coprod C).comp R = ContinuousLinearMap.id ℝ F)
  (hR' : ((D.restrictScalars ℝ).coprod C).comp R' = ContinuousLinearMap.id ℝ F)
  (hS : (FiniteComplexStabilizer.complexAugmented U D).comp S = ContinuousLinearMap.id ℂ F)
  (hS' : (FiniteComplexStabilizer.complexAugmented U D).comp S' = ContinuousLinearMap.id ℂ F)
  {ι κ ν ω : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] [Fintype ω] [DecidableEq ω]

/-- The actual real/complex relative orientation is independent of BOTH
the real and complex bounded right inverses. The actual real stabilizer,
complex reference stabilizer and finite index convention stay fixed. -/
theorem relativeOrientation_independent_rightInverses
    (b : Basis ι ℝ ((D.restrictScalars ℝ).coprod C).ker)
    (u : Basis κ ℂ U)
    (l : Basis ν ℂ (FiniteComplexStabilizer.complexAugmented U D).ker)
    (w : Basis ω ℝ W)
    (j : (ι ⊕ (κ × Fin 2)) ≃ ((ν × Fin 2) ⊕ ω)) :
    RealComplexStableOrientation.relativeOrientation D C U R S hR hS b u l w j =
      RealComplexStableOrientation.relativeOrientation D C U R' S' hR' hS' b u l w j := by
  let : FiniteDimensional ℝ ((D.restrictScalars ℝ).coprod C).ker := b.finiteDimensional_of_finite
  let : FiniteDimensional ℂ U := u.finiteDimensional_of_finite
  let : FiniteDimensional ℝ U := FiniteDimensional.trans ℝ ℂ U
  let : FiniteDimensional ℂ (FiniteComplexStabilizer.complexAugmented U D).ker :=
    l.finiteDimensional_of_finite
  let : FiniteDimensional ℝ (FiniteComplexStabilizer.complexAugmented U D).ker :=
    FiniteDimensional.trans ℝ ℂ _
  let : FiniteDimensional ℝ W := w.finiteDimensional_of_finite
  let J := U.subtypeL.restrictScalars ℝ
  let : FiniteDimensional ℝ ((D.restrictScalars ℝ).coprod J).ker :=
    (FiniteComplexStabilizer.referenceKernelEquiv U D).symm.finiteDimensional
  have hs : ((D.restrictScalars ℝ).coprod J).comp (S.restrictScalars ℝ) =
      ContinuousLinearMap.id ℝ F := by
    ext y
    exact congrArg (fun T : F →L[ℂ] F => T y) hS
  have hs' : ((D.restrictScalars ℝ).coprod J).comp (S'.restrictScalars ℝ) =
      ContinuousLinearMap.id ℝ F := by
    ext y
    exact congrArg (fun T : F →L[ℂ] F => T y) hS'
  have hi : Fintype.card (ι ⊕ (κ × Fin 2)) =
      finrank ℝ (((D.restrictScalars ℝ).coprod C).ker × U) :=
    (Module.finrank_eq_card_basis (b.prod (ComplexReferenceOrientation.realBasis u))).symm
  have hraw := orientation_map_independent (D.restrictScalars ℝ) C J R R'
    (S.restrictScalars ℝ) (S'.restrictScalars ℝ) hR hR' hs hs' (ι ⊕ (κ × Fin 2)) hi
  let φ := (FiniteComplexStabilizer.referenceKernelEquiv U D).prodCongr
    (ContinuousLinearEquiv.refl ℝ W)
  have href : Orientation.map (ι ⊕ (κ × Fin 2))
      (StableKernelComparison.realComplexEquivalence D C U R S hR hS).toLinearEquiv =
      Orientation.map (ι ⊕ (κ × Fin 2))
        (StableKernelComparison.realComplexEquivalence D C U R' S' hR' hS').toLinearEquiv := by
    change Orientation.map _ ((StableKernelComparison.equivalence (D.restrictScalars ℝ) C J R
      (S.restrictScalars ℝ) hR hs).toLinearEquiv.trans φ.toLinearEquiv) =
      Orientation.map _ ((StableKernelComparison.equivalence (D.restrictScalars ℝ) C J R'
        (S'.restrictScalars ℝ) hR' hs').toLinearEquiv.trans φ.toLinearEquiv)
    rw [← orientation_map_trans,← orientation_map_trans,hraw]
  unfold RealComplexStableOrientation.relativeOrientation
    OrientationFactorCancellation.stableOrientationTransfer
  rw [href]
end ComplexReference

end IndexTheory.Index.StableOrientationChoice
#lint- only unusedArguments simpNF synTaut
