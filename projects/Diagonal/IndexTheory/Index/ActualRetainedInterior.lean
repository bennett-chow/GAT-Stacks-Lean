import IndexTheory.Index.OriginalPhaseInteriorModel
import IndexTheory.Index.GlobalRetainedInteriorCoverage
import IndexTheory.Index.ExcisionPhysicalNonzero
import IndexTheory.Index.ReducibleEquationRecenter
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualRetainedInterior
open Set Topology
open scoped ContDiff
open ReducibleEquationRecenter RetainedRadiusLocalization MixedRadiusPhaseTransition
open InteriorRetainedChartData SplitSubmersionLevelSet
variable {P E F Z K : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- EVERY actual nonfrontier retained point has a produced original quotient
interior chart and the SAME index-derived finite product model. Physical
nonvanishing, positive self-phase, split derivative and membership neighborhood
are all derived; none is an additional pointwise premise. -/
theorem exists_actual_interior
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun y => D y.1 (u+y.2))
    (hf1 : f1=fun y => B (u+y.2) (u+y.2)-(c+L y.1))
    (hg : ContDiff ℝ ∞ G) (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z:ℂ) • v) ((z:ℂ) • v)=B v v)
    (T3 : Z →L[ℝ] P) (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (p : P) (η : Z) (hη : -(c+L p)=η) (k : ℤ)
    (Hphase : OriginalPhaseBoundaryModel.SelfPhaseData G f1 u k)
    (hregular : ∀ y : P × E, u+y.2≠0 → G y=0 → f1 y=η →
      Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative G f1 y))
    (π : (P × E) →L[ℝ] K) (δ r : ℝ) (hδ : 0<δ) (hr : 0<r)
    (hf : ∀ (z : Circle) y, equation G f1 p u η (UniversalCircle4.shiftCircle (0:E) z y)=0 ↔
      equation G f1 p u η y=0)
    (hπ : ∀ (z : Circle) y, ‖π (UniversalCircle4.shiftCircle (0:E) z y)‖=‖π y‖)
    (x : retainedSet (equation G f1 p u η) π δ r)
    (hfront : (⟨x.val,x.property.1⟩ : {y : P × E // equation G f1 p u η y=0}) ∉
      frontier (LocalGraphExcision.exterior (equation G f1 p u η) π δ r)) :
    let f := equation G f1 p u η
    let ℓ := innerSL ℂ x.val.2
    let A := fderiv ℝ (interiorEquation f ℓ) x.val
    let S := retainedSet f π δ r
    let act := RetainedPhysicalQuotient.physicalAction S (0:E)
      (retainedSet_invariant f π δ r hf hπ)
    ∃ I : Data f ℓ S A,
      x.val ∈ I.chart.source ∧
      FiniteDimensional ℝ A.ker ∧ (Module.finrank ℝ A.ker : ℤ)=2*k-1 ∧
      Nonempty (A.ker ≃L[ℝ] (EuclideanSpace ℝ (Fin (2*k-2).toNat) × ℝ)) ∧ 1≤k ∧
      ∃ q, I.Spec act q ∧
        @Quotient.mk S (@MulAction.orbitRel Circle S _ act) x ∈ q.source ∧
        q (@Quotient.mk S (@MulAction.orbitRel Circle S _ act) x)=
          kernelProjection A I.rightInverse I.comp_rightInverse x.val := by
  let f := equation G f1 p u η
  let S := retainedSet f π δ r
  let ℓ := innerSL ℂ x.val.2
  let act := RetainedPhysicalQuotient.physicalAction S (0:E)
    (retainedSet_invariant f π δ r hf hπ)
  have hn : x.val.2≠0 := ExcisionPhysicalNonzero.exterior_spinor_ne_zero
    G f1 L T3 hl B c u hf1 p η hη π δ r hδ hr ⟨x.val,x.property.1⟩ x.property.2
  have hp : x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ :=
    ⟨inner_self_im (𝕜:=ℂ) _,(re_inner_self_pos (𝕜:=ℂ)).mpr hn⟩
  have hphys : u+(recenter p u x.val).2=x.val.2 := by
    change u+(x.val.2-u)=x.val.2
    abel
  have hGzero : G (recenter p u x.val)=0 := congrArg Prod.fst x.property.1
  have hFzero : f1 (recenter p u x.val)-η=0 := congrArg Prod.snd x.property.1
  have hreg := hregular _ (hphys ▸ hn) hGzero (sub_eq_zero.mp hFzero)
  obtain ⟨R,hR,hfinite,hdim,hmodel,hk⟩ := OriginalPhaseInteriorModel.actual_interior_model
    G f1 L B c u hf1 hg k Hphase p η x.val x.property.1 hn hreg
  have hs := (equation_analysis G f1 D L B c u hG hf1 hg hB hinv p η hη).1
  obtain ⟨U,hU,hxU,hlocal,I,hxI,hIU⟩ :=
    GlobalRetainedInteriorCoverage.exists_actual_chart_at_nonfrontier
      f ℓ π δ r hs x hfront hp.2 R hR
  have hc := RetainedPhysicalQuotient.continuous_actual_action S (0:E) act (fun _ _ => rfl)
  obtain ⟨q,hI⟩ := I.exists_spec (retainedSet_invariant f π δ r hf hπ) act hc
    (fun _ _ => rfl) x hxI hp
  refine ⟨I,hxI,hfinite,hdim,hmodel,hk,q,hI,?_,?_⟩
  · rw [hI.1]
    exact ⟨x,⟨hxI,hp⟩,rfl⟩
  · have hh := hI.2.2.1 (I.pointParameter x hxI hp)
    rw [I.representative_pointParameter] at hh
    exact hh
end IndexTheory.Index.ActualRetainedInterior
#lint- only unusedArguments simpNF synTaut
