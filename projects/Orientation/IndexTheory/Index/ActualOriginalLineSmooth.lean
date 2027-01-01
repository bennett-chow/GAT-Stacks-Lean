import IndexTheory.Index.PullbackCircleLineSmoothBundle
import IndexTheory.Index.NativeLinePhasePullback
import IndexTheory.Index.PhysicalLinePhasePullbackComparison
import IndexTheory.Index.OriginalRetainedLineRepresentatives
import IndexTheory.Index.ActualOriginalSmoothBoundaryData
import IndexTheory.Index.SameRetainedChartCover
import IndexTheory.Index.ActualRetainedNativeBoundaryData
import IndexTheory.Index.OriginalPhaseBoundaryModel
import IndexTheory.Index.FixedRetainedBoundaryChart
import IndexTheory.Index.RecoveryBoundaryCompatibility
import IndexTheory.Index.ActualRetainedInterior
import IndexTheory.Index.ActualRetainedBoundary
import IndexTheory.Index.ActualRetainedAtlas
import IndexTheory.Index.ActualRetainedAtlasData
import IndexTheory.Index.OriginalRetainedBoundaryData
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualOriginalLineSmooth
open Set Topology
open scoped ContDiff
open ReducibleEquationRecenter RetainedRadiusLocalization
open RadiusBoundaryChartData SplitSubmersionLevelSet EquivariantRadiusPhaseChart
variable {P E F Z W : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

open OriginalProductCircleAction ActualRetainedAtlas FixedBoundaryModel
open RecenterSolutionQuotient RetainedPhysicalQuotient OrbitPrincipalFiber
open scoped Manifold
/-- Smoothness of the ORIGINAL physical weight-one line for the SAME chosen
retained atlas, for every quotient identification with the exact orbit formula. -/
def Data (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z) (k : ℤ)
    (R0 : (F × Z) →L[ℝ] P × E)
    (hR0 : (fderiv ℝ (equation G f1 p u η) 0).comp R0=ContinuousLinearMap.id ℝ _)
    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=
      fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η})
    (H0 : ActualOriginalSmoothBoundaryData.Data (W:=W) G f1 p u η k R0 hR0 heq hs) : Prop :=
    let H := H0.choose
    let f := equation G f1 p u η
    let projK := kernelProjection (fderiv ℝ f 0) R0 hR0
    ∀ r : ℝ, ∀ hr : 0<r, ∀ hrε : r<H.choose,
    let δ := H.choose_spec.2.choose
    let S₀ := {x | G x=0 ∧ f1 x=η}
    let T := solutionHomeomorph G f1 p u η '' LocalGraphExcision.exterior f projK δ r
    let hret := H.choose_spec.2.choose_spec.2.choose_spec.2 r hr hrε
    let native := H0.choose_spec.choose_spec.choose_spec r hr hrε
    let a₀ := originalSolutionAction G f1 u η hs
    let hS := ambientRetained_invariant S₀ u hs a₀ (fun _ _ => rfl) T hret.1
    let a := physicalAction (ambientRetained T) u hS
    let : MulAction Circle (ambientRetained T) := a
    let : ContinuousSMul Circle (ambientRetained T) := continuous_actual_action _ u a (fun _ _ => rfl)
    let hnS : ∀ x : ambientRetained T, u+x.val.2≠0 := by
      intro x
      obtain ⟨y,hy,hyx⟩ := x.property
      rw [← hyx]
      exact hret.2.2.2.2.1 y hy
    let : IsCancelSMul Circle (ambientRetained T) := PhysicalPrincipalBundle.freeAction _ u (fun _ _ => rfl) hnS
    let : FiberBundle Circle (OrbitPrincipalFiber.Fiber (X:=ambientRetained T)) := PhysicalPrincipalBundle.fiberBundle _ u (fun _ _ => rfl) hnS
    let : Bundle.IsPrincipalBundle (OrbitPrincipalFiber.Fiber (X:=ambientRetained T)) := PhysicalPrincipalBundle.principalBundle _ u (fun _ _ => rfl) hnS
    let I := @Quotient.mk _ (@MulAction.orbitRel Circle S₀ _ a₀) '' T
    ∃ cs : ChartedSpace (Halfspace (EuclideanSpace ℝ (Fin (2*k-2).toNat))) I,
    cs=native.choose_spec.2.2.2.2.choose ∧
    let := cs
    ∀ eO : QuotientBase (X:=ambientRetained T) ≃ₜ I,
    (∀ x : ambientRetained T, (eO (projection x)).val=
      @Quotient.mk S₀ (@MulAction.orbitRel Circle _ _ a₀) (retainedInclusion T x)) →
    let := fun q => RealComplexBundleRestrict.realModule (OrbitAssociatedLine.Line (X:=ambientRetained T) 1) q
    let := fun q => RealComplexBundleRestrict.realTower (OrbitAssociatedLine.Line (X:=ambientRetained T) 1) q
    let := RealComplexBundleRestrict.realVectorBundle (OrbitAssociatedLine.Line (X:=ambientRetained T) 1)
    ContMDiffVectorBundle ∞ ℂ ((eO.symm : I → QuotientBase (X:=ambientRetained T)) *ᵖ
      (OrbitAssociatedLine.Line (X:=ambientRetained T) 1))
      (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin (2*k-2).toNat)))

/-- The original physical weight-one line is smooth for the EXACT selected
native atlas of the SAME retained quotient image. Actual chart coverage,
affine phase comparison and all nonzero premises are derived. The conclusion
applies to every quotient homeomorphism with the genuine original orbit formula,
so it applies to the already constructed same-witness Hopf extension. -/
theorem of_native_data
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
    (R0 : (F × Z) →L[ℝ] P × E)
    (hR0 : (fderiv ℝ (equation G f1 p u η) 0).comp R0=ContinuousLinearMap.id ℝ _)

    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=
      fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η})
    (H0 : ActualOriginalSmoothBoundaryData.Data (W:=W) G f1 p u η k R0 hR0 heq hs) :
    Data G f1 p u η k R0 hR0 heq hs H0 := by
  delta Data
  intro H f projK r hr hrε δ S₀ T hret native a₀ hS a instA instCont hnS instFree instFB instPrincipal I
  let hf := H0.choose_spec.choose
  let hproj := H0.choose_spec.choose_spec.choose
  let S := retainedSet f projK δ r
  let act := physicalAction S (0:E) (retainedSet_invariant f projK δ r hf hproj)
  let : MulAction Circle S := act
  let : ContinuousSMul Circle S := continuous_actual_action S (0:E) act (fun _ _ => rfl)
  let eR := native.choose
  let cs := native.choose_spec.2.2.2.2.choose
  let := cs
  let hm := native.choose_spec.2.2.2.2.choose_spec.choose
  let := hm
  obtain ⟨_,_,_,_,_,_,hb,hi⟩ := native.choose_spec.2.2.2.2.choose_spec.choose_spec
  refine ⟨cs,rfl,?_⟩
  intro nativeCS eO hO
  have hcover := SameRetainedChartCover.actual_cover G f1 D L B c u hG hf1 hg hB hinv T3 hl p η hη k
    Hphase hregular R0 hR0 heq hs H hf hproj r hr hrε
  have hphase := NativeLinePhasePullback.transition_contMDiffOn f projK (r^2) S (fun _ _ => rfl)
    (2*k-2).toNat eR hb hi hcover
  have hrep := OriginalRetainedLineRepresentatives.same_physical_representatives G f1 p u η hs
    projK δ r hf hproj hret.1 eR native.choose_spec.1 eO hO
  have hglobal := PhysicalLinePhasePullbackComparison.transition_contMDiffOn S (ambientRetained T) (0:E) u
    (fun _ _ => rfl) (fun _ _ => rfl)
    (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin (2*k-2).toNat)))
    ⟨eR.symm,eR.symm.continuous⟩ ⟨eO.symm,eO.symm.continuous⟩ hrep hphase
  have hline := @PullbackCircleLineSmoothBundle.contMDiffVectorBundle
    (ambientRetained T) (E →L[ℂ] ℂ) inferInstance a inferInstance
    (PhysicalPrincipalBundle.coordinate (ambientRetained T) u)
    (PhysicalPrincipalBundle.coordinate_equivariant (ambientRetained T) u (fun _ _ => rfl))
    (PhysicalPrincipalBundle.coordinate_cover (ambientRetained T) u hnS)
    _ _ inferInstance inferInstance inferInstance I inferInstance
    (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin (2*k-2).toNat)))
    cs ⟨eO.symm,eO.symm.continuous⟩ hglobal
  exact hline
end IndexTheory.Index.ActualOriginalLineSmooth
#lint- only unusedArguments simpNF synTaut
