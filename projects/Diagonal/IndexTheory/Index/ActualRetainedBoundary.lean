import IndexTheory.Index.OriginalPhaseBoundaryModel
import IndexTheory.Index.FixedRetainedBoundaryChart
import IndexTheory.Index.RecoveryBoundaryCompatibility
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualRetainedBoundary
open Set Topology
open scoped ContDiff
open ReducibleEquationRecenter RetainedRadiusLocalization
open RadiusBoundaryChartData SplitSubmersionLevelSet EquivariantRadiusPhaseChart
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Package the actually constructed SAME-region boundary chart in the native
compatibility data, retaining its exact original quotient representative and
center, and derive its finite model from the genuine physical reference index. -/
theorem exists_modelled_chart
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
    (δ r : ℝ) (hr : 0<r)
    (hf : ∀ (z : Circle) y, equation G f1 p u η (UniversalCircle4.shiftCircle (0:E) z y)=0 ↔
      equation G f1 p u η y=0)
    (hπ : ∀ (z : Circle) y,
      ‖kernelProjection (fderiv ℝ (equation G f1 p u η) 0) R0 hR0
        (UniversalCircle4.shiftCircle (0:E) z y)‖=
      ‖kernelProjection (fderiv ℝ (equation G f1 p u η) 0) R0 hR0 y‖)
    (x : retainedSet (equation G f1 p u η)
      (kernelProjection (fderiv ℝ (equation G f1 p u η) 0) R0 hR0) δ r)
    (ℓ : E →L[ℂ] ℂ) (hphase : x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ)
    (Hchart : FixedRetainedBoundaryChart.ExactChart (equation G f1 p u η)
      (kernelProjection (fderiv ℝ (equation G f1 p u η) 0) R0 hR0)
      δ r hr hf hπ x.val ℓ) :
    let f := equation G f1 p u η
    let π := kernelProjection (fderiv ℝ f 0) R0 hR0
    let A := fderiv ℝ (radiusPhaseEquation f ℓ π (r^2)) x.val
    let S := retainedSet f π δ r
    let act := RetainedPhysicalQuotient.physicalAction S (0:E)
      (retainedSet_invariant f π δ r hf hπ)
    ∃ C : Data f ℓ π (r^2) S A,
      x.val ∈ C.chart.source ∧
      FiniteDimensional ℝ A.ker ∧ (Module.finrank ℝ A.ker : ℤ)=2*k-2 ∧
      Nonempty (A.ker ≃L[ℝ] EuclideanSpace ℝ (Fin (2*k-2).toNat)) ∧ 1≤k ∧
      ∃ q, C.Spec act q ∧
        @Quotient.mk S (@MulAction.orbitRel Circle S _ act) x ∈ q.source ∧
        (q (@Quotient.mk S (@MulAction.orbitRel Circle S _ act) x)).val=
          (kernelProjection A C.rightInverse C.comp_rightInverse x.val,0) := by
  let f := equation G f1 p u η
  let π := kernelProjection (fderiv ℝ f 0) R0 hR0
  let S := retainedSet f π δ r
  let act := RetainedPhysicalQuotient.physicalAction S (0:E)
    (retainedSet_invariant f π δ r hf hπ)
  obtain ⟨xS,hxS,B0,hB0,e,he,hpos,hx,hball,hei,q,hs,ht,hcenter,hcoord,hforward,hinverse⟩ := Hchart
  have hxx : xS=x := Subtype.ext hxS
  subst xS
  have hphys : u+(recenter p u x.val).2=x.val.2 := by
    change u+(x.val.2-u)=x.val.2
    abel
  have hn : x.val.2≠0 := by
    intro hz
    have hh := hphase.2
    rw [hz,map_zero] at hh
    exact (lt_irrefl (0:ℝ)) hh
  have hGzero : G (recenter p u x.val)=0 := congrArg Prod.fst x.property.1
  have hFzero : f1 (recenter p u x.val)-η=0 := congrArg Prod.snd x.property.1
  have hreg := hregular _ (hphys ▸ hn) hGzero (sub_eq_zero.mp hFzero)
  obtain ⟨hfinite,hdim,hk,hmodel⟩ := OriginalPhaseBoundaryModel.actual_boundary_model
    G f1 D L B c u hG hf1 hg hB hinv T3 hl p η hη k Hphase R0 hR0
    x.val x.property.1 hreg ℓ hphase.2 r B0 hB0
  let C := RecoveryBoundaryCompatibility.recoveryData (δ:=δ) ℓ e he hpos hei hr.le
  have hC : C.Spec act q := ⟨hs,ht,hforward,hinverse⟩
  exact ⟨C,⟨hx,hball⟩,hfinite,hdim,hmodel,hk,q,hC,hcenter,hcoord⟩
end IndexTheory.Index.ActualRetainedBoundary
#lint- only unusedArguments simpNF synTaut
