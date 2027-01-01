import IndexTheory.Index.RetainedRadiusLocalization
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.RetainedBoundaryChart
open Set Metric Topology
open RetainedRadiusLocalization RetainedRadiusHalfspace EquivariantRadiusPhaseChart
open EquivariantRadialRegularity SplitSubmersionLevelSet RegularPhaseSlice
open scoped ContDiff
variable {A E F K : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- A genuine radius-phase chart at a point on the SAME excision sphere yields
an actual retained-quotient boundary chart. The recovery restriction, original
retained set, physical action and all local membership premises are constructed.
The analytic triple chart remains an explicit input from the same-graph producer. -/
theorem exists_boundary_chart
    {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    {B : ((F × ℝ) × ℝ) →L[ℝ] A × E} {hB : D.comp B=ContinuousLinearMap.id ℝ _}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
    (f : A × E → F) (ℓ : E →L[ℂ] ℂ) (P : (A × E) →L[ℝ] K) (δ r : ℝ) (hr : 0<r)
    (he : (e : (A × E) → D.ker × ((F × ℝ) × ℝ))=
      coordinateMap D B hB (radiusPhaseEquation f ℓ P (r^2)))
    (hpos : ∀ x ∈ e.source, 0 < (ℓ x.2).re)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
    (x : A × E) (hx : x ∈ e.source) (hxδ : x ∈ ball 0 δ)
    (hfx : f x=0) (hphase : phaseFunctional ℓ x=0) (hradius : ‖P x‖=r) :
    let S := retainedSet f P δ r
    let hS := retainedSet_invariant f P δ r hf hP
    let act := RetainedPhysicalQuotient.physicalAction S (0:E) hS
    let e' := recoveryChart e δ
    let he' : (e' : (A × E) → D.ker × ((F × ℝ) × ℝ))=
      coordinateMap D B hB (radiusPhaseEquation f ℓ P (r^2)) := he
    let hpos' : ∀ y ∈ e'.source, 0 < (ℓ y.2).re := fun y hy => hpos y hy.1
    let hlocal := retainedSet_on_recoveryChart e f P δ r hr.le
    let xS : S := ⟨x,hfx,by simp only [hradius,lt_self_iff_false,and_false,not_false_eq_true]⟩
    ∃ qchart : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) (Halfspace D),
      qchart.source=@Quotient.mk S (@MulAction.orbitRel Circle S _ act) ''
        {y : S | y.val ∈ e.source ∩ ball 0 δ ∧ y.val.2 ∈ CirclePhaseSlice.sliceSet ℓ} ∧
      qchart.target=RetainedRadiusHalfspace.parameterDomain e' ∧
      @Quotient.mk S (@MulAction.orbitRel Circle S _ act) xS ∈ qchart.source ∧
      (qchart (@Quotient.mk S (@MulAction.orbitRel Circle S _ act) xS)).val=
        (kernelProjection D B hB x,0) ∧
      (∀ v : RetainedRadiusHalfspace.parameterDomain e',
        qchart (@Quotient.mk S (@MulAction.orbitRel Circle S _ act)
          (parameterSlice e' f ℓ P (r^2) he' S hpos' hlocal v).val)=v.val) ∧
      (∀ v : RetainedRadiusHalfspace.parameterDomain e',
        qchart.symm v.val=@Quotient.mk S (@MulAction.orbitRel Circle S _ act)
          (parameterSlice e' f ℓ P (r^2) he' S hpos' hlocal v).val) := by
  dsimp only
  let S := retainedSet f P δ r
  let hS := retainedSet_invariant f P δ r hf hP
  let act := RetainedPhysicalQuotient.physicalAction S (0:E) hS
  let hc := RetainedPhysicalQuotient.continuous_actual_action S (0:E) act (fun _ _ => rfl)
  let e' := recoveryChart e δ
  let hpos' : ∀ y ∈ e'.source, 0 < (ℓ y.2).re := fun y hy => hpos y hy.1
  let hlocal := retainedSet_on_recoveryChart e f P δ r hr.le
  let xS : S := ⟨x,hfx,by simp only [hradius,lt_self_iff_false,and_false,not_false_eq_true]⟩
  have hs : x.2 ∈ CirclePhaseSlice.sliceSet ℓ := ⟨hphase,hpos x hx⟩
  obtain ⟨qc,hsource,htarget,hcenter,hcoord,hforward,hinverse⟩ :=
    RetainedHalfspaceQuotient.exists_quotient_chart e' f ℓ P (r^2) he S hpos' hlocal
      hS act hc (fun _ _ => rfl) xS ⟨hx,hxδ⟩ hs
  refine ⟨qc,hsource,htarget,hcenter,?_,hforward,hinverse⟩
  simpa only [xS,radiusSq,hradius,sub_self] using hcoord

end IndexTheory.Index.RetainedBoundaryChart
#lint- only unusedArguments simpNF synTaut
