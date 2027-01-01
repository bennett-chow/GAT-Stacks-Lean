import IndexTheory.Index.FixedRetainedBoundaryChart
import IndexTheory.Index.ChartDomainTransport
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.TransportExactRetainedChart
open Set Metric Topology
open scoped ContDiff
open SplitSubmersionLevelSet EquivariantRadiusPhaseChart EquivariantRadialRegularity
open RetainedRadiusHalfspace RetainedRadiusLocalization
variable {A E F K Y : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [TopologicalSpace Y]

/-- An exact chart on the transported retained region. Its source, target,
center and inverse representatives all come from the SAME analytic chart. -/
def At (f : A × E → F) (P : (A × E) →L[ℝ] K) (δ r : ℝ) (hr : 0<r)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
    (x : A × E) (ℓ : E →L[ℂ] ℂ)
    (eQ : UniversalCircleQuotient4.orbitQuotient
      (RetainedPhysicalQuotient.physicalAction (retainedSet f P δ r) (0:E)
        (retainedSet_invariant f P δ r hf hP)) ≃ₜ Y) (y : Y) : Prop :=
    let D := fderiv ℝ (radiusPhaseEquation f ℓ P (r^2)) x
    let S := retainedSet f P δ r
    let act := RetainedPhysicalQuotient.physicalAction S (0:E)
      (retainedSet_invariant f P δ r hf hP)
    ∃ B : ((F × ℝ) × ℝ) →L[ℝ] A × E,
    ∃ hB : D.comp B=ContinuousLinearMap.id ℝ ((F × ℝ) × ℝ),
    ∃ e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)),
    ∃ he : (e : (A × E) → D.ker × ((F × ℝ) × ℝ))=
      coordinateMap D B hB (radiusPhaseEquation f ℓ P (r^2)),
    ∃ hpos : ∀ z ∈ e.source, 0<(ℓ z.2).re,
    ∃ qc : OpenPartialHomeomorph Y (Halfspace D),
      x ∈ e.source ∩ ball 0 δ ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      qc.source=eQ '' (@Quotient.mk S (@MulAction.orbitRel Circle S _ act) ''
        {z : S | z.val ∈ e.source ∩ ball 0 δ ∧ z.val.2 ∈ CirclePhaseSlice.sliceSet ℓ}) ∧
      qc.target=RetainedRadiusHalfspace.parameterDomain (recoveryChart e δ) ∧
      y ∈ qc.source ∧ (qc y).val=(kernelProjection D B hB x,0) ∧
      ∀ v : RetainedRadiusHalfspace.parameterDomain (recoveryChart e δ),
        qc.symm v.val=eQ (@Quotient.mk S (@MulAction.orbitRel Circle S _ act)
          (parameterSlice (recoveryChart e δ) f ℓ P (r^2) he S
            (fun z hz => hpos z hz.1)
            (retainedSet_on_recoveryChart e f P δ r hr.le) v).val)

/-- Exact retained halfspace charts transport along the actual quotient
homeomorphism; the center and every inverse orbit representative are preserved. -/
theorem of_exact_chart (f : A × E → F) (P : (A × E) →L[ℝ] K) (δ r : ℝ) (hr : 0<r)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
    (x : A × E) (ℓ : E →L[ℂ] ℂ)
    (eQ : UniversalCircleQuotient4.orbitQuotient
      (RetainedPhysicalQuotient.physicalAction (retainedSet f P δ r) (0:E)
        (retainedSet_invariant f P δ r hf hP)) ≃ₜ Y)
    (H : FixedRetainedBoundaryChart.ExactChart f P δ r hr hf hP x ℓ) :
    ∃ xS : retainedSet f P δ r, xS.val=x ∧
      At f P δ r hr hf hP x ℓ eQ
        (eQ (@Quotient.mk _ (@MulAction.orbitRel Circle _ _
          (RetainedPhysicalQuotient.physicalAction (retainedSet f P δ r) (0:E)
            (retainedSet_invariant f P δ r hf hP))) xS)) := by
  obtain ⟨xS,hxS,B,hB,e,he,hpos,hx,hball,hei,qc,hs,ht,hcenter,hcoord,_,hinverse⟩ := H
  refine ⟨xS,hxS,B,hB,e,he,hpos,ChartDomainTransport.transport eQ qc,
    ⟨hx,hball⟩,hei,?_,?_,?_,?_,?_⟩
  · rw [ChartDomainTransport.source,hs]
  · rw [ChartDomainTransport.target,ht]
  · rw [ChartDomainTransport.source]
    exact ⟨_,hcenter,rfl⟩
  · simpa only [ChartDomainTransport.apply,eQ.symm_apply_apply] using hcoord
  · intro v
    rw [ChartDomainTransport.symm_apply,hinverse v]
end IndexTheory.Index.TransportExactRetainedChart
#lint- only unusedArguments simpNF synTaut
