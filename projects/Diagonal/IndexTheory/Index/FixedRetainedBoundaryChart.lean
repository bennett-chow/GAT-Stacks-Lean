import IndexTheory.Index.SameGraphHalfspaceConsumer
import IndexTheory.Index.SameGraphRetainedContract
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.FixedRetainedBoundaryChart
open Set Metric Topology
open SplitSubmersionLevelSet EquivariantRadiusPhaseChart EquivariantRadialRegularity
open RetainedRadiusHalfspace RetainedRadiusLocalization EquivariantRadialLink
open scoped ContDiff
variable {A E F W : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The actual retained boundary chart, including its full original orbit
representative identities and the genuine radius-phase derivative. -/
def ExactChart {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (f : A × E → F) (P : (A × E) →L[ℝ] K) (δ r : ℝ) (hr : 0<r)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
    (x : A × E) (ℓ : E →L[ℂ] ℂ) : Prop :=
    let D := fderiv ℝ (radiusPhaseEquation f ℓ P (r^2)) x
    let S := retainedSet f P δ r
    let hS := retainedSet_invariant f P δ r hf hP
    let act := RetainedPhysicalQuotient.physicalAction S (0:E) hS
    ∃ xS : S, xS.val=x ∧
    ∃ B : ((F × ℝ) × ℝ) →L[ℝ] A × E,
    ∃ hB : D.comp B=ContinuousLinearMap.id ℝ ((F × ℝ) × ℝ),
    ∃ e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)),
    ∃ he : (e : (A × E) → D.ker × ((F × ℝ) × ℝ))=
        coordinateMap D B hB (radiusPhaseEquation f ℓ P (r^2)),
    ∃ hpos : ∀ y ∈ e.source, 0<(ℓ y.2).re,
      x ∈ e.source ∧ x ∈ ball 0 δ ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
    ∃ qc : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) (Halfspace D),
      qc.source=@Quotient.mk S (@MulAction.orbitRel Circle S _ act) ''
        {y : S | y.val ∈ e.source ∩ ball 0 δ ∧ y.val.2 ∈ CirclePhaseSlice.sliceSet ℓ} ∧
      qc.target=RetainedRadiusHalfspace.parameterDomain (recoveryChart e δ) ∧
      @Quotient.mk S (@MulAction.orbitRel Circle S _ act) xS ∈ qc.source ∧
      (qc (@Quotient.mk S (@MulAction.orbitRel Circle S _ act) xS)).val=
        (kernelProjection D B hB x,0) ∧
      (∀ v : RetainedRadiusHalfspace.parameterDomain (recoveryChart e δ),
        qc (@Quotient.mk S (@MulAction.orbitRel Circle S _ act)
          (parameterSlice (recoveryChart e δ) f ℓ P (r^2) he S
            (fun y hy => hpos y hy.1)
            (retainedSet_on_recoveryChart e f P δ r hr.le) v).val)=v.val) ∧
      (∀ v : RetainedRadiusHalfspace.parameterDomain (recoveryChart e δ),
        qc.symm v.val=@Quotient.mk S (@MulAction.orbitRel Circle S _ act)
          (parameterSlice (recoveryChart e δ) f ℓ P (r^2) he S
            (fun y hy => hpos y hy.1)
            (retainedSet_on_recoveryChart e f P δ r hr.le) v).val)

/-- Every point of the entire frontier of the explicitly selected retained
witness has an exact halfspace chart. Its nonzero spinor and positive real phase
are derived internally; no graph or radius is reselected. -/
theorem at_entire_frontier
    {f : A × E → F} {s : Set (A × E)} (R : F →L[ℝ] A × E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ F)
    (U : Circle →* (A × E) ≃ₗᵢ[ℝ] (A × E)) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x)=V z (f x))
    (ε δ : ℝ) (φ : (fderiv ℝ f 0).ker → A × E)
    (H : SameGraphRetainedContract.Witness (W:=W) f s R hR U V heq ε δ φ)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x,
      ‖kernelProjection (fderiv ℝ f 0) R hR (UniversalCircle4.shiftCircle (0:E) z x)‖=
        ‖kernelProjection (fderiv ℝ f 0) R hR x‖)
    (r : ℝ) (hr : 0<r) (hrε : r<ε)
    (x : {x : A × E // f x=0})
    (hx : x ∈ frontier (LocalGraphExcision.exterior f
      (kernelProjection (fderiv ℝ f 0) R hR) δ r)) :
    ∃ ℓ : E →L[ℂ] ℂ, x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ ∧
      ExactChart f (kernelProjection (fderiv ℝ f 0) R hR) δ r hr hf hP x.val ℓ := by
  let P := kernelProjection (fderiv ℝ f 0) R hR
  have hrec := H.2.2.2.1
  have hfront := H.2.2.2.2.1
  have hcharts := H.2.2.2.2.2.1
  have hretained := H.2.2.2.2.2.2
  rcases x with ⟨x,hfx⟩
  have hx' : x ∈ ball 0 δ ∧ ‖P x‖=r := by
    rw [(hfront r hr hrε).2.1] at hx
    exact hx
  have hexterior : (⟨x,hfx⟩ : {x : A × E // f x=0}) ∈
      LocalGraphExcision.exterior f P δ r := by
    change ¬(x ∈ ball 0 δ ∧ ‖P x‖<r)
    simp only [hx'.2,lt_self_iff_false,and_false,not_false_eq_true]
  obtain ⟨ℓ,hphase⟩ := SameGraphHalfspaceConsumer.exists_positive_phase
    ((hretained r hr hrε).2.2.2.1 ⟨x,hfx⟩ hexterior)
  refine ⟨ℓ,hphase,?_⟩
  generalize hvEq : P x=v at hx'
  have hv : v ∈ ball 0 ε := mem_ball_zero_iff.mpr (hx'.2.trans_lt hrε)
  have hvn : v≠0 := by
    intro hz
    have hh := hx'.2
    rw [hz,norm_zero] at hh
    exact (ne_of_gt hr) hh.symm
  have hrecovery : φ v=x := by
    rw [← hvEq]
    exact hrec x hx'.1 hfx
  subst x
  have hradius : ‖v‖=r := hx'.2
  subst r
  dsimp only [ExactChart]
  obtain ⟨B,hB,e,he,hxe,hes,hei⟩ := hcharts v hv hvn ℓ hphase.2
  have epos : ∀ y ∈ e.source, 0<(ℓ y.2).re := fun _ hy => (hes hy).2
  have hPradius : ‖P (φ v)‖=‖v‖ := congrArg norm hvEq
  obtain ⟨qc,hsource,htarget,hcenter,hcoord,hforward,hinverse⟩ :=
    RetainedBoundaryChart.exists_boundary_chart e f ℓ P δ ‖v‖ hr he epos hf hP
      (φ v) hxe hx'.1 hfx hphase.1 hPradius
  refine ⟨⟨φ v,hfx,?_⟩,rfl,B,hB,e,he,epos,hxe,hx'.1,hei,qc,
    hsource,htarget,hcenter,hcoord,hforward,hinverse⟩
  change ¬(φ v ∈ ball 0 δ ∧ ‖P (φ v)‖<‖v‖)
  simp only [hPradius,lt_self_iff_false,and_false,not_false_eq_true]
end IndexTheory.Index.FixedRetainedBoundaryChart
#lint- only unusedArguments simpNF synTaut
