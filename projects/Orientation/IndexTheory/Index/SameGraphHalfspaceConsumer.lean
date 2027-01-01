import IndexTheory.Index.RetainedBoundaryChart
import IndexTheory.Index.SameGraphRadiusContract
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SameGraphHalfspaceConsumer
open Set Metric Topology
open SplitSubmersionLevelSet EquivariantRadiusPhaseChart EquivariantRadialRegularity
open RetainedRadiusHalfspace RetainedRadiusLocalization EquivariantRadialLink
open scoped ContDiff
variable {A E F W : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Exact local quotient halfspace contract retaining the actual triple
operator, original representatives and inherited topologies. -/
def HasExactBoundaryChart {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (f : A × E → F) (P : (A × E) →L[ℝ] K) (δ r : ℝ)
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
      (e : (A × E) → D.ker × ((F × ℝ) × ℝ))=
        coordinateMap D B hB (radiusPhaseEquation f ℓ P (r^2)) ∧
      x ∈ e.source ∧ x ∈ ball 0 δ ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
    ∃ qc : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) (Halfspace D),
      qc.source=@Quotient.mk S (@MulAction.orbitRel Circle S _ act) ''
        {y : S | y.val ∈ e.source ∩ ball 0 δ ∧ y.val.2 ∈ CirclePhaseSlice.sliceSet ℓ} ∧
      qc.target=RetainedRadiusHalfspace.parameterDomain (recoveryChart e δ) ∧
      @Quotient.mk S (@MulAction.orbitRel Circle S _ act) xS ∈ qc.source ∧
      (qc (@Quotient.mk S (@MulAction.orbitRel Circle S _ act) xS)).val=
        (kernelProjection D B hB x,0)

/-- Consume the SAME graph at EVERY point of its entire retained frontier.
The original positive phase and actual invariances stay explicit. The output
retains the genuine triple derivative, exact quotient source/model target,
boundary coordinate zero and the actual smooth ambient inverse chart. -/
theorem entire_frontier_exact_halfspace_charts
    {f : A × E → F} {s : Set (A × E)} (R : F →L[ℝ] A × E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ F)
    (U : Circle →* (A × E) ≃ₗᵢ[ℝ] (A × E))
    (H : SameGraphRadiusContract.Data (W:=W) f s R hR U)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x,
      ‖kernelProjection (fderiv ℝ f 0) R hR (UniversalCircle4.shiftCircle (0:E) z x)‖=
        ‖kernelProjection (fderiv ℝ f 0) R hR x‖) :
    let P := kernelProjection (fderiv ℝ f 0) R hR
    ∃ ε : ℝ, 0<ε ∧ ∃ δ : ℝ, 0<δ ∧
    ∀ r : ℝ, 0<r → r<ε →
      (IsOpen (LocalGraphExcision.zeroBall f P δ r) ∧
       frontier (LocalGraphExcision.exterior f P δ r)=
         {x : {x : A × E // f x=0} | x.val ∈ ball 0 δ ∧ ‖P x.val‖=r} ∧
       (IsCompact {x | f x=0} → IsCompact (LocalGraphExcision.exterior f P δ r)) ∧
       Nonempty (Quotient (ambientOrbitSetoid U (radialLink f P δ r)) ≃ₜ Projectivization ℂ W)) ∧
    ∀ x : {x : A × E // f x=0},
      x ∈ frontier (LocalGraphExcision.exterior f P δ r) →
    ∀ ℓ : E →L[ℂ] ℂ, x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ →
    HasExactBoundaryChart f P δ r hf hP x.val ℓ := by
  dsimp only
  let P := kernelProjection (fderiv ℝ f 0) R hR
  let ε := H.choose
  have hε := H.choose_spec.1
  let δ := H.choose_spec.2.choose
  have hδ := H.choose_spec.2.choose_spec.1
  let φ := H.choose_spec.2.choose_spec.2.choose
  have data := H.choose_spec.2.choose_spec.2.choose_spec
  have hrec := data.2.2.2.1
  have hfront := data.2.2.2.2.1
  have hcharts := data.2.2.2.2.2
  refine ⟨ε,hε,δ,hδ,?_⟩
  intro r hr hrε
  refine ⟨hfront r hr hrε,?_⟩
  rintro ⟨x,hfx⟩ hx ℓ hphase
  have hx' : x ∈ ball 0 δ ∧ ‖P x‖=r := by
    rw [(hfront r hr hrε).2.1] at hx
    exact hx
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
  dsimp only [HasExactBoundaryChart]
  obtain ⟨B,hB,e,he,hxe,hes,hei⟩ := hcharts v hv hvn ℓ hphase.2
  have epos : ∀ y ∈ e.source, 0<(ℓ y.2).re := fun _ hy => (hes hy).2
  have hPradius : ‖P (φ v)‖=‖v‖ := congrArg norm hvEq
  obtain ⟨qc,hsource,htarget,hcenter,hcoord,_,_⟩ :=
    RetainedBoundaryChart.exists_boundary_chart e f ℓ P δ ‖v‖ hr he epos hf hP
      (φ v) hxe hx'.1 hfx hphase.1 hPradius
  refine ⟨⟨φ v,hfx,?_⟩,rfl,B,hB,e,he,hxe,hx'.1,hei,qc,hsource,htarget,hcenter,hcoord⟩
  change ¬(φ v ∈ ball 0 δ ∧ ‖P (φ v)‖<‖v‖)
  simp only [hPradius,lt_self_iff_false,and_false,not_false_eq_true]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- At a nonzero original spinor, Hahn--Banach constructs a positive phase
functional with zero imaginary part. No extra phase premise is needed. -/
theorem exists_positive_phase {v : E} (hv : v≠0) :
    ∃ ℓ : E →L[ℂ] ℂ, v ∈ CirclePhaseSlice.sliceSet ℓ := by
  obtain ⟨ℓ,_,hℓ⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv)
  refine ⟨ℓ,?_⟩
  change (ℓ v).im=0 ∧ 0<(ℓ v).re
  rw [hℓ]
  exact ⟨Complex.ofReal_im _,norm_pos_iff.mpr hv⟩

/-- The same entire frontier and projective-link package now supplies an
actual halfspace chart at every nonzero spinor point, constructing its positive
phase functional internally. No second graph or excision witness is chosen. -/
theorem entire_frontier_nonzero_halfspace_charts
    {f : A × E → F} {s : Set (A × E)} (R : F →L[ℝ] A × E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ F)
    (U : Circle →* (A × E) ≃ₗᵢ[ℝ] (A × E))
    (H : SameGraphRadiusContract.Data (W:=W) f s R hR U)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x,
      ‖kernelProjection (fderiv ℝ f 0) R hR (UniversalCircle4.shiftCircle (0:E) z x)‖=
        ‖kernelProjection (fderiv ℝ f 0) R hR x‖) :
    let P := kernelProjection (fderiv ℝ f 0) R hR
    ∃ ε : ℝ, 0<ε ∧ ∃ δ : ℝ, 0<δ ∧
    ∀ r : ℝ, 0<r → r<ε →
      (IsOpen (LocalGraphExcision.zeroBall f P δ r) ∧
       frontier (LocalGraphExcision.exterior f P δ r)=
         {x : {x : A × E // f x=0} | x.val ∈ ball 0 δ ∧ ‖P x.val‖=r} ∧
       (IsCompact {x | f x=0} → IsCompact (LocalGraphExcision.exterior f P δ r)) ∧
       Nonempty (Quotient (ambientOrbitSetoid U (radialLink f P δ r)) ≃ₜ Projectivization ℂ W)) ∧
    ∀ x : {x : A × E // f x=0},
      x ∈ frontier (LocalGraphExcision.exterior f P δ r) →
    x.val.2≠0 → ∃ ℓ : E →L[ℂ] ℂ, x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ ∧
    HasExactBoundaryChart f P δ r hf hP x.val ℓ := by
  obtain ⟨ε,hε,δ,hδ,hcharts⟩ := entire_frontier_exact_halfspace_charts R hR U H hf hP
  refine ⟨ε,hε,δ,hδ,?_⟩
  intro r hr hrε
  refine ⟨(hcharts r hr hrε).1,?_⟩
  intro x hx hn
  obtain ⟨ℓ,hℓ⟩ := exists_positive_phase hn
  exact ⟨ℓ,hℓ,(hcharts r hr hrε).2 x hx ℓ hℓ⟩

end IndexTheory.Index.SameGraphHalfspaceConsumer
set_option pp.proofs true in
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @IndexTheory.Index.SameGraphHalfspaceConsumer.entire_frontier_exact_halfspace_charts
#print axioms IndexTheory.Index.SameGraphHalfspaceConsumer.entire_frontier_exact_halfspace_charts
set_option pp.proofs true in
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @IndexTheory.Index.SameGraphHalfspaceConsumer.entire_frontier_nonzero_halfspace_charts
#print axioms IndexTheory.Index.SameGraphHalfspaceConsumer.entire_frontier_nonzero_halfspace_charts
#lint- only unusedArguments simpNF synTaut
