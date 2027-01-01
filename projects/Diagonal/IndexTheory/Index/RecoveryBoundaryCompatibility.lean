import IndexTheory.Index.RetainedBoundaryCompatibility
import IndexTheory.Index.RetainedRadiusLocalization

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.RecoveryBoundaryCompatibility
open Set Topology Metric
open scoped ContDiff
open SplitSubmersionLevelSet EquivariantRadiusPhaseChart EquivariantRadialRegularity
open RetainedRadiusLocalization RadiusBoundaryChartData RetainedBoundaryCompatibility
variable {A E F K : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  {f : A × E → F} {P : (A × E) →L[ℝ] K} {δ r : ℝ}
  {D₁ D₂ : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
  {B₁ B₂ : ((F × ℝ) × ℝ) →L[ℝ] A × E}
  {h₁ : D₁.comp B₁=ContinuousLinearMap.id ℝ _}
  {h₂ : D₂.comp B₂=ContinuousLinearMap.id ℝ _}

/-- The SAME recovery ball supplies the exact local retained-membership
premise and preserves the actual chart and its inverse derivative. -/
def recoveryData (ℓ : E →L[ℂ] ℂ)
    (e : OpenPartialHomeomorph (A × E) (D₁.ker × ((F × ℝ) × ℝ)))
    (he : (e : (A × E) → D₁.ker × ((F × ℝ) × ℝ))=
      coordinateMap D₁ B₁ h₁ (radiusPhaseEquation f ℓ P (r^2)))
    (hpos : ∀ x ∈ e.source, 0<(ℓ x.2).re)
    (hei : ContDiffOn ℝ ∞ e.symm e.target) (hr : 0≤r) :
    Data f ℓ P (r^2) (retainedSet f P δ r) D₁ where
  rightInverse := B₁
  comp_rightInverse := h₁
  chart := recoveryChart e δ
  chart_eq := he
  source_positive := fun x hx => hpos x hx.1
  local_member := retainedSet_on_recoveryChart e f P δ r hr
  inverse_smooth := recoveryChart_inverse_smooth e δ hei

/-- Two genuine radius-phase charts on the SAME excision projection and
recovery ball produce exact compatible original-quotient boundary charts.
All local retained-membership and circle-action continuity obligations are
proved here; analytic charts and their actual centers remain explicit inputs. -/
theorem exists_compatible_recovery_charts (ℓ m : E →L[ℂ] ℂ)
    (e₁ : OpenPartialHomeomorph (A × E) (D₁.ker × ((F × ℝ) × ℝ)))
    (e₂ : OpenPartialHomeomorph (A × E) (D₂.ker × ((F × ℝ) × ℝ)))
    (he₁ : (e₁ : (A × E) → D₁.ker × ((F × ℝ) × ℝ))=
      coordinateMap D₁ B₁ h₁ (radiusPhaseEquation f ℓ P (r^2)))
    (he₂ : (e₂ : (A × E) → D₂.ker × ((F × ℝ) × ℝ))=
      coordinateMap D₂ B₂ h₂ (radiusPhaseEquation f m P (r^2)))
    (hpos₁ : ∀ x ∈ e₁.source, 0<(ℓ x.2).re)
    (hpos₂ : ∀ x ∈ e₂.source, 0<(m x.2).re)
    (hei₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target)
    (hei₂ : ContDiffOn ℝ ∞ e₂.symm e₂.target) (hr : 0≤r)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
    (x y : retainedSet f P δ r)
    (hx : x.val ∈ e₁.source ∩ ball 0 δ) (hy : y.val ∈ e₂.source ∩ ball 0 δ)
    (hxphase : x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ)
    (hyphase : y.val.2 ∈ CirclePhaseSlice.sliceSet m) :
    let S := retainedSet f P δ r
    let hS := retainedSet_invariant f P δ r hf hP
    let act := RetainedPhysicalQuotient.physicalAction S (0:E) hS
    let C := recoveryData (δ:=δ) ℓ e₁ he₁ hpos₁ hei₁ hr
    let D := recoveryData (δ:=δ) m e₂ he₂ hpos₂ hei₂ hr
    ∃ qC qD, C.Spec act qC ∧ D.Spec act qD ∧
    let t := ambientTransition C D hf hP;
      ContDiffOn ℝ ∞ t t.source ∧ ContDiffOn ℝ ∞ t.symm t.target ∧
      (qC.symm.trans qD).source=Subtype.val ⁻¹' t.source ∧
      (∀ p ∈ (qC.symm.trans qD).source, ((qC.symm.trans qD) p).val=t p.val) ∧
      (∀ q ∈ (qD.symm.trans qC).source, ((qD.symm.trans qC) q).val=t.symm q.val) ∧
      (∀ p, (t p).2=p.2) ∧ (∀ q, (t.symm q).2=q.2) := by
  dsimp only
  let S := retainedSet f P δ r
  let hS := retainedSet_invariant f P δ r hf hP
  let act := RetainedPhysicalQuotient.physicalAction S (0:E) hS
  let hc := RetainedPhysicalQuotient.continuous_actual_action S (0:E) act (fun _ _ => rfl)
  let C := recoveryData (δ:=δ) ℓ e₁ he₁ hpos₁ hei₁ hr
  let D := recoveryData (δ:=δ) m e₂ he₂ hpos₂ hei₂ hr
  obtain ⟨qC,hC⟩ := C.exists_spec hS act hc (fun _ _ => rfl) x hx hxphase
  obtain ⟨qD,hD⟩ := D.exists_spec hS act hc (fun _ _ => rfl) y hy hyphase
  exact ⟨qC,qD,hC,hD,smooth_ambient_extension C D hf hP hS act (fun _ _ => rfl) qC qD hC hD⟩

end IndexTheory.Index.RecoveryBoundaryCompatibility
set_option pp.proofs true in
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @IndexTheory.Index.RecoveryBoundaryCompatibility.exists_compatible_recovery_charts
#print axioms IndexTheory.Index.RecoveryBoundaryCompatibility.exists_compatible_recovery_charts
#lint- only unusedArguments simpNF synTaut
