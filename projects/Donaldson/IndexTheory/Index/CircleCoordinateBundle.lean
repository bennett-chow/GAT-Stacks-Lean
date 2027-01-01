import IndexTheory.Index.CircleCoordinatePrincipal

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CircleCoordinateBundle
open Set Topology Bundle
open OrbitPrincipalFiber CircleCoordinatePrincipal
open IndexTheory.Donaldson.ComplexHopfAtlas (phase phase_mul continuousOn_phase)
variable {X ι : Type*} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  (coordinate : ι → C(X,ℂ))
  (heq : ∀ i (z : Circle) x, coordinate i (z • x)=(z:ℂ)*coordinate i x)
  (hcover : ∀ x : X, ∃ i, coordinate i x≠0)

omit [ContinuousSMul Circle X] in
include heq hcover in
/-- Freeness follows from an actual weight-one coordinate detecting each
original point. It is not a separate principal-bundle or freeness hypothesis. -/
theorem freeAction : IsCancelSMul Circle X := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro z x hz
  obtain ⟨i,hi⟩ := hcover x
  have h := congrArg (coordinate i) hz
  rw [heq] at h
  apply Circle.ext
  exact (mul_eq_right₀ hi).mp h

omit [ContinuousSMul Circle X] in
include hcover in
theorem chart_cover : ∀ q : QuotientBase (X := X), ∃ i, q ∈ chartDomain coordinate i :=
  fun q => hcover q.out

/-- The genuine orbit-projection charts give a bundle on the original total
space topology and literal orbit fibers. -/
@[instance_reducible] def fiberBundle : FiberBundle Circle (Fiber (X := X)) :=
  OrbitPrincipalFiber.fiberBundle (trivialization coordinate heq) (chart_cover coordinate hcover)

/-- Both fiber torsors and the principal-bundle laws are constructed from the
actual detecting weight-one coordinates and their actual local charts. -/
theorem principalBundle :
    let := freeAction coordinate heq hcover
    let := fiberBundle coordinate heq hcover
    Bundle.IsPrincipalBundle (Fiber (X := X)) := by
  let := freeAction coordinate heq hcover
  exact OrbitPrincipalFiber.principalBundle (trivialization coordinate heq)
    (chart_cover coordinate hcover) (trivialization_equivariant coordinate heq)

/-- Transition convention: section j equals transition i j times section i. -/
def transition (i j : ι) (q : QuotientBase (X := X)) : Circle :=
  phase (coordinate i (localSection coordinate j q))

omit [ContinuousSMul Circle X] in
include heq in
theorem localSection_transition (i j : ι) (q : QuotientBase (X := X))
    (hq : q ∈ chartDomain coordinate i) :
    transition coordinate i j q • localSection coordinate i q=localSection coordinate j q := by
  have hn : coordinate i (localSection coordinate j q)≠0 :=
    (projection_mem_chartDomain coordinate heq i _).mp (by rwa [projection_localSection])
  have h := localSection_projection coordinate heq i (localSection coordinate j q) hn
  rw [projection_localSection] at h
  rw [h,transition,phaseSlice]
  exact smul_inv_smul _ _

include heq in
theorem continuousOn_transition (i j : ι) :
    ContinuousOn (transition coordinate i j) (chartDomain coordinate i ∩ chartDomain coordinate j) := by
  apply continuousOn_phase.comp
    ((coordinate i).continuous.comp_continuousOn
      ((continuousOn_localSection coordinate heq j).mono inter_subset_right))
  intro q hq
  exact (projection_mem_chartDomain coordinate heq i _).mp (by rw [projection_localSection]; exact hq.1)

omit [ContinuousSMul Circle X] in
include heq in
theorem transition_self (i : ι) (q : QuotientBase (X := X)) (hq : q ∈ chartDomain coordinate i) :
    transition coordinate i i q=1 := phase_localSection coordinate heq i q hq

omit [ContinuousSMul Circle X] in
include heq in
theorem transition_cocycle (i j k : ι) (q : QuotientBase (X := X))
    (hi : q ∈ chartDomain coordinate i) (hj : q ∈ chartDomain coordinate j) :
    transition coordinate i j q * transition coordinate j k q=transition coordinate i k q := by
  have hn : coordinate i (localSection coordinate j q)≠0 :=
    (projection_mem_chartDomain coordinate heq i _).mp (by rwa [projection_localSection])
  change _=phase (coordinate i (localSection coordinate k q))
  rw [← localSection_transition coordinate heq j k q hj,heq,phase_mul _ hn]
  exact mul_comm _ _

omit [ContinuousSMul Circle X] in
include heq in
theorem transition_inverse (i j : ι) (q : QuotientBase (X := X))
    (hi : q ∈ chartDomain coordinate i) (hj : q ∈ chartDomain coordinate j) :
    transition coordinate j i q=(transition coordinate i j q)⁻¹ := by
  have h := transition_cocycle coordinate heq i j i q hi hj
  rw [transition_self coordinate heq i q hi] at h
  exact eq_inv_of_mul_eq_one_right h

end IndexTheory.Index.CircleCoordinateBundle
#lint- only unusedArguments simpNF synTaut
