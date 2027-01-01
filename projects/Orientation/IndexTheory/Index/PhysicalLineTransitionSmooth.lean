import IndexTheory.Index.PhysicalPrincipalBundle
import IndexTheory.Index.CircleCoordinateLine

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PhysicalLineTransitionSmooth
open Set Topology Bundle
open scoped ContDiff
variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- Actual weight-one transition scalar: first normalize in chart m, then
measure the phase in chart l. Defined on the ORIGINAL physical ambient space. -/
def coefficient (u : E) (ℓ m : E →L[ℂ] ℂ) (x : A × E) : ℂ :=
  CirclePhaseSlice.phaseScalar (ℓ (u+(PhysicalPhaseTransition.normalize u m x).2))

/-- Both actual nonzero functional conditions suffice for smoothness of the
weight-one transition in the original real norm. No argument branch is chosen. -/
theorem coefficient_contDiffAt (u : E) (ℓ m : E →L[ℂ] ℂ) {x : A × E}
    (hℓ : ℓ (u+x.2)≠0) (hm : m (u+x.2)≠0) :
    ContDiffAt ℝ ∞ (coefficient u ℓ m) x := by
  have hn := (PhysicalPhaseTransition.functional_normalize_ne_zero_iff u ℓ m hm).mpr hℓ
  exact (CirclePhaseSlice.phaseScalar_contDiffAt hn).comp x
    ((ℓ.restrictScalars ℝ).contDiff.contDiffAt.comp x
      (contDiffAt_const.add (PhysicalPhaseTransition.normalize_contDiffAt u m hm).snd))

theorem coefficient_contDiffOn (u : E) (ℓ m : E →L[ℂ] ℂ) :
    ContDiffOn ℝ ∞ (coefficient (A:=A) u ℓ m)
      {x | ℓ (u+x.2)≠0 ∧ m (u+x.2)≠0} :=
  fun _ hx => (coefficient_contDiffAt u ℓ m hx.1 hx.2).contDiffWithinAt

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem norm_coefficient (u : E) (ℓ m : E →L[ℂ] ℂ) {x : A × E}
    (hℓ : ℓ (u+x.2)≠0) (hm : m (u+x.2)≠0) :
    ‖coefficient u ℓ m x‖=1 :=
  CirclePhaseSlice.norm_phaseScalar
    ((PhysicalPhaseTransition.functional_normalize_ne_zero_iff u ℓ m hm).mpr hℓ)

omit [NormedSpace ℝ A] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- The native principal-bundle transition is exactly this ambient smooth
formula at the ORIGINAL orbit. This removes the quotient representative choice. -/
theorem transition_projection (S : Set (A × E)) (u : E)
    [act : MulAction Circle S]
    (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
    (ℓ m : E →L[ℂ] ℂ) (x : S)
    (hℓ : ℓ (u+x.val.2)≠0) (hm : m (u+x.val.2)≠0) :
    ((CircleCoordinateBundle.transition (PhysicalPrincipalBundle.coordinate S u) ℓ m
      (OrbitPrincipalFiber.projection x) : Circle) : ℂ)=coefficient u ℓ m x.val := by
  rw [CircleCoordinateBundle.transition,
    CircleCoordinatePrincipal.localSection_projection _
      (PhysicalPrincipalBundle.coordinate_equivariant S u ha) m x hm]
  have hn : ℓ (u+(PhysicalPhaseTransition.normalize u m x.val).2)≠0 :=
    (PhysicalPhaseTransition.functional_normalize_ne_zero_iff u ℓ m hm).mpr hℓ
  change ((IndexTheory.Donaldson.ComplexHopfAtlas.phase
    (ℓ (u+(CircleCoordinatePrincipal.phaseSlice (PhysicalPrincipalBundle.coordinate S u) m x).val.2))) : ℂ)=_
  rw [PhysicalPrincipalBundle.phaseSlice_eq_normalize S u ha m x hm]
  exact IndexTheory.Donaldson.ComplexHopfAtlas.phase_coe hn

end IndexTheory.Index.PhysicalLineTransitionSmooth
#lint- only unusedArguments simpNF synTaut
