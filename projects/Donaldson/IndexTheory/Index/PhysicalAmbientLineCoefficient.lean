import IndexTheory.Index.PhysicalOpenPhaseChart
import IndexTheory.Index.PhysicalLineTransitionSmooth

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.PhysicalAmbientLineCoefficient
open Set Topology RegularPhaseSlice PhysicalOpenPhaseDomain PhysicalOpenPhaseChart OrbitPrincipalFiber
open scoped ContDiff
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The actual associated-line coefficient on the original ambient phase model. -/
def coefficient (u : E) (s l m : E →L[ℂ] ℂ) (v : (phaseFunctional (A := P) s).ker) : ℂ :=
  PhysicalLineTransitionSmooth.coefficient u l m (realization u s v)

theorem coefficient_contDiffAt (u : E) (s l m : E →L[ℂ] ℂ)
    (v : (phaseFunctional (A := P) s).ker)
    (hl : l (u+(realization u s v).2)≠0) (hm : m (u+(realization u s v).2)≠0) :
    ContDiffAt ℝ ∞ (coefficient u s l m) v :=
  (PhysicalLineTransitionSmooth.coefficient_contDiffAt u l m hl hm).comp v
    (realization_contDiff u s).contDiffAt

/-- The actual full physical transition in an ambient chart is this smooth
coefficient at its exact original inverse representative. -/
theorem chart_formula (S : Set (P × E)) (u : E)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    [a : MulAction Circle S] (hc : ContinuousSMul Circle S)
    (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
    (hopen : IsOpen S) (s l m : E →L[ℂ] ℂ) [Nonempty (domain S u s)]
    (q : UniversalCircleQuotient4.orbitQuotient a)
    (hq : q ∈ (chart S u hS a hc ha s hopen).source)
    (hl : q ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S u) l)
    (hm : q ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S u) m) :
    let v := chart S u hS a hc ha s hopen q
    l (u+(realization u s v).2)≠0 ∧ m (u+(realization u s v).2)≠0 ∧
      ((CircleCoordinateBundle.transition (PhysicalPrincipalBundle.coordinate S u) l m q : Circle):ℂ)=
        coefficient u s l m v := by
  dsimp only
  let c := chart S u hS a hc ha s hopen
  have hd : c q ∈ domain S u s := by
    rw [← chart_target S u hS a hc ha s hopen]
    exact c.map_source hq
  let x : S := ⟨realization u s (c q),hd.1⟩
  have hr : projection x=q :=
    (chart_inverse_original S u hS a hc ha s hopen (c q) hd).symm.trans (c.left_inv hq)
  have hl' : l (u+x.val.2)≠0 :=
    (CircleCoordinatePrincipal.projection_mem_chartDomain _
      (PhysicalPrincipalBundle.coordinate_equivariant S u ha) l x).mp (by rwa [hr])
  have hm' : m (u+x.val.2)≠0 :=
    (CircleCoordinatePrincipal.projection_mem_chartDomain _
      (PhysicalPrincipalBundle.coordinate_equivariant S u ha) m x).mp (by rwa [hr])
  refine ⟨hl',hm',?_⟩
  have h := PhysicalLineTransitionSmooth.transition_projection S u ha l m x hl' hm'
  rwa [hr] at h

end IndexTheory.Index.PhysicalAmbientLineCoefficient
#lint- only unusedArguments simpNF synTaut
