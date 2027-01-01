import IndexTheory.Index.SpinCDeterminantCircle4
import IndexTheory.Index.OrbitProjectionHomeomorph
import Mathlib.Tactic.Linter

/-! The determinant unit-circle orbit quotient is the original manifold,
with a genuine homeomorphism and principal trivializations on literal orbits. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.DeterminantOrbitBase4
open Bundle Set Topology
open scoped Manifold ContDiff
open DeterminantCircle4 OrbitPrincipalFiber
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

theorem same_fiber_orbit (p q : (circleCore C).TotalSpace) (h : p.proj = q.proj) :
    ∃ z : Circle, z • q = p := by
  cases p with
  | mk x p =>
    cases q with
    | mk y q =>
      dsimp at h
      subst y
      refine ⟨(show Circle from p)/(show Circle from q),?_⟩
      exact congrArg (fun a : Circle => (⟨x,a⟩ : (circleCore C).TotalSpace))
        (div_mul_cancel (show Circle from p) (show Circle from q))

def baseHomeomorph : QuotientBase (X := (circleCore C).TotalSpace) ≃ₜ M :=
  OrbitProjectionHomeomorph.homeomorph (circleCore C).proj (fun _ _ => rfl)
    (FiberBundle.continuous_proj Circle (circleCore C).Fiber)
    (FiberBundle.isOpenMap_proj Circle (circleCore C).Fiber)
    (FiberBundle.surjective_proj Circle (circleCore C).Fiber) (same_fiber_orbit C)

theorem baseHomeomorph_projection (p : (circleCore C).TotalSpace) :
    baseHomeomorph C (projection p) = p.proj := rfl

theorem baseHomeomorph_symm_proj (p : (circleCore C).TotalSpace) :
    (baseHomeomorph C).symm p.proj = projection p := by
  rw [← baseHomeomorph_projection C p]
  exact (baseHomeomorph C).symm_apply_apply _

def orbitTrivialization (i : ι) :
    Trivialization Circle (projection (X := (circleCore C).TotalSpace)) :=
  let e := ((circleCore C).localTriv i).homeomorphComp (baseHomeomorph C).symm
  { e with
    source_eq := by
      rw [e.source_eq]
      congr 1
      funext p
      exact baseHomeomorph_symm_proj C p
    proj_toFun := by
      intro p hp
      exact (e.proj_toFun p hp).trans (baseHomeomorph_symm_proj C p) }

theorem orbitTrivialization_baseSet (i : ι) :
    (orbitTrivialization C i).baseSet = baseHomeomorph C ⁻¹' C.baseSet i := rfl

theorem orbitTrivialization_cover
    (q : QuotientBase (X := (circleCore C).TotalSpace)) :
    ∃ i, q ∈ (orbitTrivialization C i).baseSet :=
  ⟨C.indexAt (baseHomeomorph C q),C.mem_baseSet_at (baseHomeomorph C q)⟩

theorem orbitTrivialization_equivariant (i : ι) (z : Circle) (p : (circleCore C).TotalSpace) :
    (orbitTrivialization C i (z • p)).2 = z * (orbitTrivialization C i p).2 := by
  change spinCDeterminant (C.transition (C.indexAt p.proj) i p.proj) *
      (z * (show Circle from p.snd)) =
    z * (spinCDeterminant (C.transition (C.indexAt p.proj) i p.proj) *
      (show Circle from p.snd))
  ac_rfl

instance orbitFiberBundle : FiberBundle Circle (Fiber (X := (circleCore C).TotalSpace)) :=
  OrbitPrincipalFiber.fiberBundle (orbitTrivialization C) (orbitTrivialization_cover C)

instance orbitPrincipalBundle :
    Bundle.IsPrincipalBundle (Fiber (X := (circleCore C).TotalSpace)) :=
  OrbitPrincipalFiber.principalBundle (orbitTrivialization C) (orbitTrivialization_cover C)
    (fun i z p _ => orbitTrivialization_equivariant C i z p)

instance orbitCompactSpace [CompactSpace M] :
    CompactSpace (QuotientBase (X := (circleCore C).TotalSpace)) :=
  (baseHomeomorph C).symm.compactSpace

end IndexTheory.Index.Spin4.DeterminantOrbitBase4
#lint- only unusedArguments simpNF checkType synTaut
