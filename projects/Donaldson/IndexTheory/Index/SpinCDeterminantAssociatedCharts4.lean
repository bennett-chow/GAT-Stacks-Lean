import IndexTheory.Index.SpinCDeterminantAssociatedFiber4
import Mathlib.Tactic.Linter

/-! Actual associated-line charts agree with the original determinant-line
charts. This fixes the weight minus one convention before defining c1. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.DeterminantAssociatedCharts4
open Bundle Set Topology
open scoped Manifold ContDiff
open DeterminantCircle4 DeterminantOrbitBase4 DeterminantAssociatedFiber4
open OrbitPrincipalFiber OrbitAssociatedLine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

def principalChart (i : ι) :
    Trivialization Circle (π Circle (Fiber (X := (circleCore C).TotalSpace))) :=
  bundleTrivialization (orbitTrivialization C i)

instance principalChart_mem (i : ι) : MemTrivializationAtlas (principalChart C i) :=
  ⟨⟨i,rfl⟩⟩

def lineChart (i : ι) :
    Trivialization ℂ (π ℂ (Line (X := (circleCore C).TotalSpace) (-1))) :=
  OrbitAssociatedLine.trivialization (-1) (principalChart C i)

theorem lineChart_baseSet (i : ι) :
    (lineChart C i).baseSet = baseHomeomorph C ⁻¹' C.baseSet i := rfl

theorem fiber_point_base (q : QuotientBase (X := (circleCore C).TotalSpace))
    (p : Fiber q) : p.val.proj = baseHomeomorph C q :=
  (baseHomeomorph_projection C p.val).symm.trans (congrArg (baseHomeomorph C) p.property)

def totalMap (a : TotalSpace ℂ (Line (X := (circleCore C).TotalSpace) (-1))) :
    C.determinantCore.TotalSpace :=
  ⟨baseHomeomorph C a.proj,fiberEquiv C a.proj a.snd⟩

theorem totalMap_proj (a : TotalSpace ℂ (Line (X := (circleCore C).TotalSpace) (-1))) :
    (totalMap C a).proj = baseHomeomorph C a.proj := rfl

theorem principalSection_unit_coordinate (i : ι)
    (q : QuotientBase (X := (circleCore C).TotalSpace))
    (hq : baseHomeomorph C q ∈ C.baseSet i) :
    ((circleCore C).localTriv i ((principalChart C i).principalSection q).val).2 = 1 := by
  have h := (principalChart C i).principalSection_apply hq
  exact congrArg Prod.snd h

theorem totalMap_chart (i : ι)
    (a : TotalSpace ℂ (Line (X := (circleCore C).TotalSpace) (-1)))
    (ha : baseHomeomorph C a.proj ∈ C.baseSet i) :
    C.determinantCore.localTriv i (totalMap C a) =
      (baseHomeomorph C a.proj,(lineChart C i a).2) := by
  apply Prod.ext
  · rfl
  let p := (principalChart C i).principalSection a.proj
  have hp := fiber_point_base C a.proj p
  have hu := congrArg (fun z : Circle => (z : ℂ))
    (principalSection_unit_coordinate C i a.proj ha)
  change (spinCDeterminant (C.transition (C.indexAt p.val.proj) i p.val.proj) : ℂ) *
    (p.val.snd : Circle).val = 1 at hu
  rw [hp] at hu
  change (spinCDeterminant (C.transition (C.indexAt (baseHomeomorph C a.proj)) i
    (baseHomeomorph C a.proj)) : ℂ) * (show ℂ from fiberEquiv C a.proj a.snd) = a.snd p
  rw [fiberEquiv_apply C a.proj p a.snd]
  calc
    _ = a.snd p *
        ((spinCDeterminant (C.transition (C.indexAt (baseHomeomorph C a.proj)) i
          (baseHomeomorph C a.proj)) : ℂ) * (p.val.snd : Circle).val) := by ring
    _ = a.snd p := by rw [hu,mul_one]

end IndexTheory.Index.Spin4.DeterminantAssociatedCharts4
#lint- only unusedArguments simpNF checkType synTaut
