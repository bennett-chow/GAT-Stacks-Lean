import IndexTheory.Index.SpinCDeterminantOrbitBase4
import IndexTheory.Index.SpinCCocycleRefinement4
import Mathlib.Tactic.Linter

/-! Actual map between determinant unit bundles under a genuine cover
refinement. Its local formula is proved from the original spin-c cocycle,
before deriving continuity or an integral class identity. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.DeterminantRefinement4
open Bundle Set Topology Filter
open scoped Manifold ContDiff
open DeterminantCircle4 DeterminantOrbitBase4 CocycleRefinement4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι κ : Type*} {C : SpinCCocycle4 I M ι} (R : CoverRefinement C κ)

def unitMap (p : (circleCore R.cocycle).TotalSpace) : (circleCore C).TotalSpace :=
  ⟨p.proj,spinCDeterminant (C.transition (R.toIndex (R.indexAt p.proj))
    (C.indexAt p.proj) p.proj) * (show Circle from p.snd)⟩

theorem unitMap_proj (p : (circleCore R.cocycle).TotalSpace) :
    (unitMap R p).proj = p.proj := rfl

theorem unitMap_equivariant (z : Circle) (p : (circleCore R.cocycle).TotalSpace) :
    unitMap R (z • p) = z • unitMap R p := by
  change (⟨p.proj,_ * (z * (show Circle from p.snd))⟩ : (circleCore C).TotalSpace) =
    ⟨p.proj,z * (_ * (show Circle from p.snd))⟩
  congr 1
  ac_rfl

theorem unitMap_chart (a : κ) (p : (circleCore R.cocycle).TotalSpace)
    (hp : p.proj ∈ R.baseSet a) :
    (circleCore C).localTriv (R.toIndex a) (unitMap R p) =
      (circleCore R.cocycle).localTriv a p := by
  apply Prod.ext
  · rfl
  change spinCDeterminant (C.transition (C.indexAt p.proj) (R.toIndex a) p.proj) *
      (spinCDeterminant (C.transition (R.toIndex (R.indexAt p.proj))
        (C.indexAt p.proj) p.proj) * (show Circle from p.snd)) =
    spinCDeterminant (C.transition (R.toIndex (R.indexAt p.proj)) (R.toIndex a) p.proj) *
      (show Circle from p.snd)
  rw [← mul_assoc,← map_mul,C.transition_comp]
  exact ⟨⟨R.subset_baseSet _ (R.mem_baseSet_at p.proj),C.mem_baseSet_at p.proj⟩,
    R.subset_baseSet a hp⟩

theorem continuous_unitMap : Continuous (unitMap R) := by
  apply continuous_iff_continuousAt.mpr
  intro p₀
  let a := R.indexAt p₀.proj
  have ha : p₀.proj ∈ R.baseSet a := R.mem_baseSet_at _
  have hb : Continuous (fun p : (circleCore R.cocycle).TotalSpace => p.proj) :=
    FiberBundle.continuous_proj Circle (circleCore R.cocycle).Fiber
  apply ((circleCore C).localTriv (R.toIndex a)).continuousAt_of_comp_left
    (f := unitMap R) (x := p₀) hb.continuousAt (R.subset_baseSet a ha)
  have hc := ((circleCore R.cocycle).localTriv a).continuousAt
    (((circleCore R.cocycle).localTriv a).mem_source.mpr ha)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hb.continuousAt.preimage_mem_nhds ((R.isOpen_baseSet a).mem_nhds ha)] with p hp
  exact unitMap_chart R a p hp

end IndexTheory.Index.Spin4.DeterminantRefinement4
#lint- only unusedArguments simpNF checkType synTaut
