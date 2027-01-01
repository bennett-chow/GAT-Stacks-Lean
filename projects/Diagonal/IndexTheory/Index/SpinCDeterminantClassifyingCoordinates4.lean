import IndexTheory.Index.SpinCDeterminantCircle4
import IndexTheory.Index.SpinCDeterminantConnection4
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Tactic.Linter

/-! Actual global equivariant coordinates on the determinant unit bundle,
constructed from a subordinate smooth partition. Compactness makes their
index set finite; the partition identity makes their vector nowhere zero. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.DeterminantClassifyingCoordinates4
open Bundle Set Topology Filter
open scoped Manifold ContDiff
open DeterminantCircle4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)
  (ρ : SmoothPartitionOfUnity ι I M univ) (hρ : ρ.IsSubordinate C.baseSet)

def coordinate (i : ι) (p : (circleCore C).TotalSpace) : ℂ :=
  (ρ i p.proj : ℂ) * (((circleCore C).localTriv i p).2 : Circle).val

theorem coordinate_equivariant (i : ι) (z : Circle) (p : (circleCore C).TotalSpace) :
    coordinate C ρ i (z • p) = (z : ℂ) * coordinate C ρ i p := by
  change (ρ i p.proj : ℂ) * ((spinCDeterminant (C.transition (C.indexAt p.proj) i p.proj) : ℂ) *
    ((z : ℂ) * (p.snd : Circle).val)) =
      (z : ℂ) * ((ρ i p.proj : ℂ) *
        ((spinCDeterminant (C.transition (C.indexAt p.proj) i p.proj) : ℂ) *
          (p.snd : Circle).val))
  ring

include hρ in
theorem continuous_coordinate (i : ι) : Continuous (coordinate C ρ i) := by
  have hb : Continuous (fun p : (circleCore C).TotalSpace => p.proj) :=
    FiberBundle.continuous_proj Circle (circleCore C).Fiber
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.proj ∈ tsupport (ρ i)
  · have ht := ((circleCore C).localTriv i).continuousAt
      (((circleCore C).localTriv i).mem_source.mpr (hρ i hp))
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((ρ i).contMDiff.continuous.continuousAt.comp hb.continuousAt)).mul
      (continuous_subtype_val.continuousAt.comp ht.snd)
  · apply (continuousAt_const : ContinuousAt (fun _ : (circleCore C).TotalSpace => (0 : ℂ)) p).congr_of_eventuallyEq
    have he := (notMem_tsupport_iff_eventuallyEq.mp hp).comp_tendsto hb.continuousAt
    filter_upwards [he] with q hq
    change ρ i q.proj = 0 at hq
    simp only [coordinate, hq, Complex.ofReal_zero, zero_mul]

theorem coordinate_ne_zero (i : ι) (p : (circleCore C).TotalSpace)
    (hi : ρ i p.proj ≠ 0) : coordinate C ρ i p ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hi) (Circle.coe_ne_zero _)

def Active := {i : ι // (Function.support (ρ i)).Nonempty}

instance activeFintype [CompactSpace M] : Fintype (Active ρ) :=
  (ρ.locallyFinite.finite_nonempty_of_compact).fintype

def vector (p : (circleCore C).TotalSpace) : Active ρ → ℂ :=
  fun i => coordinate C ρ i.val p

include hρ in
theorem continuous_vector : Continuous (vector C ρ) :=
  continuous_pi fun i => continuous_coordinate C ρ hρ i.val

theorem vector_ne_zero (p : (circleCore C).TotalSpace) : vector C ρ p ≠ 0 := by
  obtain ⟨i,hi⟩ := ρ.exists_pos_of_mem (mem_univ p.proj)
  let j : Active ρ := ⟨i,p.proj,ne_of_gt hi⟩
  intro hz
  exact coordinate_ne_zero C ρ i p (ne_of_gt hi) (congrFun hz j)

theorem vector_equivariant (z : Circle) (p : (circleCore C).TotalSpace) :
    vector C ρ (z • p) = (z : ℂ) • vector C ρ p := by
  funext i
  exact coordinate_equivariant C ρ i.val z p

end IndexTheory.Index.Spin4.DeterminantClassifyingCoordinates4
#lint- only unusedArguments simpNF checkType synTaut
