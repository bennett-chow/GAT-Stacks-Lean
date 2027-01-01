import Continuation.SpinCCompatibility.Donor.SpinCBundleCore4
import Continuation.DeterminantThom.Bundle.Principal.Topology
/-! The actual unit-circle cocycle of the original determinant line.
The transition is the weight-two determinant character of the SAME spin-c
cocycle. No line realization or integral Chern-class identity is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.DeterminantCircle4
open Bundle Set Topology
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

theorem continuousOn_determinantCircle (i j : ι) :
    ContinuousOn (fun x => spinCDeterminant (C.transition i j x))
      (C.baseSet i ∩ C.baseSet j) := by
  exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    (C.contMDiffOn_determinant i j).continuousOn

def circleCore : FiberBundleCore ι M Circle where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coordChange i j x z := spinCDeterminant (C.transition i j x) * z
  coordChange_self i x hx z := by rw [C.transition_self i x hx, map_one, one_mul]
  continuousOn_coordChange i j := by
    have hc : ContinuousOn (fun p : M × Circle =>
        spinCDeterminant (C.transition i j p.1))
        ((C.baseSet i ∩ C.baseSet j) ×ˢ univ) :=
      (continuousOn_determinantCircle C i j).comp continuousOn_fst
        (fun _ hx => hx.1)
    exact hc.mul continuousOn_snd
  coordChange_comp i j k x hx z := by
    rw [← mul_assoc, ← map_mul, C.transition_comp i j k x hx]

instance fiberTorsor (x : M) : Torsor Circle ((circleCore C).Fiber x) :=
  inferInstanceAs (Torsor Circle Circle)

instance principalBundle : Bundle.IsPrincipalBundle (circleCore C).Fiber where
  trivialization_smul' e he x hx z p := by
    obtain ⟨i, rfl⟩ := he.out
    change spinCDeterminant (C.transition (C.indexAt x) i x) * (z*(show Circle from p)) =
      z * (spinCDeterminant (C.transition (C.indexAt x) i x) * (show Circle from p))
    ac_rfl

instance totalMulAction : MulAction Circle (circleCore C).TotalSpace where
  smul z p := ⟨p.proj, z * (show Circle from p.snd)⟩
  one_smul p := congrArg (fun a : Circle => (⟨p.proj, a⟩ : (circleCore C).TotalSpace))
    (one_mul (show Circle from p.snd))
  mul_smul z w p := congrArg (fun a : Circle => (⟨p.proj, a⟩ : (circleCore C).TotalSpace))
    (mul_assoc z w (show Circle from p.snd))

theorem smul_apply (z : Circle) (p : (circleCore C).TotalSpace) :
    z • p = ⟨p.proj, z * (show Circle from p.snd)⟩ := rfl

instance continuousSMul : ContinuousSMul Circle (circleCore C).TotalSpace where
  continuous_smul := Bundle.IsPrincipalBundle.continuous_totalSpace_smul

instance isCancelSMul : IsCancelSMul Circle (circleCore C).TotalSpace where
  right_cancel' z w p h := by
    have hh : z * (show Circle from p.snd) = w * (show Circle from p.snd) :=
      congrArg (fun q => (show Circle from q.snd)) h
    exact mul_right_cancel hh
  left_cancel' z p q h := by
    have hb : p.proj = q.proj := congrArg (fun t => t.proj) h
    cases p with
    | mk x p =>
      cases q with
      | mk y q =>
        dsimp at hb
        subst y
        have hh : z*(show Circle from p) = z*(show Circle from q) :=
          congrArg (fun t => (show Circle from t.snd)) h
        exact congrArg (fun a : Circle => (⟨x, a⟩ : (circleCore C).TotalSpace)) (mul_left_cancel hh)

/-- Same base point and same complex number in the original determinant line. -/
def toDeterminant (p : (circleCore C).TotalSpace) : C.determinantCore.TotalSpace :=
  ⟨p.proj, (p.snd : Circle).val⟩

theorem toDeterminant_proj (p : (circleCore C).TotalSpace) :
    (toDeterminant C p).proj = p.proj := rfl

theorem toDeterminant_unit (p : (circleCore C).TotalSpace) :
    ‖(show ℂ from (toDeterminant C p).snd)‖ = 1 := (p.snd : Circle).norm_coe

theorem toDeterminant_trivialization (i : ι) (p : (circleCore C).TotalSpace) :
    C.determinantCore.localTriv i (toDeterminant C p) =
      (p.proj, ((circleCore C).localTriv i p).2.val) := by
  change (p.proj, (spinCDeterminant (C.transition (C.indexAt p.proj) i p.proj) : ℂ) *
    (p.snd : Circle).val) = _
  rfl

end IndexTheory.Index.Spin4.DeterminantCircle4
