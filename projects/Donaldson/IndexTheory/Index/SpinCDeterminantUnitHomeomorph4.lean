import IndexTheory.Index.SpinCDeterminantCircle4
import Mathlib.Tactic.Linter

/-! Identify the constructed determinant circle bundle with the literal
unit-norm subset of the original determinant line, with its subspace topology. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.DeterminantUnitHomeomorph4
open Bundle Set Topology
open scoped Manifold ContDiff
open DeterminantCircle4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

theorem continuous_toDeterminant : Continuous (toDeterminant C) := by
  apply continuous_iff_continuousAt.mpr
  intro p₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(FiberBundle.continuous_proj Circle (circleCore C).Fiber).continuousAt,?_⟩
  let i := C.indexAt p₀.proj
  have hc : ContinuousAt (fun p : (circleCore C).TotalSpace =>
      ((circleCore C).localTriv i p).2) p₀ :=
    ((circleCore C).localTriv i).continuousAt
      (((circleCore C).localTriv i).mem_source.mpr (C.mem_baseSet_at p₀.proj)) |>.snd
  change ContinuousAt (fun p : (circleCore C).TotalSpace =>
    (C.determinantCore.localTriv i (toDeterminant C p)).2) p₀
  simp only [toDeterminant_trivialization]
  exact continuous_subtype_val.continuousAt.comp hc

abbrev UnitDeterminant :=
  {p : C.determinantCore.TotalSpace // ‖(show ℂ from p.snd)‖ = 1}

def toUnit (p : (circleCore C).TotalSpace) : UnitDeterminant C :=
  ⟨toDeterminant C p,toDeterminant_unit C p⟩

def fromUnit (p : UnitDeterminant C) : (circleCore C).TotalSpace :=
  ⟨p.val.proj,⟨(show ℂ from p.val.snd),by
    change (show ℂ from p.val.snd) ∈ Metric.sphere (0 : ℂ) 1
    exact mem_sphere_zero_iff_norm.mpr p.property⟩⟩

theorem fromUnit_toUnit (p : (circleCore C).TotalSpace) :
    fromUnit C (toUnit C p) = p := by
  cases p
  rfl

theorem toUnit_fromUnit (p : UnitDeterminant C) :
    toUnit C (fromUnit C p) = p := by
  apply Subtype.ext
  rfl

theorem continuous_fromUnit : Continuous (fromUnit C) := by
  apply continuous_iff_continuousAt.mpr
  intro p₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨((FiberBundle.continuous_proj ℂ C.determinantCore.Fiber).comp
    continuous_subtype_val).continuousAt,?_⟩
  let i := C.indexAt p₀.val.proj
  have hc : ContinuousAt (fun p : UnitDeterminant C =>
      (C.determinantCore.localTriv i p.val).2) p₀ :=
    (((C.determinantCore.localTriv i).continuousAt
      ((C.determinantCore.localTriv i).mem_source.mpr
        (C.mem_baseSet_at p₀.val.proj))).comp continuous_subtype_val.continuousAt).snd
  change ContinuousAt (fun p : UnitDeterminant C =>
    ((circleCore C).localTriv i (fromUnit C p)).2) p₀
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  exact hc

/-- An actual homeomorphism onto the original determinant line's unit subset. -/
def unitHomeomorph : (circleCore C).TotalSpace ≃ₜ UnitDeterminant C where
  toFun := toUnit C
  invFun := fromUnit C
  left_inv := fromUnit_toUnit C
  right_inv := toUnit_fromUnit C
  continuous_toFun := (continuous_toDeterminant C).subtype_mk _
  continuous_invFun := continuous_fromUnit C

theorem unitHomeomorph_proj (p : (circleCore C).TotalSpace) :
    (unitHomeomorph C p).val.proj = p.proj := rfl

theorem unitHomeomorph_complex_value (p : (circleCore C).TotalSpace) :
    (show ℂ from (unitHomeomorph C p).val.snd) = (p.snd : Circle).val := rfl

end IndexTheory.Index.Spin4.DeterminantUnitHomeomorph4
#lint- only unusedArguments simpNF checkType synTaut
