import IndexTheory.Index.StableOrientationChoice
import DifferentialGeometry.Bundle.Orientation.Transport
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.KernelOrientationCover
open Module Set Topology Bundle
variable {B V ι : Type*} [TopologicalSpace B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (Z : VectorBundleCore ℝ B V ι) {n : ℕ} (hdim : finrank ℝ V = n)
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
local instance : DiscreteTopology (Orientation ℝ V (Fin n)) := ⟨rfl⟩

/-- Actual linear coordinate changes of the given vector-bundle core. -/
def changeEquiv (i j : ι) (x : B) : V ≃L[ℝ] V :=
  (Z.localTriv i).coordChangeL ℝ (Z.localTriv j) x

omit [FiniteDimensional ℝ V] in
theorem change_apply (i j : ι) (x : B) (hx : x ∈ Z.baseSet i ∩ Z.baseSet j) (v : V) :
    changeEquiv Z i j x v = Z.coordChange i j x v :=
  Z.localTriv_coordChange_eq i j hx v

omit [FiniteDimensional ℝ V] in
theorem change_self (i : ι) (x : B) (hx : x ∈ Z.baseSet i) :
    changeEquiv Z i i x = ContinuousLinearEquiv.refl ℝ V := by
  apply ContinuousLinearEquiv.ext
  funext v
  rw [change_apply Z i i x ⟨hx,hx⟩]
  exact Z.coordChange_self i x hx v

omit [FiniteDimensional ℝ V] in
theorem change_comp (i j k : ι) (x : B) (hx : x ∈ Z.baseSet i ∩ Z.baseSet j ∩ Z.baseSet k) :
    (changeEquiv Z i j x).trans (changeEquiv Z j k x) = changeEquiv Z i k x := by
  apply ContinuousLinearEquiv.ext
  funext v
  change changeEquiv Z j k x (changeEquiv Z i j x v) = changeEquiv Z i k x v
  rw [change_apply Z j k x ⟨hx.1.2,hx.2⟩,
    change_apply Z i j x hx.1,change_apply Z i k x ⟨hx.1.1,hx.2⟩]
  exact Z.coordChange_comp i j k x hx v

omit [FiniteDimensional ℝ V] in
theorem continuousOn_change (i j : ι) :
    ContinuousOn (fun x => (changeEquiv Z i j x).toContinuousLinearMap)
      (Z.baseSet i ∩ Z.baseSet j) := by
  refine (Z.continuousOn_coordChange i j).congr ?_
  intro x hx
  apply ContinuousLinearMap.ext
  intro v
  exact change_apply Z i j x hx v

/-- The genuine orientation covering core is built from the actual linear
transition maps. Continuity follows from determinant-sign continuity and
requires no preexisting compatible orientation. -/
def core : FiberBundleCore ι B (Orientation ℝ V (Fin n)) where
  baseSet := Z.baseSet
  isOpen_baseSet := Z.isOpen_baseSet
  indexAt := Z.indexAt
  mem_baseSet_at := Z.mem_baseSet_at
  coordChange i j x := Orientation.map (Fin n) (changeEquiv Z i j x).toLinearEquiv
  coordChange_self i x hx o := by
    rw [change_self Z i x hx]
    exact congrArg (fun e => e o) (Orientation.map_refl (R := ℝ) (M := V) (ι := Fin n))
  continuousOn_coordChange i j :=
    DifferentialGeometry.VectorBundle.continuousOn_orientation_transport hdim
      (changeEquiv Z i j) (continuousOn_change Z i j)
  coordChange_comp i j k x hx o := by
    change ((Orientation.map (Fin n) (changeEquiv Z i j x).toLinearEquiv).trans
      (Orientation.map (Fin n) (changeEquiv Z j k x).toLinearEquiv)) o = _
    rw [StableOrientationChoice.orientation_map_trans]
    have he := congrArg ContinuousLinearEquiv.toLinearEquiv (change_comp Z i j k x hx)
    change Orientation.map (Fin n)
      ((changeEquiv Z i j x).trans (changeEquiv Z j k x)).toLinearEquiv o = _
    rw [he]

/-- The projection of the constructed orientation core is an actual
covering map. The fiber is the discrete space of determinant-form rays. -/
theorem isCoveringMap : IsCoveringMap (core Z hdim).proj :=
  FiberBundle.isCoveringMap

include hdim in
/-- Actual rays form two sheets, including zero-dimensional kernels. This
statement does not require a basis representing every orientation. -/
theorem two_sheets (o : Orientation ℝ V (Fin n)) :
    o ≠ -o ∧ ∀ p : Orientation ℝ V (Fin n), p = o ∨ p = -o := by
  refine ⟨Module.Ray.ne_neg_self o,?_⟩
  intro p
  exact Orientation.eq_or_eq_neg p o (by simpa using hdim.symm)

/-- Once a continuous initial section of this ACTUAL orientation cover is
supplied, genuine interval homotopy lifting produces a unique continuous
lift, with its original initial value and projection equations retained. -/
theorem lift_from_initial {A : Type*} [TopologicalSpace A]
    (H : C(unitInterval × A, B))
    (f : C(A, (core Z hdim).TotalSpace))
    (hf : ∀ a, H (0,a) = (core Z hdim).proj (f a)) :
    ∃ L : C(unitInterval × A, (core Z hdim).TotalSpace),
      (core Z hdim).proj ∘ L = H ∧
      (∀ a, L (0,a) = f a) ∧
      ∀ L' : C(unitInterval × A, (core Z hdim).TotalSpace),
        (core Z hdim).proj ∘ L' = H →
        (∀ a, L' (0,a) = f a) → L' = L := by
  let cov := isCoveringMap Z hdim
  refine ⟨cov.liftHomotopy H f hf,cov.liftHomotopy_lifts H f hf,
    cov.liftHomotopy_zero H f hf,?_⟩
  intro L' hp h0
  exact (cov.eq_liftHomotopy_iff' hf L').mpr ⟨hp,h0⟩
end IndexTheory.Index.KernelOrientationCover
#lint- only unusedArguments simpNF synTaut
