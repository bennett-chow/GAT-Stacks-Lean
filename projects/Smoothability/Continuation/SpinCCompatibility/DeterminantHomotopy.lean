import Continuation.SpinCCompatibility.DeterminantCompatibility
import Mathlib.Topology.Homotopy.Basic
import Continuation.SpinCCompatibility.Donor.DeterminantPair4

/-! # A genuine fiberwise zero-to-unit homotopy in the actual determinant bundle -/
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
open IndexTheory.Index IndexTheory.Index.Spin4
namespace Smoothability.SpinSpinCCompatibility
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Joint continuity of the literal base/scalar map into the actual determinant bundle. -/
theorem continuous_determinant_mk {X : Type*} [TopologicalSpace X]
    (b : X → M) (z : X → ℂ) (hb : Continuous b) (hz : Continuous z) :
    Continuous (fun x =>
      (⟨b x, z x⟩ : TotalSpace ℂ (spinCCocycle c).determinantCore.Fiber)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hb.continuousAt, ?_⟩
  have he (y : X) :
      ((trivializationAt ℂ (spinCCocycle c).determinantCore.Fiber (b x))
        (⟨b y, z y⟩ : TotalSpace ℂ (spinCCocycle c).determinantCore.Fiber)).2 = z y := by
    change (spinCDeterminant ((spinCCocycle c).transition _ _ _) : ℂ) * z y = z y
    rw [spinCCocycle_determinant]
    simp
  exact hz.continuousAt.congr_of_eventuallyEq (Eventually.of_forall he)

/-- The scalar coordinate is continuous on the actual determinant total space. -/
theorem continuous_determinant_scalar :
    Continuous (fun p : TotalSpace ℂ (spinCCocycle c).determinantCore.Fiber =>
      (id (α := ℂ) p.snd)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := (spinCCocycle c).determinantCore.localTriv p.proj
  have hp : p ∈ e.source := by
    exact (e.mem_source).mpr (c.mem_cover p.proj)
  have he (q : TotalSpace ℂ (spinCCocycle c).determinantCore.Fiber) :
      (e q).2 = (id (α := ℂ) q.snd) := by
    change (spinCDeterminant ((spinCCocycle c).transition _ _ _) : ℂ) *
      (id (α := ℂ) q.snd) = _
    rw [spinCCocycle_determinant]
    simp
  exact (e.continuousAt hp).snd.congr_of_eventuallyEq
    (Eventually.of_forall fun q => (he q).symm)

/-- A global trivialization of the actual determinant total space, preserving base and scalar. -/
def determinantTotalHomeomorph :
    TotalSpace ℂ (spinCCocycle c).determinantCore.Fiber ≃ₜ M × ℂ where
  toFun p := (p.proj, p.snd)
  invFun q := ⟨q.1, q.2⟩
  left_inv p := by cases p; rfl
  right_inv _ := rfl
  continuous_toFun := (FiberBundle.continuous_proj ℂ _).prodMk
    (continuous_determinant_scalar c)
  continuous_invFun := continuous_determinant_mk c Prod.fst Prod.snd
    continuous_fst continuous_snd

/-- The trivialization retains the original base projection literally. -/
theorem determinantTotalHomeomorph_proj
    (p : TotalSpace ℂ (spinCCocycle c).determinantCore.Fiber) :
    (determinantTotalHomeomorph c p).1 = p.proj := rfl

/-- The genuine global unit as a continuous map into the actual determinant total space. -/
def determinantUnitSection : C(M, TotalSpace ℂ (spinCCocycle c).determinantCore.Fiber) :=
  ⟨fun x => ⟨x, (1 : ℂ)⟩,
    continuous_determinant_mk c id (fun _ => 1) continuous_id continuous_const⟩

/-- The unit never meets the zero vector in any actual fiber. -/
theorem determinantUnitSection_ne_zero (x : M) : (determinantUnitSection c x).2 ≠ 0 := by
  change (1 : ℂ) ≠ 0
  exact one_ne_zero

/-- Scalar multiplication by the interval parameter gives a jointly continuous
fiberwise homotopy. -/
def determinantZeroUnitHomotopy :
    (DeterminantIntegralClass4.zeroSection (spinCCocycle c)).Homotopy
      (determinantUnitSection c) where
  toFun p := ⟨p.2, ((p.1 : ℝ) : ℂ)⟩
  continuous_toFun := continuous_determinant_mk c Prod.snd
    (fun p : unitInterval × M => ((p.1 : ℝ) : ℂ)) continuous_snd
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))
  map_zero_left _ := rfl
  map_one_left _ := rfl

/-- The homotopy remains in the fiber over the original base point. -/
theorem determinantZeroUnitHomotopy_proj (t : unitInterval) (x : M) :
    (determinantZeroUnitHomotopy c (t, x)).proj = x := rfl

/-- The genuine unit factors continuously through the original punctured determinant space. -/
def determinantPuncturedUnit :
    C(M, ↥(DeterminantIntegralClass4.puncturedDeterminant (spinCCocycle c))) :=
  ⟨fun x => ⟨determinantUnitSection c x, determinantUnitSection_ne_zero c x⟩,
    (determinantUnitSection c).continuous.subtype_mk _⟩

/-- The factorization uses the canonical subtype inclusion, on the literal actual total space. -/
theorem determinantPuncturedUnit_coe (x : M) :
    (determinantPuncturedUnit c x).val = determinantUnitSection c x := rfl

end Smoothability.SpinSpinCCompatibility
