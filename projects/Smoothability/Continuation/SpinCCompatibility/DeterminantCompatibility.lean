import Continuation.SpinCCompatibility.TangentFormsDescent
import Continuation.SpinCCompatibility.Donor.DeterminantConnection4
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! # The actual induced determinant line has a flat smooth connection -/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
open IndexTheory.Index IndexTheory.Index.Spin4

namespace Smoothability.SpinSpinCCompatibility
local notation "V" => EuclideanSpace ℝ (Fin 4)

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

local instance DeterminantCompatibility_local_1
    (x : M) : IsTopologicalAddGroup ((spinCCocycle c).determinantCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup ℂ)
local instance DeterminantCompatibility_local_2
    (x : M) : ContinuousSMul ℝ ((spinCCocycle c).determinantCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ ℂ)

/-- All genuine determinant charts agree, because the induced character is one. -/
theorem determinantCoordinates_eq (a : M)
    (f : ∀ x, (spinCCocycle c).determinantCore.Fiber x) (y : M) :
    coreChartCoordinates (spinCCocycle c).determinantRealCore a f y =
      (id (α := ℂ) (f y)) := by
  change (spinCDeterminant ((spinCCocycle c).transition _ _ _) : ℂ) *
    (id (α := ℂ) (f y)) = (id (α := ℂ) (f y))
  rw [spinCCocycle_determinant]
  simp

/-- The actual determinant connection is ordinary differentiation in its genuine global unit. -/
theorem determinantCovariantDerivative_eq
    (f : ∀ x, (spinCCocycle c).determinantCore.Fiber x) (x : M) (X : TangentSpace I x) :
    (id (α := ℂ) ((spinCConnectionForms c).determinantCovariantDerivative f x X)) =
      mvfderiv I (fun y => (id (α := ℂ) (f y))) x X := by
  change mvfderiv I (coreChartCoordinates (spinCCocycle c).determinantRealCore x f) x X +
    (spinCConnectionForms c).determinantOperatorForm x x X (f x) = _
  have hc : coreChartCoordinates (spinCCocycle c).determinantRealCore x f =
      (fun y => (id (α := ℂ) (f y))) := funext (determinantCoordinates_eq c x f)
  rw [hc]
  change _ + (0 : ℂ) * (id (α := ℂ) (f x)) = _
  rw [zero_mul]
  exact add_zero _

/-- Smoothness in the actual determinant bundle is precisely smoothness of its scalar coordinate. -/
theorem determinantSection_contMDiff_iff
    (f : ∀ x, (spinCCocycle c).determinantCore.Fiber x) :
    ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞
      (fun y => (⟨y, f y⟩ : TotalSpace ℂ (spinCCocycle c).determinantCore.Fiber)) ↔
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (id (α := ℂ) (f y))) := by
  constructor <;> intro h x
  · let e := (spinCCocycle c).determinantRealCore.localTriv x
    let : MemTrivializationAtlas e := ⟨⟨x, rfl⟩⟩
    have hx : x ∈ e.baseSet := c.mem_cover x
    have hc := (e.contMDiffAt_section_iff hx).mp (h x)
    exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun y => (determinantCoordinates_eq c x f y).symm)
  · let e := (spinCCocycle c).determinantRealCore.localTriv x
    let : MemTrivializationAtlas e := ⟨⟨x, rfl⟩⟩
    have hx : x ∈ e.baseSet := c.mem_cover x
    apply (e.contMDiffAt_section_iff hx).mpr
    exact (h x).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun y => determinantCoordinates_eq c x f y)

/-- The actual determinant bundle has a smooth nowhere-zero parallel unit. -/
theorem determinant_unit_parallel (x : M) :
    (spinCConnectionForms c).determinantCovariantDerivative (fun _ => (1 : ℂ)) x = 0 := by
  ext X
  have h := determinantCovariantDerivative_eq c (fun _ => (1 : ℂ)) x X
  change (id (α := ℂ) ((spinCConnectionForms c).determinantCovariantDerivative
    (fun _ => (1 : ℂ)) x X)) = 0
  simpa only [id_eq, mvfderiv_const, zero_apply] using h

/-- Smoothness of the genuine parallel unit, without a global determinant square root. -/
theorem determinant_unit_smooth :
    ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞
      (fun y => (⟨y, (1 : ℂ)⟩ : TotalSpace ℂ (spinCCocycle c).determinantCore.Fiber)) :=
  (determinantSection_contMDiff_iff c _).mpr contMDiff_const

end Smoothability.SpinSpinCCompatibility
