/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.ComplexRelativePullbackHomotopy
import Mathlib.Analysis.Convex.Basic

/-! # ComplexConvexScalarPullback
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
namespace IndexTheory.Index.ComplexConvexScalarPullback
open Set Topology DifferentialGeometry.Topology ComplexLocalThomClass
open ComplexRelativePullbackHomotopy
variable {Y : Type} [TopologicalSpace Y]

/-- Explicit straight-line homotopy in the actual complex scalar. -/
def straightHomotopy (a : C(Y, ℂ)) (c : ℂ) :
    a.Homotopy (ContinuousMap.const Y c) where
  toFun p := (1-p.1.val) • a p.2 + p.1.val • c
  continuous_toFun := by fun_prop
  map_zero_left y := by simp
  map_one_left y := by simp

/-- Convexity and exclusion of zero certify every intermediate scalar. -/
theorem straight_ne_zero (a : C(Y, ℂ)) (C : Set ℂ) (hC : Convex ℝ C)
    (hzero : (0 : ℂ) ∉ C) (ha : ∀ y, a y ∈ C) (c : ℂ) (hc : c ∈ C)
    (t : unitInterval) (y : Y) : straightHomotopy a c (t, y) ≠ 0 := by
  have hm : (1-t.val) • a y + t.val • c ∈ C :=
    convex_iff_add_mem.mp hC (ha y) hc (sub_nonneg.mpr t.property.2)
      t.property.1 (sub_add_cancel 1 t.val)
  intro hz
  exact hzero (hz ▸ hm)

/-- A varying scalar taking values in one genuine convex subset of C minus
zero preserves the original normalized relative class over an arbitrary base. -/
theorem normalized_invariant (S : Set Y) (f : C(Y, ℂ)) (hf : MapsTo f S puncturedPlane)
    (a : C(Y, ℂ)) (C : Set ℂ) (hC : Convex ℝ C) (hzero : (0 : ℂ) ∉ C)
    (ha : ∀ y, a y ∈ C) (c : ℂ) (hc : c ∈ C) :
    integralRelativeCohomologyMap 2 (a*f)
      (fun y hy => mul_ne_zero (fun h => hzero (h ▸ ha y)) (hf hy)) normalizedClass =
      integralRelativeCohomologyMap 2 f hf normalizedClass := by
  have hcn : c ≠ 0 := fun h => hzero (h ▸ hc)
  have h := scalar_homotopy S f hf a (ContinuousMap.const Y c)
    (fun y h => hzero (h ▸ ha y)) (fun _ => hcn)
    (straightHomotopy a c) (straight_ne_zero a C hC hzero ha c hc)
  rw [h]
  have he : (ContinuousMap.const Y c)*f =
      (ContinuousMap.ofClass ((scalarEquiv c hcn).restrictScalars ℝ)).comp f := rfl
  have hv := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2 f
    (ContinuousMap.ofClass ((scalarEquiv c hcn).restrictScalars ℝ)) hf
    (scalarEquiv_mapsTo_punctured c hcn)) normalizedClass
  simpa only [he, LinearMap.comp_apply, normalizedClass_invariant_complex_scalar] using hv

end IndexTheory.Index.ComplexConvexScalarPullback
