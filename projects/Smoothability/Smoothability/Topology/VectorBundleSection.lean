/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic

/-! # Scalar multiplication of continuous sections in the original bundle topology -/

public section

open Bundle Filter
open scoped Topology

namespace Smoothability

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  {X : Type*} [TopologicalSpace X] {b : X → B}
  {f : X → 𝕜} {v w : ∀ x, E (b x)} {s : Set X} {x : X}

/-- Scalar multiplication of bundle-valued maps is continuous within a set. -/
theorem continuousWithinAt_smul_bundle (hf : ContinuousWithinAt f s x)
    (hv : ContinuousWithinAt (fun y => TotalSpace.mk' F (b y) (v y)) s x) :
    ContinuousWithinAt (fun y => TotalSpace.mk' F (b y) (f y • v y)) s x := by
  rw [FiberBundle.continuousWithinAt_totalSpace F _] at hv ⊢
  let e := trivializationAt F E (b x)
  refine ⟨hv.1, (hf.smul hv.2).congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [hv.1 (e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F E (b x)))] with y hy
    exact (e.linear 𝕜 hy).map_smul (f y) (v y)
  · exact (e.linear 𝕜 (mem_baseSet_trivializationAt F E (b x))).map_smul (f x) (v x)

/-- Scalar multiplication of bundle-valued maps is continuous at a point. -/
theorem continuousAt_smul_bundle (hf : ContinuousAt f x)
    (hv : ContinuousAt (fun y => TotalSpace.mk' F (b y) (v y)) x) :
    ContinuousAt (fun y => TotalSpace.mk' F (b y) (f y • v y)) x := by
  rw [← continuousWithinAt_univ] at hf hv ⊢
  exact continuousWithinAt_smul_bundle hf hv

/-- Scalar multiplication of bundle-valued maps is continuous on a set. -/
theorem continuousOn_smul_bundle (hf : ContinuousOn f s)
    (hv : ContinuousOn (fun y => TotalSpace.mk' F (b y) (v y)) s) :
    ContinuousOn (fun y => TotalSpace.mk' F (b y) (f y • v y)) s :=
  fun x hx => continuousWithinAt_smul_bundle (hf x hx) (hv x hx)

/-- Scalar multiplication of bundle-valued maps is continuous. -/
theorem continuous_smul_bundle (hf : Continuous f)
    (hv : Continuous (fun y => TotalSpace.mk' F (b y) (v y))) :
    Continuous (fun y => TotalSpace.mk' F (b y) (f y • v y)) :=
  continuous_iff_continuousAt.mpr fun _ => continuousAt_smul_bundle hf.continuousAt hv.continuousAt

include 𝕜 in
/-- Addition of bundle-valued maps over the same base map is continuous within a set. -/
theorem continuousWithinAt_add_bundle
    (hv : ContinuousWithinAt (fun y => TotalSpace.mk' F (b y) (v y)) s x)
    (hw : ContinuousWithinAt (fun y => TotalSpace.mk' F (b y) (w y)) s x) :
    ContinuousWithinAt (fun y => TotalSpace.mk' F (b y) (v y + w y)) s x := by
  rw [FiberBundle.continuousWithinAt_totalSpace F _] at hv hw ⊢
  let e := trivializationAt F E (b x)
  refine ⟨hv.1, (hv.2.add hw.2).congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [hv.1 (e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F E (b x)))] with y hy
    exact (e.linear 𝕜 hy).map_add (v y) (w y)
  · exact (e.linear 𝕜 (mem_baseSet_trivializationAt F E (b x))).map_add (v x) (w x)

include 𝕜 in
/-- Addition of bundle-valued maps over the same base map is continuous at a point. -/
theorem continuousAt_add_bundle
    (hv : ContinuousAt (fun y => TotalSpace.mk' F (b y) (v y)) x)
    (hw : ContinuousAt (fun y => TotalSpace.mk' F (b y) (w y)) x) :
    ContinuousAt (fun y => TotalSpace.mk' F (b y) (v y + w y)) x := by
  rw [← continuousWithinAt_univ] at hv hw ⊢
  exact continuousWithinAt_add_bundle (𝕜 := 𝕜) hv hw

include 𝕜 in
/-- Addition of bundle-valued maps over the same base map is continuous on a set. -/
theorem continuousOn_add_bundle
    (hv : ContinuousOn (fun y => TotalSpace.mk' F (b y) (v y)) s)
    (hw : ContinuousOn (fun y => TotalSpace.mk' F (b y) (w y)) s) :
    ContinuousOn (fun y => TotalSpace.mk' F (b y) (v y + w y)) s :=
  fun x hx => continuousWithinAt_add_bundle (𝕜 := 𝕜) (hv x hx) (hw x hx)

include 𝕜 in
/-- Addition of bundle-valued maps over the same base map is continuous. -/
theorem continuous_add_bundle
    (hv : Continuous (fun y => TotalSpace.mk' F (b y) (v y)))
    (hw : Continuous (fun y => TotalSpace.mk' F (b y) (w y))) :
    Continuous (fun y => TotalSpace.mk' F (b y) (v y + w y)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    continuousAt_add_bundle (𝕜 := 𝕜) hv.continuousAt hw.continuousAt

variable {f : B → 𝕜} {v : ∀ x, E x} {s : Set B} {x : B}

/-- Scalar multiplication preserves continuity within a set for sections
in their original topology. -/
theorem continuousWithinAt_smul_section (hf : ContinuousWithinAt f s x)
    (hv : ContinuousWithinAt (fun y => TotalSpace.mk' F y (v y)) s x) :
    ContinuousWithinAt (fun y => TotalSpace.mk' F y (f y • v y)) s x :=
  continuousWithinAt_smul_bundle hf hv

/-- Scalar multiplication preserves continuity at a point for sections. -/
theorem continuousAt_smul_section (hf : ContinuousAt f x)
    (hv : ContinuousAt (fun y => TotalSpace.mk' F y (v y)) x) :
    ContinuousAt (fun y => TotalSpace.mk' F y (f y • v y)) x := by
  rw [← continuousWithinAt_univ] at hf hv ⊢
  exact continuousWithinAt_smul_section hf hv

/-- Scalar multiplication preserves continuity on an arbitrary set for sections. -/
theorem continuousOn_smul_section (hf : ContinuousOn f s)
    (hv : ContinuousOn (fun y => TotalSpace.mk' F y (v y)) s) :
    ContinuousOn (fun y => TotalSpace.mk' F y (f y • v y)) s :=
  fun x hx => continuousWithinAt_smul_section (hf x hx) (hv x hx)

/-- Scalar multiplication preserves global continuity for sections. -/
theorem continuous_smul_section (hf : Continuous f)
    (hv : Continuous (fun y => TotalSpace.mk' F y (v y))) :
    Continuous (fun y => TotalSpace.mk' F y (f y • v y)) :=
  continuous_iff_continuousAt.mpr fun _ => continuousAt_smul_section hf.continuousAt hv.continuousAt

end Smoothability
