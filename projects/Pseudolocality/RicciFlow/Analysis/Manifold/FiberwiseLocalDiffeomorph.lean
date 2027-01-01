/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.SmoothLocalInverse
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Local invertibility of a map that retains its base coordinate -/
set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Manifold
variable {E F H G G' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace G']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {K : ModelWithCorners ℝ F G'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace P] [ChartedSpace G' P]

/-- A map retaining the first coordinate has invertible full differential
whenever its fiber differential is invertible. -/
theorem isInvertible_mfderiv_prodMk_fst {f : M × N → P} {p : M × N}
    (hf : MDifferentiableAt (I.prod J) K f p)
    (hfiber : (mfderiv J K (fun z => f (p.1, z)) p.2).IsInvertible) :
    (mfderiv (I.prod J) (I.prod K) (fun z => (z.1, f z)) p).IsInvertible := by
  let L : (E × F) →L[ℝ] (E × F) := mfderiv (I.prod J) (I.prod K) (fun z => (z.1, f z)) p
  obtain ⟨e, he⟩ := hfiber
  have hbinj : Function.Injective (mfderiv J K (fun z => f (p.1, z)) p.2) := by
    rw [← he]
    exact e.injective
  have hinj : Function.Injective L := by
    intro v w hvw
    change mfderiv (I.prod J) (I.prod K) (fun z => (z.1, f z)) p v =
      mfderiv (I.prod J) (I.prod K) (fun z => (z.1, f z)) p w at hvw
    rw [mfderiv_prodMk mdifferentiableAt_fst hf, mfderiv_fst] at hvw
    have hfst := congrArg Prod.fst hvw
    change v.1 = w.1 at hfst
    have hsnd := congrArg Prod.snd hvw
    change mfderiv (I.prod J) K f p v = mfderiv (I.prod J) K f p w at hsnd
    have hv := mfderiv_prod_eq_add_apply
      (v := (show TangentSpace (I.prod J) p from v)) hf
    have hw := mfderiv_prod_eq_add_apply
      (v := (show TangentSpace (I.prod J) p from w)) hf
    rw [hv, hw, hfst] at hsnd
    exact Prod.ext hfst (hbinj (add_left_cancel hsnd))
  have hsurj : Function.Surjective L := LinearMap.surjective_of_injective hinj
  let D : (E × F) ≃L[ℝ] (E × F) :=
    ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsurj)
  change L.IsInvertible
  exact ⟨D, rfl⟩

variable [IsManifold I ∞ M] [IsManifold J ∞ N] [IsManifold K ∞ P]

/-- Smooth fiberwise invertibility gives local invertibility of the actual
base-retaining map on an open set. The inverse varies smoothly with the base. -/
theorem isLocalDiffeomorphOn_prodMk_fst [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    {f : M × N → P} {U : Set (M × N)} (hU : IsOpen U)
    (hf : ContMDiffOn (I.prod J) K ∞ f U)
    (hfiber : ∀ p ∈ U, (mfderiv J K (fun z => f (p.1, z)) p.2).IsInvertible) :
    IsLocalDiffeomorphOn (I.prod J) (I.prod K) ∞ (fun z => (z.1, f z)) U := by
  have hG : ContMDiffOn (I.prod J) (I.prod K) ∞ (fun z => (z.1, f z)) U :=
    contMDiff_fst.contMDiffOn.prodMk hf
  apply DifferentialGeometry.Coordinates.contMDiffOn_isLocalDiffeomorphOn_infty hU hG
  intro p hp
  have hfp := (hf.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  exact ((hG.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt
    (by simp)).isInvertible_mfderiv_iff.mp (isInvertible_mfderiv_prodMk_fst hfp (hfiber p hp))

/-- Pointwise fiber invertibility suffices for a smooth local inverse that
retains the base coordinate. -/
theorem isLocalDiffeomorphAt_prodMk_fst [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    {f : M × N → P} {U : Set (M × N)} (hU : IsOpen U)
    (hf : ContMDiffOn (I.prod J) K ∞ f U) {p : M × N} (hp : p ∈ U)
    (hfiber : (mfderiv J K (fun z => f (p.1, z)) p.2).IsInvertible) :
    IsLocalDiffeomorphAt (I.prod J) (I.prod K) ∞ (fun z => (z.1, f z)) p := by
  exact isLocalDiffeomorphAt_of_smooth_on_open hU
    (contMDiff_fst.contMDiffOn.prodMk hf) hp
    (isInvertible_mfderiv_prodMk_fst
      ((hf.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)) hfiber)

end RicciFlow.Analysis.Manifold
