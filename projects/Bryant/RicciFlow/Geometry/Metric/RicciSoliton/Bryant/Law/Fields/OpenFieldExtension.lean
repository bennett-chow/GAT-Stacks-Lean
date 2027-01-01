/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.LocalVectorTransport
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Coordinates
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Smooth representatives of tangent fields on open local-diffeomorphism images -/

noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace BryantLaw
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace E₄ N] [IsManifold I₄ ∞ N] [T2Space N]
local notation "MV" => Cₛ^∞⟮I₄; E₄, (TangentSpace I₄ : M → Type _)⟯
local notation "NV" => Cₛ^∞⟮I₄; E₄, (TangentSpace I₄ : N → Type _)⟯

omit [T2Space M] [T2Space N] in
/-- Smoothness in the image of a local diffeomorphism is tested by the
tangent map of a smooth field on its domain. -/
theorem smoothAt_tangent_image (F : N → M) (hF : IsLocalDiffeomorph I₄ I₄ ∞ F)
    (W : NV) (U : (y : M) → TangentSpace I₄ y) (he : ∀ z,
      U (F z) = mfderiv I₄ I₄ F z (W z)) (z : N) :
    ContMDiffAt I₄ ((I₄).prod I₄) ∞ (fun y => TotalSpace.mk' E₄ y (U y)) (F z) := by
  apply (hF z).contMDiffAt_of_comp
  have h := ((hF.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp W.contMDiff).contMDiffAt
    (x := z)
  apply h.congr_of_eventuallyEq
  exact .of_forall fun y => congrArg (TotalSpace.mk (F y)) (he y)

/-- A smooth field specified on an open set admits a smooth representative
on the whole manifold agreeing with it near any prescribed point of the set. -/
theorem exists_local_tangent_representative {O : Set M} (hO : IsOpen O)
    (U : (y : M) → TangentSpace I₄ y) (hU : ∀ y ∈ O,
      ContMDiffAt I₄ ((I₄).prod I₄) ∞ (fun z => TotalSpace.mk' E₄ z (U z)) y)
    {y : M} (hy : y ∈ O) :
    ∃ S : MV, ∀ᶠ z in 𝓝 y, U z = S z := by
  obtain ⟨b, hb⟩ := (SmoothBumpFunction.nhds_basis_support (I := I₄) (c := y)
    (hO.mem_nhds hy)).ex_mem
  let S : MV := ⟨fun z => b z • U z, fun z => by
    by_cases hz : z ∈ tsupport b
    · exact b.contMDiff.contMDiffAt.smul_section (hU z (hb hz))
    · apply (0 : MV).contMDiff.contMDiffAt.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hz] with w hw
      apply congrArg (TotalSpace.mk w)
      change b w • U w = 0
      rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]⟩
  refine ⟨S, ?_⟩
  filter_upwards [b.eventuallyEq_one] with w hw
  change U w = b w • U w
  rw [show b w = 1 from hw, one_smul]

omit [T2Space N] in
/-- The pushforward of a smooth field that agrees with a given raw field on
the image has an ambient smooth representative near each point of that image. -/
theorem exists_tangent_image_representative (F : N → M) (hF : IsLocalDiffeomorph I₄ I₄ ∞ F)
    (W : NV) (U : (y : M) → TangentSpace I₄ y) (he : ∀ z,
      U (F z) = mfderiv I₄ I₄ F z (W z)) (z : N) :
    ∃ S : MV, ∀ᶠ y in 𝓝 (F z), U y = S y :=
  exists_local_tangent_representative hF.isOpenMap.isOpen_range U
    (fun _ ⟨w, hw⟩ => hw ▸ smoothAt_tangent_image F hF W U he w) (mem_range_self z)

end BryantLaw
