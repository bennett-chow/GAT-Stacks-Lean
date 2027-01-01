/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
/-
The fixed-trivialization calculation is extracted and generalized from the
private fixed-base calculation in HarmonicMaps/Geometry/Connection/FamilyChainRule.lean.
That calculation adapts DifferentialGeometry/Geometry/Connection/OrthonormalFrame.lean,
revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342, lines 190-214.
Adapted material remains under Apache License 2.0; see
LICENSES/DifferentialGeometry-Apache-2.0.txt and
LICENSES/DifferentialGeometry-NOTICE.txt. No upstream material is relicensed.
-/
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-! # Differentiability in one fixed fiber

The actual total-space inclusion is differentiable exactly when the fixed-fiber
map is. Only a topological vector bundle is required.
-/
noncomputable section

open Bundle Filter
open scoped Manifold Topology

namespace Bundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace 𝕜 (V b)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners 𝕜 EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- Differentiability into a fixed fiber agrees with differentiability of its
actual total-space inclusion. Only a topological vector bundle is required. -/
theorem mdifferentiableAt_totalSpace_mk_iff {b : B} {Z : N → V b} {y : N} :
    MDifferentiableAt J (I.prod 𝓘(𝕜, F))
      (fun z => (⟨b, Z z⟩ : TotalSpace F V)) y ↔
      MDifferentiableAt J 𝓘(𝕜, V b) Z y := by
  let e := trivializationAt F V b
  have he : b ∈ e.baseSet := mem_baseSet_trivializationAt F V b
  constructor
  · intro hZ
    have hcoord : MDifferentiableAt J 𝓘(𝕜, F)
        (fun z => e.continuousLinearMapAt 𝕜 b (Z z)) y := by
      have h := ((mdifferentiableAt_totalSpace I
        (fun z => (⟨b, Z z⟩ : TotalSpace F V))).mp hZ).2
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall
        (fun z => e.continuousLinearMapAt_apply_of_mem 𝕜 he (Z z)))
    have h := (e.symmL 𝕜 b).differentiableAt.comp_mdifferentiableAt hcoord
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall
      (fun z => (e.symmL_continuousLinearMapAt he (Z z)).symm))
  · intro hZ
    apply (mdifferentiableAt_totalSpace I
      (fun z => (⟨b, Z z⟩ : TotalSpace F V))).mpr
    refine ⟨mdifferentiableAt_const, ?_⟩
    have h := (e.continuousLinearMapAt 𝕜 b).differentiableAt.comp_mdifferentiableAt hZ
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall
      (fun z => (e.continuousLinearMapAt_apply_of_mem 𝕜 he (Z z)).symm))

end Bundle

end
