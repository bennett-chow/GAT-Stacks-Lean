/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # A continuous lift through a local diffeomorphism has the base regularity -/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ E₂ E₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]
  {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  [TopologicalSpace H₃]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁} {I₂ : ModelWithCorners 𝕜 E₂ H₂}
  {I₃ : ModelWithCorners 𝕜 E₃ H₃}
  {M₁ M₂ M₃ : Type*}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
  {n : ℕ∞ω}

/-- Local inverse branches give the regularity of the actual continuous lift,
including on a closed interval or an arbitrary nonopen domain. -/
theorem IsLocalDiffeomorph.contMDiffOn_lift
    {F : M₁ → M₂} (hF : IsLocalDiffeomorph I₁ I₂ n F)
    {γ : M₃ → M₂} {η : M₃ → M₁} {s : Set M₃}
    (hγ : ContMDiffOn I₃ I₂ n γ s) (hη : ContinuousOn η s)
    (heq : EqOn (F ∘ η) γ s) : ContMDiffOn I₃ I₁ n η s := by
  intro x hx
  let hloc := hF (η x)
  have hp : ContMDiffAt I₂ I₁ n hloc.localInverse (γ x) := by
    rw [← heq hx]
    exact hloc.contMDiffAt_localInverse
  have hbranch := hp.comp_contMDiffWithinAt x (hγ x hx)
  have hnear : η =ᶠ[𝓝[s] x] hloc.localInverse ∘ γ := by
    filter_upwards [hη x hx |>.tendsto.eventually hloc.localInverse_eventuallyEq_left,
      self_mem_nhdsWithin] with y hy hys
    change η y = hloc.localInverse (γ y)
    rw [← heq hys]
    exact hy.symm
  exact hbranch.congr_of_eventuallyEq hnear (hnear.eq_of_nhdsWithin hx)
