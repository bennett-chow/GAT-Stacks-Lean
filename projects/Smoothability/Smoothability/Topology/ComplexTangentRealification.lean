/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.MFDerivRestrictScalars
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Analysis.Complex.Basic

/-! # Identifying the original complex and real tangent bundle topologies -/

public section
noncomputable section

open Bundle Set
open scoped Manifold Topology

namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]

local instance : IsManifold 𝓘(ℝ, E) 1 M :=
  (inferInstance : IsManifold 𝓘(ℂ, E) 1 M).restrictScalars ℝ

/-- The real-linear identification of the two tangent fibres in the same chosen chart. -/
@[expose] def complexTangentRealification (x : M) :
    TangentSpace 𝓘(ℂ, E) x ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  let c := tangentSpaceCastModel 𝓘(ℂ, E) x
  let e : TangentSpace 𝓘(ℂ, E) x ≃L[ℝ] E :=
    { toLinearEquiv := c.toLinearEquiv.restrictScalars ℝ
      continuous_toFun := c.continuous
      continuous_invFun := c.symm.continuous }
  e.trans (tangentSpaceCastModel 𝓘(ℝ, E) x).symm

/-- The original real and complex tangent charts have exactly the same fibre coordinates. -/
theorem complexTangentRealification_trivialization (a : M)
    (p : TangentBundle 𝓘(ℂ, E) M) (hp : p.proj ∈ (chartAt E a).source) :
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) a)
      ⟨p.proj, complexTangentRealification p.proj p.2⟩).2 =
      ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) a) p).2 := by
  rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).continuousLinearMapAt_apply_of_mem
    ℝ hp, ← (trivializationAt E (TangentSpace 𝓘(ℂ, E)) a).continuousLinearMapAt_apply_of_mem
    ℂ hp]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hp,
    TangentBundle.continuousLinearMapAt_trivializationAt hp]
  convert mfderiv_restrictScalars_apply ℝ ℂ
    (mdifferentiableAt_extChartAt (I := 𝓘(ℂ, E)) hp)
    ((tangentSpaceCastModel 𝓘(ℂ, E) p.proj) p.2) using 1
  · rfl


/-- The original tangent bundle topology agrees with that of the same atlas viewed over the reals.
The map preserves both the base point and the tangent vector. -/
@[expose] def complexTangentRealificationHomeomorph :
    TangentBundle 𝓘(ℂ, E) M ≃ₜ TangentBundle 𝓘(ℝ, E) M where
  toFun p := ⟨p.proj, complexTangentRealification p.proj p.2⟩
  invFun p := ⟨p.proj, (complexTangentRealification p.proj).symm p.2⟩
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro p
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨(FiberBundle.continuous_proj E (TangentSpace 𝓘(ℂ, E))).continuousAt, ?_⟩
    have h := ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) p.proj).continuousAt
      (FiberBundle.mem_trivializationAt_proj_source (x := p))).snd
    apply h.congr_of_eventuallyEq
    have hp := ((chartAt E p.proj).open_source.mem_nhds (mem_chart_source E p.proj))
    filter_upwards [(FiberBundle.continuous_proj E (TangentSpace 𝓘(ℂ, E))).continuousAt hp]
      with q hq
    exact complexTangentRealification_trivialization p.proj q hq
  continuous_invFun := by
    apply continuous_iff_continuousAt.mpr
    intro p
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨(FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).continuousAt, ?_⟩
    have h := ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p.proj).continuousAt
      (FiberBundle.mem_trivializationAt_proj_source (x := p))).snd
    apply h.congr_of_eventuallyEq
    have hp := ((chartAt E p.proj).open_source.mem_nhds (mem_chart_source E p.proj))
    filter_upwards [(FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).continuousAt hp]
      with q hq
    have heq := (complexTangentRealification_trivialization p.proj
      ⟨q.proj, (complexTangentRealification q.proj).symm q.2⟩ hq).symm
    simp only [ContinuousLinearEquiv.apply_symm_apply, TotalSpace.eta] at heq
    convert heq using 1
    rfl

/-- The actual base projection is preserved. -/
theorem complexTangentRealificationHomeomorph_proj (p : TangentBundle 𝓘(ℂ, E) M) :
    (complexTangentRealificationHomeomorph p).proj = p.proj := rfl

/-- The actual original tangent vector is preserved. -/
theorem complexTangentRealificationHomeomorph_snd (p : TangentBundle 𝓘(ℂ, E) M) :
    (complexTangentRealificationHomeomorph p).2 = complexTangentRealification p.proj p.2 := rfl

end Smoothability
