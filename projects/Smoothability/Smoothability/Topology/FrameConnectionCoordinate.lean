/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! # The flat frame connection in the original bundle coordinates

The coordinate formula is stated for a differentiable original total-space
section at a point of the actual trivialization domain.
-/

public section
noncomputable section

open Bundle Module TauCeti.Manifold
open scoped Manifold Topology

namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (Bundle.TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]
  {ι : Type*} [Fintype ι]

/-- For a differentiable original section, the flat frame connection is the
derivative of its actual chart coordinates, returned to the original fibre.
The finite-dimensional fibre instance is derived from the supplied basis. -/
theorem frameCovariantDerivative_eq_symmL_comp_mvfderiv
    (b : Module.Basis ι ℝ F)
    (e : Bundle.Trivialization F
      (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → M))
    [MemTrivializationAtlas e]
    {psi : ∀ y : M, V y} {x : M} (hx : x ∈ e.baseSet)
    (hpsi : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => Bundle.TotalSpace.mk' F y (psi y)) x) :
    TauCeti.Manifold.frameCovariantDerivative I b e psi x =
      (e.symmL ℝ x).comp
        (mvfderiv I (fun y => e.continuousLinearMapAt ℝ y (psi y)) x) := by
  classical
  let : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  let q : M → F := fun y => e.continuousLinearMapAt ℝ y (psi y)
  have hq : MDifferentiableAt I 𝓘(ℝ, F) q x := by
    apply ((e.mdifferentiableAt_section_iff I psi hx).mp hpsi).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hy (psi y)
  have hcoeff (i : ι) :
      (fun y => e.localFrameCoeff I b i y (psi y)) =ᶠ[𝓝 x]
        (fun y => b.coord i (q y)) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [e.localFrameCoeff_eq_coeff (b := b) hy,
      ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hy]
    rw [← Basis.coord_apply]
  let A : TangentSpace I x →L[ℝ] F := mvfderiv I q x
  change frameCovariantDerivative I b e psi x = (e.symmL ℝ x).comp A
  ext v
  rw [frameCovariantDerivative_apply]
  have hterm (i : ι) :
      mvfderiv I (LinearMap.piApply (e.localFrameCoeff I b i) psi) x v =
        b.coord i (A v) := by
    have h1 : HasMFDerivAt I 𝓘(ℝ, F) q x A := hq.hasMFDerivAt
    have h2 : HasMFDerivAt I 𝓘(ℝ, ℝ)
        (fun y => b.coord i (q y)) x
        ((LinearMap.toContinuousLinearMap (b.coord i)).comp A) := by
      let k : F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
      exact HasMFDerivAt.comp (x := x) (f := q) (g := k) (g' := k)
        (ContinuousLinearMap.hasMFDerivAt k) h1
    have h3 := h2.congr_of_eventuallyEq (hcoeff i)
    rw [mvfderiv_apply_eq_mfderiv_apply]
    rw [LinearMap.piApply_apply, h3.mfderiv]
    rfl
  simp only [hterm]
  have hsum : ∑ i, b.coord i (A v) • e.localFrame b i x =
      e.symmL ℝ x (A v) := by
    have h1 : e.symmL ℝ x (A v) =
        e.symmL ℝ x (∑ i, b.coord i (A v) • b i) := by
      congr 1
      simp [Basis.sum_repr, Basis.coord_apply]
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, symmL_basis_eq_localFrame b hx i]
  rw [hsum]
  rfl

end Smoothability
