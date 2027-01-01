/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentLocalInverse
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential

/-! # Local exponential coordinates around the diagonal

The map (x,v) ↦ (x,exp_x v) is an actual smooth local diffeomorphism at each zero vector.
The exponential is used only on its original open domain; no geodesic completeness assumption
or globally injective tubular neighborhood is hidden in this local statement.
-/

public section
open Manifold
open scoped Manifold ContDiff
noncomputable section
namespace Smoothability
open Bundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- The actual Riemannian exponential, with its original base point retained, is a smooth local
diffeomorphism at every zero tangent vector. No geodesic completeness or compactness is assumed. -/
theorem isLocalDiffeomorphAt_riemannianExp_prodMk_proj (x : M) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) ∞
      (fun p : TangentBundle I M => (p.proj, TauCeti.Manifold.riemannianExp I M p.proj p.2))
      (zeroSection E (TangentSpace I) x) := by
  apply isLocalDiffeomorphAt_tangentBundle_prodMk_proj
    TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle
    TauCeti.Manifold.isOpen_setOfPred_mem_expDomain x
    (TauCeti.Manifold.zero_mem_expDomain x)
  have he := (tangentSpaceCastModel I x).symm.toDiffeomorph.isLocalDiffeomorph (0 : E)
  have hr : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I x) I ∞
      (TauCeti.Manifold.riemannianExp I M x) ((tangentSpaceCastModel I x).symm 0) := by
    rw [map_zero]
    exact TauCeti.Manifold.isLocalDiffeomorphAt_riemannianExp_zero x
  exact he.comp (K := I) (P := M) hr

end Smoothability
