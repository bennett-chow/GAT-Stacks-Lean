/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorCurrent
public import Smoothability.Topology.TangentDiracRealSymbol
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz

/-! # The current dual for the original tangent metric -/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual tangent vector dual to a real component of the original
Clifford--Hermitian current, for exactly the original metric. -/
@[expose] def spinorCurrentVector (s : TangentSpinLift I M) (L : ℂ →L[ℝ] ℝ)
    (x : M) (ψ φ : s.spinorCore.Fiber x) : TangentSpace I x := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace I) x
  exact Riemannian.Tensor.rieszDual x
    (L.toLinearMap.comp (s.spinorCliffordCurrent x ψ φ)).toContinuousLinearMap

/-- Pairing with every original tangent vector recovers the actual current.
The representing vector and its compatibility are constructed, not supplied. -/
theorem spinorCurrentVector_inner (s : TangentSpinLift I M) (L : ℂ →L[ℝ] ℝ)
    (x : M) (ψ φ : s.spinorCore.Fiber x) (v : TangentSpace I x) :
    s.metric.inner x (s.spinorCurrentVector L x ψ φ) v =
      L (s.spinorHermitianFiber x (s.tangentCliffordFiber x v ψ) φ) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace I) x
  exact Riemannian.Tensor.inner_rieszDual
    (L.toLinearMap.comp (s.spinorCliffordCurrent x ψ φ)).toContinuousLinearMap v

/-- Every genuine original metric frame yields the same current vector. -/
theorem spinorCurrentVector_in_frame (s : TangentSpinLift I M) (L : ℂ →L[ℝ] ℝ)
    (x : M) (ψ φ : s.spinorCore.Fiber x)
    (e : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) :
    s.spinorCurrentVector L x ψ φ =
      ∑ i : Fin 4, L (s.spinorCliffordCurrent x ψ φ (e (Pi.single i 1))) •
        e (Pi.single i 1) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace I) x
  symm
  apply Riemannian.Tensor.eq_rieszDual_iff_inner_eq.mpr
  exact s.tangentMetric_dual_frame x
    (L.toLinearMap.comp (s.spinorCliffordCurrent x ψ φ)).toContinuousLinearMap e

end Smoothability.TangentSpinLift
