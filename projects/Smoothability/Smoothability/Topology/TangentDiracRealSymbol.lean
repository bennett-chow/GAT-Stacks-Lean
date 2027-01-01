/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorDirac

/-! # The original metric dual and real commutator symbol of the Dirac operator -/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance diracSymbolTopologicalAddGroup (x : M) :
    IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance diracSymbolContinuousSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance diracSymbolScalarTower (x : M) : IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsScalarTower ℝ ℂ S)
local instance diracSymbolFiberBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance diracSymbolRealVectorBundle :
    VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance diracSymbolSmoothVectorBundle : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The finite frame sum is the dual for the ORIGINAL metric and original real covector.
No replacement tangent norm or Riesz identification is used. -/
theorem tangentMetric_dual_frame (x : M) (l : TangentSpace I x →L[ℝ] ℝ)
    (e : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) (u : TangentSpace I x) :
    s.metric.inner x (∑ i : Fin 4, l (e (Pi.single i 1)) • e (Pi.single i 1)) u = l u := by
  have hexpand : u = ∑ i : Fin 4, e.symm u i • e (Pi.single i 1) := by
    have h := congrArg e.toLinearEquiv (pi_eq_sum_univ' (e.symm u))
    simp only [map_sum, map_smul] at h
    change e (e.symm u) = ∑ i : Fin 4, e.symm u i • e (Pi.single i 1) at h
    simpa only [e.apply_symm_apply] using h
  have hl := congrArg l hexpand
  simp only [map_sum, map_smul, smul_eq_mul] at hl
  calc
    s.metric.inner x (∑ i : Fin 4, l (e (Pi.single i 1)) • e (Pi.single i 1)) u =
        ∑ i : Fin 4, l (e (Pi.single i 1)) * s.metric.inner x (e (Pi.single i 1)) u := by
      simp only [map_sum, map_smul, sum_apply,
        smul_apply, smul_eq_mul]
    _ = ∑ i : Fin 4, e.symm u i * l (e (Pi.single i 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hc : e.symm u i = s.metric.inner x (e (Pi.single i 1)) u :=
        bilin_positiveCliffordFrame_inverse_coordinate
          (s.metric.inner x).toBilinForm (s.metric.symm x) e u i
      rw [← hc, mul_comm]
    _ = l u := hl.symm

/-- The real commutator symbol of the SAME original operator is Clifford action
by the dual of df for the ORIGINAL metric. This is the convention before Fourier scaling. -/
theorem spinorDirac_real_leibniz (x : M) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x)
    (f : M → ℝ) (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (e : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) :
    s.spinorDirac (fun y => f y • ψ y) x = f x • s.spinorDirac ψ x +
      s.tangentCliffordFiber x
        (∑ i : Fin 4, mvfderiv I f x (e (Pi.single i 1)) • e (Pi.single i 1)) (ψ x) := by
  let g : M → ℂ := fun y => Complex.ofRealCLM (f y)
  have hg := Complex.ofRealCLM.hasMFDerivAt.comp x hf.hasMFDerivAt
  have h := s.spinorDirac_complex_leibniz x ψ hψ g hg.mdifferentiableAt e
  have hd (v : TangentSpace I x) : mvfderiv I g x v = (mvfderiv I f x v : ℂ) := by
    have hd := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      Complex.ofRealCLM.differentiableAt hf v
    change mvfderiv I g x v =
      fderiv ℝ Complex.ofRealCLM (f x) (mvfderiv I f x v) at hd
    rw [Complex.ofRealCLM.hasFDerivAt.fderiv] at hd
    exact hd
  have hscalar (a : ℝ) (w : s.spinorCore.Fiber x) : (a : ℂ) • w = a • w :=
    algebraMap_smul ℂ a w
  have hsection : (fun y => g y • ψ y) = (fun y => f y • ψ y) := by
    funext y
    exact hscalar (f y) (ψ y)
  rw [hsection] at h
  have hsum : (∑ i : Fin 4, (mvfderiv I g x (e (Pi.single i 1))) •
      s.tangentCliffordFiber x (e (Pi.single i 1)) (ψ x)) =
      s.tangentCliffordFiber x
        (∑ i : Fin 4, mvfderiv I f x (e (Pi.single i 1)) • e (Pi.single i 1)) (ψ x) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hd, hscalar]
  exact h.trans (congrArg₂ (· + ·) (hscalar (f x) (s.spinorDirac ψ x)) hsum)

end Smoothability.TangentSpinLift
