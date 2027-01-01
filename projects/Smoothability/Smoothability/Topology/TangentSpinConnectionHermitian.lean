/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.SpinHermitianDifferential
public import Smoothability.Topology.TangentSpinorHermitianRegularity
public import Smoothability.Topology.TangentSpinConnectionDescent

/-! # Hermitian compatibility of the original global spinor connection

The original lifted coefficients are skew-Hermitian by differentiating actual
Spin preservation. The native connection law follows in a fixed genuine chart.
-/

public section
noncomputable section
open Bundle TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Operator
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The ORIGINAL lifted local coefficient is skew-Hermitian, with no chosen
bivector formula, rescaling or supplied metric-compatibility premise. -/
theorem SmoothFrameLiftCover.spinConnectionLocal_hermitian
    {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)
    (a x : M) (hx : x ∈ c.cover a) (v : TangentSpace I x) (ψ φ : S) :
    spinorHermitian (c.spinConnectionLocal a x hx v ψ) φ +
      spinorHermitian ψ (c.spinConnectionLocal a x hx v φ) = 0 :=
  spinLinearRepresentationDifferential_hermitian _ ψ φ

variable (s : TangentSpinLift I M)
local instance hermitianConnectionAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance hermitianConnectionSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance hermitianConnectionBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance hermitianConnectionVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance hermitianConnectionSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance hermitianConnectionChartMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

private theorem pairing_chart (a x : M) (hx : x ∈ s.smoothFrameLiftCover.cover a)
    (ψ φ : s.spinorCore.Fiber x) :
    spinorHermitian ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x ψ)
      ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x φ) =
      s.spinorHermitianFiber x ψ φ := by
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hx,
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hx]
  exact s.spinorHermitianFiber_connectionChart a x hx ψ φ

private theorem coordinates_differentiable (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x) :
    MDifferentiableAt I 𝓘(ℝ, S)
      (fun y => (s.spinorConnectionChart a).continuousLinearMapAt ℝ y (ψ y)) x := by
  let e := s.spinorConnectionChart a
  apply ((e.mdifferentiableAt_section_iff I ψ hx).mp hψ).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hy (ψ y)

/-- The SAME global original spinor connection differentiates the SAME positive
Hermitian fibre form by the metric product rule. Both native section
regularity hypotheses are retained; compactness or extra compatibility is not assumed. -/
theorem spinConnection_hermitian (x : M) (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (φ y)) x) (v : TangentSpace I x) :
    mvfderiv I (fun y => s.spinorHermitianFiber y (ψ y) (φ y)) x v =
      s.spinorHermitianFiber x (s.spinConnection ψ x v) (φ x) +
        s.spinorHermitianFiber x (ψ x) (s.spinConnection φ x v) := by
  let e := s.spinorConnectionChart x
  have hx := s.smoothFrameLiftCover.mem_cover x
  let p := fun y => e.continuousLinearMapAt ℝ y (ψ y)
  let q := fun y => e.continuousLinearMapAt ℝ y (φ y)
  let Γ := s.smoothFrameLiftCover.spinConnectionLocal x x hx v
  have hp : MDifferentiableAt I 𝓘(ℝ, S) p x := s.coordinates_differentiable x x hx ψ hψ
  have hq : MDifferentiableAt I 𝓘(ℝ, S) q x := s.coordinates_differentiable x x hx φ hφ
  have heq : (fun y => s.spinorHermitianFiber y (ψ y) (φ y)) =ᶠ[𝓝 x]
      (fun y => spinorHermitian (p y) (q y)) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact (s.pairing_chart x y hy (ψ y) (φ y)).symm
  have hd : mvfderiv I (fun y => s.spinorHermitianFiber y (ψ y) (φ y)) x v =
      spinorHermitian (mvfderiv I p x v) (q x) +
        spinorHermitian (p x) (mvfderiv I q x v) := by
    have h := heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℂ))
    have hv := congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L v) h
    change mvfderiv I (fun y => s.spinorHermitianFiber y (ψ y) (φ y)) x v =
      mvfderiv I (fun y => spinorHermitian (p y) (q y)) x v at hv
    exact hv.trans (mvfderiv_spinorHermitian hp hq v)
  have hcp : e.continuousLinearMapAt ℝ x (s.spinConnection ψ x v) =
      mvfderiv I p x v + Γ (p x) := by
    rw [s.spinConnection_eq_inChart x x hx ψ hψ,
      s.spinConnectionInChart_apply x x hx ψ hψ v]
    exact e.continuousLinearMapAt_symmL hx _
  have hcq : e.continuousLinearMapAt ℝ x (s.spinConnection φ x v) =
      mvfderiv I q x v + Γ (q x) := by
    rw [s.spinConnection_eq_inChart x x hx φ hφ,
      s.spinConnectionInChart_apply x x hx φ hφ v]
    exact e.continuousLinearMapAt_symmL hx _
  have hleft : s.spinorHermitianFiber x (s.spinConnection ψ x v) (φ x) =
      spinorHermitian (mvfderiv I p x v + Γ (p x)) (q x) := by
    rw [← s.pairing_chart x x hx, hcp]
  have hright : s.spinorHermitianFiber x (ψ x) (s.spinConnection φ x v) =
      spinorHermitian (p x) (mvfderiv I q x v + Γ (q x)) := by
    rw [← s.pairing_chart x x hx, hcq]
  rw [hd, hleft, hright, spinorHermitian.map_add, LinearMap.add_apply,
    (spinorHermitian (p x)).map_add]
  have hΓ := s.smoothFrameLiftCover.spinConnectionLocal_hermitian x x hx v (p x) (q x)
  change spinorHermitian (Γ (p x)) (q x) + spinorHermitian (p x) (Γ (q x)) = 0 at hΓ
  linear_combination -hΓ

end Smoothability.TangentSpinLift
