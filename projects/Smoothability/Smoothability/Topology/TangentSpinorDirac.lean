/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentCliffordContraction
public import Smoothability.Topology.TangentSpinConnectionClifford
public import Smoothability.Topology.TangentChiralSymbol

/-! # The original spinor Dirac contraction

The operator contracts the actual descended connection with the original
negative Clifford action. A pointwise original metric frame defines the sum;
frame independence allows any actual metric frame to compute it.
-/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "SpinFour" => spinGroup (realCliffordForm 4 0)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance diracTopologicalAddGroup (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance diracContinuousSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance diracFiberBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance diracRealVectorBundle :
    VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance diracSmoothVectorBundle : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The original negative Clifford contraction of the SAME global spin connection.
Only the original principal frame at the point is used in this total definition. -/
@[expose] def spinorDirac (ψ : ∀ y, s.spinorCore.Fiber y) (x : M) : s.spinorCore.Fiber x :=
  let e := (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
  ∑ i : Fin 4, s.tangentCliffordFiber x (e (Pi.single i 1))
    (s.spinConnection ψ x (e (Pi.single i 1)))

/-- Every actual quadratic metric frame computes the SAME original operator. -/
theorem spinorDirac_in_frame (ψ : ∀ y, s.spinorCore.Fiber y) (x : M)
    (e : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) :
    s.spinorDirac ψ x = ∑ i : Fin 4, s.tangentCliffordFiber x (e (Pi.single i 1))
      (s.spinConnection ψ x (e (Pi.single i 1))) :=
  s.tangentClifford_contraction_frame_independent x _ e (s.spinConnection ψ x)

/-- A fixed smooth principal frame computes the operator on its genuine open set. -/
theorem spinorDirac_inChart (a x : M) (hx : x ∈ s.smoothFrameLiftCover.cover a)
    (ψ : ∀ y, s.spinorCore.Fiber y) :
    s.spinorDirac ψ x = ∑ i : Fin 4,
      s.tangentCliffordFiber x (s.smoothFrameLiftCover.frameColumn a i x)
        (s.spinConnection ψ x (s.smoothFrameLiftCover.frameColumn a i x)) := by
  let c := s.smoothFrameLiftCover
  let e := s.projectedFrameAt (c.localSection a ⟨x, hx⟩) x (c.localSection_proj a ⟨x, hx⟩)
  rw [s.spinorDirac_in_frame ψ x e]
  apply Finset.sum_congr rfl
  intro i _
  rw [c.frameColumn_on a i x hx]

/-- Complex Leibniz for this actual operator, in ANY original metric frame.
The displayed derivative sum is its commutator symbol, before Fourier scaling. -/
theorem spinorDirac_complex_leibniz (x : M) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x)
    (f : M → ℂ) (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (e : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) :
    s.spinorDirac (fun y => f y • ψ y) x = f x • s.spinorDirac ψ x +
      ∑ i : Fin 4, (mvfderiv I f x (e (Pi.single i 1))) •
        s.tangentCliffordFiber x (e (Pi.single i 1)) (ψ x) := by
  rw [s.spinorDirac_in_frame _ x e, s.spinorDirac_in_frame ψ x e, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [s.spinConnection_complex_leibniz x ψ hψ f hf, map_add, map_smul, map_smul]

/-- Constant complex scalars commute with the original operator on original
differentiable sections. The actual tangent directions remain real. -/
theorem spinorDirac_complex_smul (x : M) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x) (z : ℂ) :
    s.spinorDirac (fun y => z • ψ y) x = z • s.spinorDirac ψ x := by
  have hx := s.smoothFrameLiftCover.mem_cover x
  rw [s.spinorDirac_inChart x x hx _, s.spinorDirac_inChart x x hx ψ, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [s.spinConnection_complex_smul x ψ hψ z, map_smul]

/-- Additivity is proved on the original differentiable sections, without a
linearity claim about totalized derivatives on arbitrary nonsmooth sections. -/
theorem spinorDirac_add (x : M) (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (φ y)) x) :
    s.spinorDirac (fun y => ψ y + φ y) x = s.spinorDirac ψ x + s.spinorDirac φ x := by
  have h := s.spinConnection.isCovariantDerivativeOnUniv.add hψ hφ
  change s.spinConnection (fun y => ψ y + φ y) x =
    s.spinConnection ψ x + s.spinConnection φ x at h
  have hx := s.smoothFrameLiftCover.mem_cover x
  rw [s.spinorDirac_inChart x x hx _, s.spinorDirac_inChart x x hx ψ,
    s.spinorDirac_inChart x x hx φ, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h, add_apply, map_add]

/-- The SAME original quaternionic symmetry commutes with the actual negative
Clifford contraction. This is smooth-section algebra, not Sobolev domain control. -/
theorem spinorDirac_quaternionic (x : M) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x) :
    s.spinorDirac (fun y => s.spinorQuaternionicFiber y (ψ y)) x =
      s.spinorQuaternionicFiber x (s.spinorDirac ψ x) := by
  have hx := s.smoothFrameLiftCover.mem_cover x
  rw [s.spinorDirac_inChart x x hx _, s.spinorDirac_inChart x x hx ψ, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [s.spinConnection_quaternionic x ψ hψ,
    s.spinorQuaternionicFiber_tangentCliffordFiber]

end Smoothability.TangentSpinLift
