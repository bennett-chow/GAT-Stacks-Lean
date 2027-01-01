/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinConnectionChirality

/-! # Complex Leibniz rule for the original spinor connection -/

public section
noncomputable section
open Bundle TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

local instance (x : M) : ContinuousSMul ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ S)
local instance : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle

private theorem spinorConnectionChart_complex_smul (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (z : ℂ) (w : s.spinorCore.Fiber x) :
    (s.spinorConnectionChart a).continuousLinearMapAt ℝ x (z • w) =
      z • (s.spinorConnectionChart a).continuousLinearMapAt ℝ x w := by
  let e := s.spinorConnectionChart a
  have h (u : s.spinorCore.Fiber x) :
      e.continuousLinearMapAt ℝ x u = e.continuousLinearMapAt ℂ x u := by
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx,
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ) e hx]
  exact (h (z • w)).trans (((e.continuousLinearMapAt ℂ x).map_smul z w).trans
    (congrArg (fun t : S => z • t) (h w).symm))

private theorem spinorConnectionChart_symm_complex_smul (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (z : ℂ) (w : S) :
    (s.spinorConnectionChart a).symmL ℝ x (z • w) =
      z • (s.spinorConnectionChart a).symmL ℝ x w := by
  let e := s.spinorConnectionChart a
  have h (u : S) : e.symmL ℝ x u = e.symmL ℂ x u := by
    rw [Bundle.Trivialization.symmL_apply (R := ℝ) e hx,
      Bundle.Trivialization.symmL_apply (R := ℂ) e hx]
  exact (h (z • w)).trans (((e.symmL ℂ x).map_smul z w).trans
    (congrArg (fun t : s.spinorCore.Fiber x => z • t) (h w).symm))

/-- The original connection has the complex Leibniz rule on its original real
base manifold. All coordinate maps retain their proved complex linearity. -/
theorem spinConnection_complex_leibniz (x : M) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) x)
    (f : M → ℂ) (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (v : TangentSpace I x) :
    s.spinConnection (fun y => f y • ψ y) x v =
      f x • s.spinConnection ψ x v + (mvfderiv I f x v) • ψ x := by
  let e := s.spinorConnectionChart x
  have hx := s.smoothFrameLiftCover.mem_cover x
  let q := fun y => e.continuousLinearMapAt ℝ y (ψ y)
  let qf := fun y => e.continuousLinearMapAt ℝ y (f y • ψ y)
  have hq : MDifferentiableAt I 𝓘(ℝ, S) q x := by
    apply ((e.mdifferentiableAt_section_iff I ψ hx).mp hψ).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hy (ψ y)
  have heq : qf =ᶠ[𝓝 x] fun y => f y • q y := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact s.spinorConnectionChart_complex_smul x y hy (f y) (ψ y)
  have hB : IsBoundedBilinearMap ℝ (fun p : ℂ × S => p.1 • p.2) :=
    isBoundedBilinearMap_smul
  have hpair : HasMFDerivAt I 𝓘(ℝ, ℂ × S) (fun y => (f y, q y)) x
      ((mvfderiv I f x).prod (mvfderiv I q x)) := hf.hasMFDerivAt.prodMk hq.hasMFDerivAt
  have hprod : HasMFDerivAt I 𝓘(ℝ, S) (fun y => f y • q y) x
      ((hB.deriv (f x, q x)).comp ((mvfderiv I f x).prod (mvfderiv I q x))) :=
    (hB.hasFDerivAt (f x, q x)).hasMFDerivAt.comp x hpair
  have hqf := hprod.congr_of_eventuallyEq heq
  have hfψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (f y • ψ y)) x := by
    apply (e.mdifferentiableAt_section_iff I _ hx).mpr
    apply hqf.mdifferentiableAt.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
      e hy (f y • ψ y)).symm
  have hd : mvfderiv I qf x v = f x • mvfderiv I q x v +
      (mvfderiv I f x v) • q x := by
    rw [mvfderiv_apply_eq_mfderiv_apply, hqf.mfderiv]
    exact hB.deriv_apply (f x, q x) (mvfderiv I f x v, mvfderiv I q x v)
  rw [s.spinConnection_eq_inChart x x hx _ hfψ, s.spinConnection_eq_inChart x x hx ψ hψ,
    s.spinConnectionInChart_apply x x hx _ hfψ v, s.spinConnectionInChart_apply x x hx ψ hψ v]
  change e.symmL ℝ x (mvfderiv I qf x v +
      s.smoothFrameLiftCover.spinConnectionLocal x x hx v (qf x)) =
    f x • e.symmL ℝ x (mvfderiv I q x v +
      s.smoothFrameLiftCover.spinConnectionLocal x x hx v (q x)) +
      (mvfderiv I f x v) • ψ x
  have hqx : qf x = f x • q x := s.spinorConnectionChart_complex_smul x x hx (f x) (ψ x)
  rw [hd, hqx, map_smul]
  have hs : (f x • mvfderiv I q x v + (mvfderiv I f x v) • q x) +
      f x • s.smoothFrameLiftCover.spinConnectionLocal x x hx v (q x) =
    f x • (mvfderiv I q x v + s.smoothFrameLiftCover.spinConnectionLocal x x hx v (q x)) +
      (mvfderiv I f x v) • q x := by
    rw [smul_add]
    abel
  rw [hs, map_add, s.spinorConnectionChart_symm_complex_smul x x hx,
    s.spinorConnectionChart_symm_complex_smul x x hx,
    Bundle.Trivialization.symmL_continuousLinearMapAt e hx]

/-- Constant complex scalars commute with the original connection, while the
base tangent variable remains real. -/
theorem spinConnection_complex_smul (x : M) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) x) (z : ℂ) (v : TangentSpace I x) :
    s.spinConnection (fun y => z • ψ y) x v = z • s.spinConnection ψ x v := by
  have h := s.spinConnection_complex_leibniz x ψ hψ (fun _ => z)
    (mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ, ℂ)) (c := z)) v
  simpa only [mvfderiv_const, zero_apply, zero_smul, add_zero] using h

end Smoothability.TangentSpinLift
