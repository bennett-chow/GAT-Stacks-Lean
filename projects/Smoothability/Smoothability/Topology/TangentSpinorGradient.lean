/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorGradientFrame
public import Smoothability.Topology.TangentCliffordHermitianIsometry
public import Smoothability.LinearAlgebra.SpinorFourSumEnergy
public import Smoothability.Topology.TangentSpinorDiracRegularity
public import Smoothability.Topology.TangentSpinorHermitianRegularity

/-! # Intrinsic derivative energy of the original metric spin connection -/
public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
local notation "SpinFour" => spinGroup (realCliffordForm 4 0)
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance gradientAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance gradientSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance gradientBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance gradientVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance gradientSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The derivative pairing contracts the original connection and original metric;
its stored pointwise frame is used only to give a total definition. -/
@[expose] def spinorGradientHermitian (ψ φ : ∀ y, s.spinorCore.Fiber y) (x : M) : ℂ :=
  let e := (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
  ∑ i : Fin 4, s.spinorHermitianFiber x
    (s.spinConnection ψ x (e (Pi.single i 1))) (s.spinConnection φ x (e (Pi.single i 1)))

/-- Every original quadratic metric frame computes the same full complex pairing. -/
theorem spinorGradientHermitian_in_frame (ψ φ : ∀ y, s.spinorCore.Fiber y) (x : M)
    (e : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) :
    s.spinorGradientHermitian ψ φ x = ∑ i : Fin 4, s.spinorHermitianFiber x
      (s.spinConnection ψ x (e (Pi.single i 1)))
      (s.spinConnection φ x (e (Pi.single i 1))) :=
  s.spinorGradientHermitian_frame_independent x _ e (s.spinConnection ψ x) (s.spinConnection φ x)

/-- The actual smooth principal frame computes the pairing on its original open set. -/
theorem spinorGradientHermitian_inChart (a x : M) (hx : x ∈ s.smoothFrameLiftCover.cover a)
    (ψ φ : ∀ y, s.spinorCore.Fiber y) :
    s.spinorGradientHermitian ψ φ x = ∑ i : Fin 4, s.spinorHermitianFiber x
      (s.spinConnection ψ x (s.smoothFrameLiftCover.frameColumn a i x))
      (s.spinConnection φ x (s.smoothFrameLiftCover.frameColumn a i x)) := by
  let c := s.smoothFrameLiftCover
  let e := s.projectedFrameAt (c.localSection a ⟨x, hx⟩) x (c.localSection_proj a ⟨x, hx⟩)
  rw [s.spinorGradientHermitian_in_frame ψ φ x e]
  apply Finset.sum_congr rfl
  intro i _
  rw [c.frameColumn_on a i x hx]

/-- Conjugate symmetry holds for the actual complex derivative pairing. -/
theorem spinorGradientHermitian_symm (ψ φ : ∀ y, s.spinorCore.Fiber y) (x : M) :
    s.spinorGradientHermitian ψ φ x = star (s.spinorGradientHermitian φ ψ x) := by
  simp only [spinorGradientHermitian, star_sum]
  exact Finset.sum_congr rfl fun i _ => s.spinorHermitianFiber_symm x _ _

/-- The derivative self-energy is nonnegative for the original connection. -/
theorem spinorGradientHermitian_nonneg (ψ : ∀ y, s.spinorCore.Fiber y) (x : M) :
    0 ≤ (s.spinorGradientHermitian ψ ψ x).re := by
  unfold spinorGradientHermitian
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  by_cases hi : s.spinConnection ψ x
      ((s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame (Pi.single i 1)) = 0
  · simp [hi]
  · exact (s.spinorHermitianFiber_pos x _ hi).le

/-- Smoothness is derived in fixed actual smooth principal frames, never from
smoothness of the stored pointwise frame used in the definition. -/
theorem contMDiff_spinorGradientHermitian (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (φ y))) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (s.spinorGradientHermitian ψ φ) := by
  have hnablaψ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (s.spinConnection ψ y)) := by
    rw [← contMDiffOn_univ]
    exact s.spinConnection_contMDiff.contMDiff.contMDiff (by simpa using hψ.contMDiffOn)
  have hnablaφ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (s.spinConnection φ y)) := by
    rw [← contMDiffOn_univ]
    exact s.spinConnection_contMDiff.contMDiff.contMDiff (by simpa using hφ.contMDiffOn)
  intro x
  let c := s.smoothFrameLiftCover
  let U := c.cover x
  have hterm (i : Fin 4) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (fun y => s.spinorHermitianFiber y
        (s.spinConnection ψ y (c.frameColumn x i y))
        (s.spinConnection φ y (c.frameColumn x i y))) x := by
    have he := c.contMDiffOn_frameColumn x i
    have hp := hnablaψ.contMDiffOn.clm_bundle_apply he
    have hq := hnablaφ.contMDiffOn.clm_bundle_apply he
    exact s.contMDiffAt_spinorHermitianFiber _ _ x
      (hp.contMDiffAt (U.isOpen.mem_nhds (c.mem_cover x)))
      (hq.contMDiffAt (U.isOpen.mem_nhds (c.mem_cover x)))
  have hsum : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (fun y => ∑ i : Fin 4, s.spinorHermitianFiber y
        (s.spinConnection ψ y (c.frameColumn x i y))
        (s.spinConnection φ y (c.frameColumn x i y))) x :=
    ContMDiffAt.sum (fun i _ => hterm i)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [U.isOpen.mem_nhds (c.mem_cover x)] with y hy
  exact s.spinorGradientHermitian_inChart x y hy ψ φ

/-- The original Dirac energy is at most four times the original full derivative
energy. The estimate requires no replacement fibre norm or analytic hypothesis. -/
theorem spinorDirac_energy_le_gradient (ψ : ∀ y, s.spinorCore.Fiber y) (x : M) :
    (s.spinorHermitianFiber x (s.spinorDirac ψ x) (s.spinorDirac ψ x)).re ≤
      4 * (s.spinorGradientHermitian ψ ψ x).re := by
  let e := (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
  rw [s.spinorDirac_in_frame ψ x e, s.spinorGradientHermitian_in_frame ψ ψ x e]
  have h := PositiveCliffordQuaternionic.spinorHermitian_sum_four_le
    (fun i => id (α := S) (s.tangentCliffordFiber x (e (Pi.single i 1))
      (s.spinConnection ψ x (e (Pi.single i 1)))))
  change (s.spinorHermitianFiber x
    (∑ i : Fin 4, s.tangentCliffordFiber x (e (Pi.single i 1))
      (s.spinConnection ψ x (e (Pi.single i 1))))
    (∑ i : Fin 4, s.tangentCliffordFiber x (e (Pi.single i 1))
      (s.spinConnection ψ x (e (Pi.single i 1))))).re ≤
    4 * ∑ i : Fin 4, (s.spinorHermitianFiber x
      (s.tangentCliffordFiber x (e (Pi.single i 1)) (s.spinConnection ψ x (e (Pi.single i 1))))
      (s.tangentCliffordFiber x (e (Pi.single i 1))
        (s.spinConnection ψ x (e (Pi.single i 1))))).re at h
  rw [Complex.re_sum]
  refine h.trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg Complex.re (s.spinorHermitianFiber_tangentClifford_in_frame x e i
    (s.spinConnection ψ x (e (Pi.single i 1))) (s.spinConnection ψ x (e (Pi.single i 1))))

end Smoothability.TangentSpinLift
