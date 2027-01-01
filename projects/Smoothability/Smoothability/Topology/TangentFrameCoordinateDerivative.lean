/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentFrameGauge
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Original metric coordinates of the actual tangent covariant derivative -/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Matrix

namespace Smoothability.TangentSpinLift.SmoothFrameLiftCover

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Coordinates in the actual original metric frame are differentiable at
an interior chart point for every original differentiable tangent section. -/
theorem mdifferentiableAt_frameCoordinates (a x : M) (hx : x ∈ c.cover a)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (Y y)) x) :
    MDifferentiableAt I 𝓘(ℝ, Fin 4 → ℝ)
      (fun y i => s.metric.inner y (c.frameColumn a i y) (Y y)) x := by
  apply mdifferentiableAt_pi_space.mpr
  intro i
  have hi := ((c.contMDiffOn_frameColumn a i).contMDiffAt
    ((c.cover a).isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := (s.metric.contMDiff x).mdifferentiableAt (by simp) |>.clm_bundle_apply₂ hi hY
  rw [mdifferentiableAt_totalSpace] at h
  exact h.2

/-- The coordinates of the SAME tangent Levi-Civita derivative are exactly
dw + omega w. Both the frame and its connection matrix are the original ones. -/
theorem frameCoordinates_tangentMetricConnection (a x : M) (hx : x ∈ c.cover a)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (Y y)) x) (v : TangentSpace I x) :
    let w : M → (Fin 4 → ℝ) := fun y i =>
      s.metric.inner y (c.frameColumn a i y) (Y y)
    (fun i => s.metric.inner x (c.frameColumn a i x)
      (s.tangentMetricConnection Y x v)) =
      mvfderiv I w x v + c.frameConnectionMatrix a x v *ᵥ w x := by
  let w : M → (Fin 4 → ℝ) := fun y i =>
    s.metric.inner y (c.frameColumn a i y) (Y y)
  have hw : MDifferentiableAt I 𝓘(ℝ, Fin 4 → ℝ) w x :=
    c.mdifferentiableAt_frameCoordinates a x hx Y hY
  funext i
  have hi := ((c.contMDiffOn_frameColumn a i).contMDiffAt
    ((c.cover a).isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hfirst : s.metric.inner x
      (s.tangentMetricConnection (c.frameColumn a i) x v) (Y x) =
        -(c.frameConnectionMatrix a x v *ᵥ w x) i := by
    have h := congrArg (fun z : TangentSpace I x => s.metric.inner x z (Y x))
      (c.frameColumn_expansion a x hx (s.tangentMetricConnection (c.frameColumn a i) x v))
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] at h
    apply h.trans
    change ∑ k, c.frameConnectionMatrix a x v k i * w x k = _
    rw [Matrix.mulVec_apply_eq_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hs := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i k)
      (c.frameConnectionMatrix_transpose a x hx v)
    change c.frameConnectionMatrix a x v k i = -c.frameConnectionMatrix a x v i k at hs
    rw [hs, neg_mul]
  have hd : mvfderiv I (fun y => w y i) x v = (mvfderiv I w x v) i := by
    let L : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      (LinearMap.proj i : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
    have h := (L.hasMFDerivAt.comp x hw.hasMFDerivAt).mfderiv
    exact congrArg (fun T : TangentSpace I x →L[ℝ] ℝ => T v) h
  have h := s.tangentMetricConnection_metric x (c.frameColumn a i) Y hi hY v
  rw [hfirst] at h
  change mvfderiv I (fun y => w y i) x v = _ at h
  rw [hd] at h
  change s.metric.inner x (c.frameColumn a i x) (s.tangentMetricConnection Y x v) =
    (mvfderiv I w x v) i + (c.frameConnectionMatrix a x v *ᵥ w x) i
  linarith

end Smoothability.TangentSpinLift.SmoothFrameLiftCover
