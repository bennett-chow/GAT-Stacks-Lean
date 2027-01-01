/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentMetricConnection
public import Smoothability.Topology.TangentSmoothFrameCover
public import Smoothability.Topology.SmoothIntrinsicFrameCoordinates
public import Mathlib.Algebra.Lie.Classical

/-! # Connection coefficients in the original smooth principal frame

Columns are extended by zero only to supply ordinary sections to the connection.
Their smoothness and the coefficient identities are asserted on the original open cover.
-/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Matrix

namespace Smoothability.TangentSpinLift.SmoothFrameLiftCover

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The actual frame column on its open set, with zero elsewhere. -/
@[expose] def frameColumn (a : M) (j : Fin 4) (x : M) : TangentSpace I x := by
  classical
  exact if hx : x ∈ c.cover a then
    s.projectedFrameAt (c.localSection a ⟨x, hx⟩) x
      (c.localSection_proj a ⟨x, hx⟩) (Pi.single j 1)
  else 0

/-- On the original open set this is exactly its projected principal column. -/
theorem frameColumn_on (a : M) (j : Fin 4) (x : M) (hx : x ∈ c.cover a) :
    c.frameColumn a j x = s.projectedFrameAt (c.localSection a ⟨x, hx⟩) x
      (c.localSection_proj a ⟨x, hx⟩) (Pi.single j 1) := by
  simp only [frameColumn, dite_eq_left hx]

/-- Zero extension does not claim smoothness across the boundary of the open set. -/
theorem contMDiffOn_frameColumn (a : M) (j : Fin 4) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (c.frameColumn a j x)) (c.cover a) := by
  have h : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x : c.cover a => TotalSpace.mk' F x.val (c.frameColumn a j x.val)) := by
    apply (c.frame_smooth a j).congr
    intro x
    rw [c.frameColumn_on a j x.val x.property]
    exact s.projectedFrameAt_evaluation _ _ _ _
  intro x hx
  exact ((contMDiffAt_subtype_iff (I := I) (I' := I.prod 𝓘(ℝ, F))
    (f := fun y : M => TotalSpace.mk' F y (c.frameColumn a j y))
    (x := (⟨x, hx⟩ : c.cover a))).mp (h ⟨x, hx⟩)).contMDiffWithinAt

/-- Original metric orthonormality is derived from the actual quadratic frame. -/
theorem frameColumn_inner (a x : M) (hx : x ∈ c.cover a) (i j : Fin 4) :
    s.metric.inner x (c.frameColumn a i x) (c.frameColumn a j x) =
      (Pi.single j (1 : ℝ) : Fin 4 → ℝ) i := by
  rw [c.frameColumn_on a i x hx, c.frameColumn_on a j x hx]
  exact bilin_positiveCliffordFrame_coordinate (s.metric.inner x).toBilinForm
    (s.metric.symm x) (s.projectedFrameAt (c.localSection a ⟨x, hx⟩) x
      (c.localSection_proj a ⟨x, hx⟩)) i (Pi.single j 1)

/-- Coefficients of the original Levi-Civita derivative in this actual frame. -/
@[expose] def frameConnectionMatrix (a x : M) (v : TangentSpace I x) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => s.metric.inner x (c.frameColumn a i x)
    (s.tangentMetricConnection (c.frameColumn a j) x v)

/-- The original metric product rule forces these actual coefficients to be skew. -/
theorem frameConnectionMatrix_transpose (a x : M) (hx : x ∈ c.cover a)
    (v : TangentSpace I x) :
    (c.frameConnectionMatrix a x v).transpose = -c.frameConnectionMatrix a x v := by
  ext i j
  have hi := ((c.contMDiffOn_frameColumn a i).contMDiffAt
    ((c.cover a).isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hj := ((c.contMDiffOn_frameColumn a j).contMDiffAt
    ((c.cover a).isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have heq : (fun y => s.metric.inner y (c.frameColumn a i y) (c.frameColumn a j y))
      =ᶠ[nhds x] (fun _ => (Pi.single j (1 : ℝ) : Fin 4 → ℝ) i) :=
    Filter.eventuallyEq_of_mem ((c.cover a).isOpen.mem_nhds hx)
      (fun y hy => c.frameColumn_inner a y hy i j)
  have hd : mvfderiv I
      (fun y => s.metric.inner y (c.frameColumn a i y) (c.frameColumn a j y)) x = 0 := by
    have h := heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ))
    rw [mfderiv_const, ContinuousLinearMap.comp_zero] at h
    simp only [mvfderiv, h, ContinuousLinearMap.comp_zero]
  have h := s.tangentMetricConnection_metric x
    (c.frameColumn a i) (c.frameColumn a j) hi hj v
  rw [hd, zero_apply,
    s.metric.symm x (s.tangentMetricConnection (c.frameColumn a i) x v)
      (c.frameColumn a j x)] at h
  change s.metric.inner x (c.frameColumn a j x)
    (s.tangentMetricConnection (c.frameColumn a i) x v) =
      -s.metric.inner x (c.frameColumn a i x)
        (s.tangentMetricConnection (c.frameColumn a j) x v)
  linarith

/-- Each original coefficient is continuous and real-linear in the actual direction. -/
@[expose] def frameConnectionLinear (a x : M) :
    TangentSpace I x →L[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (s.metric.inner x (c.frameColumn a i x)).comp
      (s.tangentMetricConnection (c.frameColumn a j) x)

/-- Bundling leaves the original coefficient formula unchanged. -/
theorem frameConnectionLinear_apply (a x : M) (v : TangentSpace I x) :
    c.frameConnectionLinear a x v = c.frameConnectionMatrix a x v := rfl

/-- The original connection form takes values in the actual orthogonal Lie algebra. -/
@[expose] def frameConnectionSkew (a x : M) (hx : x ∈ c.cover a) :
    TangentSpace I x →L[ℝ] LieAlgebra.Orthogonal.so (Fin 4) ℝ :=
  (c.frameConnectionLinear a x).codRestrict
    (LieAlgebra.Orthogonal.so (Fin 4) ℝ).toSubmodule fun v =>
      (LieAlgebra.Orthogonal.mem_so (Fin 4) ℝ _).mpr
        (c.frameConnectionMatrix_transpose a x hx v)

/-- Restriction to skew matrices retains the same matrix and tangent direction. -/
theorem frameConnectionSkew_apply (a x : M) (hx : x ∈ c.cover a)
    (v : TangentSpace I x) :
    (c.frameConnectionSkew a x hx v : Matrix (Fin 4) (Fin 4) ℝ) =
      c.frameConnectionMatrix a x v := rfl

end Smoothability.TangentSpinLift.SmoothFrameLiftCover
