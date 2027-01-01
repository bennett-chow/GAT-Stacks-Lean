import Continuation.SpinCCompatibility.CoframeCompatibility
import Continuation.SpinCCompatibility.NativeLocalCompatibility
import Continuation.SpinCCompatibility.Donor.NativeConnection4
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Actual Levi-Civita tangent forms for the genuine SpinC cocycle -/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "RMat" => Matrix (Fin 4) (Fin 4) ℝ

/-- Continuous matrix realization in the same Euclidean tangent model. -/
def tangentMatrix : RMat ≃L[ℝ] (V →L[ℝ] V) :=
  (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

theorem tangentMatrix_apply (B : RMat) (v : Fin 4 → ℝ) :
    tangentMatrix B (WithLp.toLp 2 v) = WithLp.toLp 2 (B *ᵥ v) := rfl

theorem realEndMatrix_tangentMatrix (B : RMat) :
    Spin4.realEndMatrix (tangentMatrix B) = B := by
  ext i j
  change (B *ᵥ Pi.single j 1) i = B i j
  simp

theorem tangentMatrix_realEndMatrix (T : V →L[ℝ] V) :
    tangentMatrix (Spin4.realEndMatrix T) = T := by
  apply ContinuousLinearMap.coe_injective
  exact Spin4.realEndMatrix_toEuclideanLin T

theorem realEndMatrix_injective : Function.Injective Spin4.realEndMatrix := by
  intro S T h
  rw [← tangentMatrix_realEndMatrix S, ← tangentMatrix_realEndMatrix T, h]

theorem tangentMatrix_comp (B C : RMat) :
    tangentMatrix (B * C) = (tangentMatrix B).comp (tangentMatrix C) :=
  (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).map_mul B C

theorem tangentMatrix_skew {B : RMat} (hB : B.transpose = -B) :
    tangentMatrix B ∈ skewAdjoint.submodule ℝ (V →L[ℝ] V) := by
  change star (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) B) =
    -Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) B
  rw [← map_star, ← map_neg]
  congr 1

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The actual original metric connection coefficients in the donor tangent model. -/
def tangentForm (a x : M) : TangentSpace I x →L[ℝ] (V →L[ℝ] V) :=
  tangentMatrix.toContinuousLinearMap.comp (c.frameConnectionLinear a x)

theorem tangentForm_apply (a x : M) (v : TangentSpace I x) :
    tangentForm c a x v = tangentMatrix (c.frameConnectionMatrix a x v) := rfl

theorem tangentForm_skew (a x : M) (hx : x ∈ c.cover a) (v : TangentSpace I x) :
    tangentForm c a x v ∈ skewAdjoint.submodule ℝ (V →L[ℝ] V) :=
  tangentMatrix_skew (c.frameConnectionMatrix_transpose a x hx v)

/-- Coframe coordinates are the original metric pairings with the actual frame. -/
theorem metricCoframe_coordinate (a x : M) (hx : x ∈ c.cover a)
    (v : TangentSpace I x) (i : Fin 4) :
    metricCoframe c a x v i = s.metric.inner x (c.frameColumn a i x) v := by
  rw [metricCoframe_apply c a x hx, c.frameColumn_on a i x hx]
  exact bilin_positiveCliffordFrame_inverse_coordinate
    (s.metric.inner x).toBilinForm (s.metric.symm x) _ v i

/-- The genuine tangent transition is exactly the original cross-frame matrix. -/
theorem tangentTransition_eq (a b x : M) (hx : x ∈ c.cover a ⊓ c.cover b) :
    Spin4.spinCTangentCLM ((spinCCocycle c).transition a b x) =
      tangentMatrix (c.frameChangeMatrix a b x) := by
  apply realEndMatrix_injective
  rw [realEndMatrix_tangentMatrix]
  ext i j
  have h := spinCCocycle_matchesCoframes c a b x hx
  have h' := congrArg (fun e => e (EuclideanSpace.single j 1)) h
  change Spin4.spinCTangentCLM ((spinCCocycle c).transition a b x)
    (EuclideanSpace.single j 1) = _ at h'
  change Spin4.spinCTangentCLM ((spinCCocycle c).transition a b x)
    (EuclideanSpace.single j 1) i = _
  rw [h']
  change metricCoframe c b x
    (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm
      (EuclideanSpace.single j 1)) i = _
  rw [metricCoframe_symm_single c a x hx.1, metricCoframe_coordinate c b x hx.2]
  rfl

/-- Differentiability of each entry comes from the original smooth metric and frame fields. -/
theorem mdifferentiableAt_frameChange_entry (a b x : M)
    (hx : x ∈ c.cover a ⊓ c.cover b) (i j : Fin 4) :
    MDifferentiableAt I 𝓘(ℝ) (fun y => c.frameChangeMatrix a b y i j) x := by
  have hb := (c.contMDiffOn_frameColumn b i).contMDiffAt
    ((c.cover b).isOpen.mem_nhds hx.2)
  have ha := (c.contMDiffOn_frameColumn a j).contMDiffAt
    ((c.cover a).isOpen.mem_nhds hx.1)
  have h := (s.metric.contMDiff x).clm_bundle_apply₂ hb ha
  exact (contMDiffAt_totalSpace.mp h).2.mdifferentiableAt (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Differentiability of the actual transition matrix on its overlap. -/
theorem mdifferentiableAt_frameChange (a b x : M)
    (hx : x ∈ c.cover a ⊓ c.cover b) :
    MDifferentiableAt I 𝓘(ℝ, RMat) (c.frameChangeMatrix a b) x := by
  apply mdifferentiableAt_pi_space.mpr
  intro i
  apply mdifferentiableAt_pi_space.mpr
  exact mdifferentiableAt_frameChange_entry c a b x hx i

end Smoothability.SpinSpinCCompatibility
