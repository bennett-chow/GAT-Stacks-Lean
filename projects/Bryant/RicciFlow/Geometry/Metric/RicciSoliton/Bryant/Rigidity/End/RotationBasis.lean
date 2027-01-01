/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.AngularRotation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Uniform estimates from six coordinate rotations in four dimensions

Bilinearity of the elementary skew generators expresses every orthonormal plane
rotation in terms of the six coordinate rotations. All coefficients are uniformly
bounded on pairs of unit vectors. The same statement applies to scalar derivatives
and tensor Lie derivatives, since both are linear in the generator.
-/

noncomputable section
open Module
open scoped RealInnerProductSpace

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Plane generators as a bilinear map into continuous linear endomorphisms. -/
def planeGeneratorBilinear : E →ₗ[ℝ] E →ₗ[ℝ] (E →L[ℝ] E) :=
  LinearMap.mk₂ ℝ planeGenerator
    (by intro u v w; ext z; simp [inner_add_left, add_smul, smul_add]; abel)
    (by intro c u v; ext z; simp [real_inner_smul_left, smul_sub, smul_smul, mul_comm])
    (by intro u v w; ext z; simp [inner_add_left, add_smul, smul_add]; abel)
    (by intro c u v; ext z; simp [real_inner_smul_left, smul_sub, smul_smul, mul_comm])

/-- Explicit expansion of a simple skew generator into an orthonormal coordinate
basis of rotations, with diagonal terms vanishing and transposed terms opposite. -/
theorem planeGenerator_eq_sum_basis {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (u v : E) :
    planeGenerator u v =
      ∑ i, ∑ j, (inner ℝ (e i) u * inner ℝ (e j) v) • planeGenerator (e i) (e j) := by
  let A := planeGeneratorBilinear (E := E)
  change A u v = ∑ i, ∑ j, (inner ℝ (e i) u * inner ℝ (e j) v) • A (e i) (e j)
  conv_lhs => rw [← e.sum_repr' u, ← e.sum_repr' v]
  simp only [map_sum, map_smul, LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply,
    Pi.smul_apply]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum, smul_smul, mul_comm]

/-- A linear quantity bounded on each coordinate rotation is bounded on each unit
plane generator. In dimension four the upper triangular entries are the six fields
furnished individually by Law. -/
theorem norm_rotation_action_le_of_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] F)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hL : ∀ i j : Fin n, i < j → ‖L (planeGenerator (e i) (e j))‖ ≤ δ)
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖L (planeGenerator u v)‖ ≤ (n : ℝ) ^ 2 * δ := by
  classical
  have hall (i j : Fin n) : ‖L (planeGenerator (e i) (e j))‖ ≤ δ := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hL _ _ hij
    · simpa [planeGenerator] using hδ
    · have hanti : planeGenerator (e i) (e j) = -planeGenerator (e j) (e i) := by
        ext z
        simp [planeGenerator_apply]
      simpa [hanti] using hL _ _ hji
  have hu' (i : Fin n) : ‖inner ℝ (e i) u‖ ≤ 1 := by
    simpa [hu, e.orthonormal.norm_eq_one] using norm_inner_le_norm (𝕜 := ℝ) (e i) u
  have hv' (i : Fin n) : ‖inner ℝ (e i) v‖ ≤ 1 := by
    simpa [hv, e.orthonormal.norm_eq_one] using norm_inner_le_norm (𝕜 := ℝ) (e i) v
  rw [planeGenerator_eq_sum_basis e]
  simp only [map_sum, map_smul]
  calc
    _ ≤ ∑ i : Fin n, ∑ _j : Fin n, δ := by
      apply norm_sum_le_of_le
      intro i _
      apply norm_sum_le_of_le
      intro j _
      rw [norm_smul, norm_mul]
      have hcoeff := mul_le_mul (hu' i) (hv' j) (norm_nonneg _) zero_le_one
      rw [one_mul] at hcoeff
      exact (mul_le_mul hcoeff (hall i j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp [sq, mul_assoc]

end BryantBlueprint
