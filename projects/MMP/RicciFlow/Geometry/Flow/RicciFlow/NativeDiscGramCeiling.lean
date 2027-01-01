/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscDelayedTensor

/-! # Real Gram trace from lower quadratic and determinant bounds -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open Matrix

/-- Real trace control in any dimension, including dimension zero.
The lower bound is given on vectors, without choosing eigenvectors as input. -/
def nativeDiscGramCeilingContract : Prop :=
  ∀ {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (c : ℝ), G.PosDef → 0 < c →
    (∀ v : Fin d → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G *ᵥ v)) →
    c ^ (d - 1) * (∑ i, G i i) ≤ d * G.det

/-- Apply the lower comparison to each eigenvector and take
the product over the complementary indices before summing. -/
theorem native_disc_gram_ceiling : nativeDiscGramCeilingContract := by
  intro d G c hG hc hlo
  let z := hG.isHermitian.eigenvalues
  have hz (i) : c ≤ z i := by
    let v : Fin d → ℝ := hG.isHermitian.eigenvectorBasis i
    have hv : v ≠ 0 := by
      intro h
      apply hG.isHermitian.eigenvectorBasis.toBasis.ne_zero i
      ext j
      exact congrFun h j
    have hp : 0 < v ⬝ᵥ v :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (v j))
        (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
    have hx : G *ᵥ v = z i • v := hG.isHermitian.mulVec_eigenvectorBasis i
    have h := hlo v
    rw [hx, dotProduct_smul, smul_eq_mul] at h
    exact le_of_mul_le_mul_right h hp
  have he : G.det = ∏ j, z j := by
    simpa only [z, RCLike.ofReal_real_eq_id, id_eq] using hG.isHermitian.det_eq_prod_eigenvalues
  have ht : (∑ j, G j j) = ∑ j, z j := by
    simpa only [z, RCLike.ofReal_real_eq_id, id_eq, Matrix.trace, Matrix.diag_apply] using
      hG.isHermitian.trace_eq_sum_eigenvalues
  rw [ht, Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin d, G.det := by
      apply Finset.sum_le_sum
      intro i hi
      have h : c ^ (d - 1) ≤ ∏ j ∈ Finset.univ.erase i, z j := by
        have h' := Finset.prod_le_prod₀ (s := Finset.univ.erase i)
          (f := fun _ => c) (g := z) (fun _ _ => hc.le) (fun j _ => hz j)
        simpa only [Finset.prod_const, Finset.card_erase_of_mem hi, Finset.card_univ,
          Fintype.card_fin] using h'
      rw [he, ← Finset.mul_prod_erase _ z hi, mul_comm _ (z i)]
      exact mul_le_mul_of_nonneg_left h (hc.le.trans (hz i))
    _ = _ := by simp

end DifferentialGeometry.PDE.RicciFlow
end
