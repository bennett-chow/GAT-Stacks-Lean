/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# First variation and bounds for inverse-Jacobian quadratic densities

The derivative of determinant at the identity is trace. In a finite-dimensional
real Hilbert space this gives the first derivative of |det A|⁻¹ ‖A* v‖².
On the half-unit operator ball, one constant controls every such quadratic
form before the vector or source field is chosen. The determinant bound is
derived from invertibility near the identity.

The determinant calculation reuses DifferentialGeometry's matrix derivative.
No Sobolev admissibility or differentiation under an integral is assumed here.
-/

section
noncomputable section
open scoped InnerProductSpace
namespace ContinuousLinearMap

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

open scoped Matrix.Norms.Elementwise in
/-- At the identity, the derivative of the determinant of an actual operator
path is the trace of its derivative. No inner product is needed. -/
theorem hasDerivAt_det_of_eq_one {A : ℝ → E →L[ℝ] E} {B : E →L[ℝ] E} {t : ℝ}
    (hA : HasDerivAt A B t) (hAt : A t = 1) :
    HasDerivAt (fun s => (A s).det) (LinearMap.trace ℝ E B.toLinearMap) t := by
  classical
  let b := Module.finBasis ℝ E
  let M : (E →L[ℝ] E) →L[ℝ] Matrix (Fin (Module.finrank ℝ E))
      (Fin (Module.finrank ℝ E)) ℝ :=
    ((LinearMap.toMatrix b b).toLinearMap.comp
      (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have hM : HasDerivAt (fun s => M (A s)) (M B) t :=
    M.hasFDerivAt.comp_hasDerivAt t hA
  have hdet := DifferentialGeometry.Integral.Measure.hasDerivAt_det_eq_trace_adjugate_mul
    (fun s => M (A s)) (M B) t
    (fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j)
  have hMt : M (A t) = 1 := by simp [M, hAt]
  simp only [hMt, Matrix.adjugate_one, one_mul] at hdet
  change HasDerivAt
    (fun s => (LinearMap.toMatrix b b (A s).toLinearMap).det)
    (LinearMap.toMatrix b b B.toLinearMap).trace t at hdet
  simpa only [LinearMap.det_toMatrix, ← LinearMap.trace_eq_matrix_trace ℝ b,
    ContinuousLinearMap.det] using hdet

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The scalar inverse-Jacobian energy density has the expected stress-energy
first derivative at the identity. This is a pointwise statement for an actual
operator path, including the absolute determinant used in change of variables. -/
theorem hasDerivAt_inv_abs_det_mul_adjoint_norm_sq_of_eq_one
    {A : ℝ → E →L[ℝ] E} {B : E →L[ℝ] E} {t : ℝ}
    (hA : HasDerivAt A B t) (hAt : A t = 1) (v : E) :
    HasDerivAt (fun s => |(A s).det|⁻¹ * ‖(A s).adjoint v‖ ^ 2)
      (2 * ⟪v, B.adjoint v⟫_ℝ - LinearMap.trace ℝ E B.toLinearMap * ‖v‖ ^ 2) t := by
  have hd := hasDerivAt_det_of_eq_one hA hAt
  have hdet : (A t).det = 1 := by simp [hAt, ContinuousLinearMap.det]
  have habs : HasDerivAt (fun s => |(A s).det|)
      (LinearMap.trace ℝ E B.toLinearMap) t := by
    simpa only [one_mul, Function.comp_def] using
      (hasDerivAt_abs_pos (by rw [hdet]; norm_num)).comp t hd
  have hinv := habs.inv (by rw [hdet]; norm_num)
  let adj : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hadj : HasDerivAt (fun s => (A s).adjoint) B.adjoint t :=
    adj.hasFDerivAt.comp_hasDerivAt t hA
  have hv : HasDerivAt (fun s => (A s).adjoint v) (B.adjoint v) t := by
    simpa only [map_zero, add_zero] using hadj.clm_apply (hasDerivAt_const t v)
  have hdetone : (1 : E →L[ℝ] E).det = 1 := by simp [ContinuousLinearMap.det]
  have h := hinv.mul hv.norm_sq
  change HasDerivAt (fun s => |(A s).det|⁻¹ * ‖(A s).adjoint v‖ ^ 2) _ t at h
  simpa only [Pi.mul_apply, Pi.inv_apply, hdet, abs_one, one_pow, div_one, inv_one, hAt,
    adjoint_one, one_apply_eq_self, hdetone, one_mul, neg_mul,
    sub_eq_add_neg, add_comm] using h

end ContinuousLinearMap
end

end

section
noncomputable section

open Function Metric Set
open scoped ContDiff InnerProductSpace NNReal

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

open scoped Matrix.Norms.Elementwise in
private theorem sourceDensity_contDiff_det :
    ContDiff ℝ 1 (fun A : E →L[ℝ] E => A.det) := by
  classical
  let e := stdOrthonormalBasis ℝ E
  let M (A : E →L[ℝ] E) := LinearMap.toMatrix e.toBasis e.toBasis A.toLinearMap
  have hcoord (A : E →L[ℝ] E) (i j : Fin (Module.finrank ℝ E)) :
      M A i j = ⟪e i, A (e j)⟫_ℝ := by
    simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rfl
  have hM : ContDiff ℝ 1 M := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp_rw [hcoord]
    exact contDiff_const.inner ℝ (contDiff_id.clm_apply contDiff_const)
  have hdet := (Matrix.contDiff_det (𝕜 := ℝ) (n := 1)).comp hM
  simpa only [M, Function.comp_def, LinearMap.det_toMatrix,
    ContinuousLinearMap.det] using hdet

private theorem sourceDensity_det_ne_zero
    (A : E →L[ℝ] E) (hA : ‖A - 1‖ ≤ (1 / 2 : ℝ)) : A.det ≠ 0 := by
  have hsmall : ‖1 - A‖ < 1 := by
    rw [norm_sub_rev]
    exact hA.trans_lt (by norm_num)
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit (Units.oneSub (1 - A) hsmall)
  have he : (e : E →L[ℝ] E) = A := by
    ext x
    change (1 - (1 - A)) x = A x
    rw [sub_sub_cancel]
  rw [← he]
  exact e.toLinearEquiv.isUnit_det'.ne_zero

/-- On the fixed half-unit operator ball, one constant controls the change of
all inverse-Jacobian quadratic densities. The constant precedes A and v. -/
theorem exists_inv_abs_det_adjoint_norm_sq_sub_le :
    ∃ C : ℝ≥0, ∀ (A : E →L[ℝ] E), ‖A - 1‖ ≤ (1 / 2 : ℝ) → ∀ v : E,
      |(|A.det|⁻¹ * ‖A.adjoint v‖ ^ 2 - ‖v‖ ^ 2)| ≤
        (C : ℝ) * ‖A - 1‖ * ‖v‖ ^ 2 := by
  let S : Set (E →L[ℝ] E) := closedBall 1 (1 / 2)
  let Q (A : E →L[ℝ] E) : E →L[ℝ] E := |A.det|⁻¹ • (A ∘L A.adjoint)
  have hdet : ∀ A ∈ S, A.det ≠ 0 := by
    intro A hA
    apply sourceDensity_det_ne_zero A
    simpa only [S, mem_closedBall, dist_eq_norm] using hA
  have hscalar : ContDiffOn ℝ 1 (fun A : E →L[ℝ] E => |A.det|⁻¹) S := by
    exact (sourceDensity_contDiff_det.contDiffOn.abs hdet).inv
      (fun A hA => abs_ne_zero.mpr (hdet A hA))
  let adj : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hadj : ContDiff ℝ 1 (fun A : E →L[ℝ] E => A.adjoint) := adj.contDiff
  have hQ : ContDiffOn ℝ 1 Q S :=
    hscalar.smul (contDiff_id.clm_comp hadj).contDiffOn
  obtain ⟨C, hC⟩ := hQ.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (1 : E →L[ℝ] E) (1 / 2)) (isCompact_closedBall _ _)
  have hQone : Q 1 = 1 := by
    dsimp only [Q]
    rw [adjoint_one]
    simp [ContinuousLinearMap.det, ContinuousLinearMap.one_def]
  have hone : (1 : E →L[ℝ] E) ∈ S := mem_closedBall_self (by norm_num)
  refine ⟨C, ?_⟩
  intro A hA v
  have hAS : A ∈ S := by
    simpa only [S, mem_closedBall, dist_eq_norm] using hA
  have hnorm : ‖Q A - 1‖ ≤ (C : ℝ) * ‖A - 1‖ := by
    simpa only [dist_eq_norm, hQone] using hC.dist_le_mul A hAS 1 hone
  have hquad : ⟪v, Q A v⟫_ℝ = |A.det|⁻¹ * ‖A.adjoint v‖ ^ 2 := by
    change ⟪v, |A.det|⁻¹ • A (A.adjoint v)⟫_ℝ = _
    rw [real_inner_smul_right, ← A.adjoint_inner_left (A.adjoint v) v,
      real_inner_self_eq_norm_sq]
  have hdiff : |A.det|⁻¹ * ‖A.adjoint v‖ ^ 2 - ‖v‖ ^ 2 =
      ⟪v, (Q A - 1) v⟫_ℝ := by
    rw [sub_apply, one_apply_eq_self, inner_sub_right, hquad,
      real_inner_self_eq_norm_sq]
  rw [hdiff]
  calc
    |⟪v, (Q A - 1) v⟫_ℝ| ≤ ‖v‖ * ‖(Q A - 1) v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖Q A - 1‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((Q A - 1).le_opNorm v) (norm_nonneg v)
    _ ≤ ‖v‖ * (((C : ℝ) * ‖A - 1‖) * ‖v‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)) (norm_nonneg v)
    _ = (C : ℝ) * ‖A - 1‖ * ‖v‖ ^ 2 := by ring

/-- One constant depending only on the ambient finite-dimensional Hilbert
space controls every parameter difference quotient with an actual operator
error bounded by `|t| L ≤ 1/2`. No determinant lower bound is assumed. -/
theorem exists_inv_abs_det_adjoint_density_quotient_bound :
    ∃ C : ℝ≥0, ∀ (L : ℝ≥0) (t : ℝ), t ≠ 0 → |t| * (L : ℝ) ≤ 1 / 2 →
      ∀ (A : E →L[ℝ] E), ‖A - 1‖ ≤ |t| * (L : ℝ) → ∀ v : E,
        |(|A.det|⁻¹ * ‖A.adjoint v‖ ^ 2 - ‖v‖ ^ 2) / t| ≤
          ((C * L : ℝ≥0) : ℝ) * ‖v‖ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_inv_abs_det_adjoint_norm_sq_sub_le (E := E)
  refine ⟨C, ?_⟩
  intro L t ht hsmall A hA v
  have hbase := hC A (hA.trans hsmall) v
  have hprod : |(|A.det|⁻¹ * ‖A.adjoint v‖ ^ 2 - ‖v‖ ^ 2)| ≤
      (C : ℝ) * (|t| * (L : ℝ)) * ‖v‖ ^ 2 :=
    hbase.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA C.coe_nonneg) (sq_nonneg _))
  rw [abs_div]
  apply (div_le_iff₀ (abs_pos.mpr ht)).mpr
  calc
    |(|A.det|⁻¹ * ‖A.adjoint v‖ ^ 2 - ‖v‖ ^ 2)| ≤
        (C : ℝ) * (|t| * (L : ℝ)) * ‖v‖ ^ 2 := hprod
    _ = ((C * L : ℝ≥0) : ℝ) * ‖v‖ ^ 2 * |t| := by
      rw [NNReal.coe_mul]
      ring

end ContinuousLinearMap

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The actual spatial derivative at the SAME inverse point satisfies the
uniform density-difference-quotient bound for every small source perturbation.
The constant is chosen before the field, source homeomorphism, parameter and point. -/
theorem exists_uniform_source_density_quotient_bound :
    ∃ C : ℝ≥0, ∀ {X : E → E} {L : ℝ≥0}, ContDiff ℝ 1 X → LipschitzWith L X →
      ∀ (t : ℝ), t ≠ 0 → |t| * (L : ℝ) ≤ 1 / 2 →
      ∀ (Φ : E ≃ₜ E), (∀ x, Φ x = x + t • X x) → ∀ y v : E,
        let A := fderiv ℝ (Φ : E → E) (Φ.symm y)
        |(|A.det|⁻¹ * ‖A.adjoint v‖ ^ 2 - ‖v‖ ^ 2) / t| ≤
          ((C * L : ℝ≥0) : ℝ) * ‖v‖ ^ 2 := by
  obtain ⟨C, hC⟩ :=
    ContinuousLinearMap.exists_inv_abs_det_adjoint_density_quotient_bound (E := E)
  refine ⟨C, ?_⟩
  intro X L hX hLip t ht hsmall Φ hΦ y v
  have hfun : (Φ : E → E) = fun x => x + t • X x := funext hΦ
  have hD : fderiv ℝ (Φ : E → E) (Φ.symm y) =
      ContinuousLinearMap.id ℝ E + t • fderiv ℝ X (Φ.symm y) := by
    rw [hfun]
    exact ((hasFDerivAt_id (Φ.symm y)).add
      ((hX.differentiable_one (Φ.symm y)).hasFDerivAt.const_smul t)).fderiv
  apply hC L t ht hsmall _ ?_ v
  rw [hD]
  change ‖(1 : E →L[ℝ] E) + t • fderiv ℝ X (Φ.symm y) - 1‖ ≤ _
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hLip) (abs_nonneg t)

end Homeomorph

end

end
