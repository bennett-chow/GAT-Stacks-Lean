/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.WeightedCenter

/-! # Compatibility of weighted coframe centers

Bijections of the nonzero-weight indices preserve the weighted mean. This
retains branch multiplicities while allowing arbitrary zero-weight entries.
A single orthogonal transformation acting on every surviving sample acts on
the resulting center; its choice need not depend continuously on parameters.
-/

noncomputable section
open scoped Matrix.Norms.L2Operator

namespace LinearIsometryEquiv
variable {n ι κ V : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [Fintype n] [DecidableEq n] in
private theorem weightedMean_eq_of_supportEquiv (w : ι → ℝ) (v : κ → ℝ)
    (B : ι → Matrix n n ℝ) (C : κ → Matrix n n ℝ)
    (e : {i // w i ≠ 0} ≃ {j // v j ≠ 0})
    (hw : ∀ i, v (e i) = w i) (hB : ∀ i, C (e i) = B i) :
    Matrix.weightedMean v C = Matrix.weightedMean w B := by
  classical
  have hw' : (∑ i, w i • B i) = ∑ i : {i // w i ≠ 0}, w i • B i :=
    Finset.sum_congr_set {i | w i ≠ 0} _ _ (fun _ _ => rfl)
      (fun i hi => by simp_all)
  have hv' : (∑ j, v j • C j) = ∑ j : {j // v j ≠ 0}, v j • C j :=
    Finset.sum_congr_set {j | v j ≠ 0} _ _ (fun _ _ => rfl)
      (fun j hj => by simp_all)
  rw [Matrix.weightedMean, Matrix.weightedMean, hw', hv', ← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [hw i, hB i]

/-- Reindexing the nonzero-weight branches preserves the center, including when
its matrix mean is singular. Zero-weight samples are unconstrained. -/
theorem weightedCoframeCenter_eq_of_supportEquiv
    (q : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) (w : ι → ℝ) (v : κ → ℝ)
    (B : ι → V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (C : κ → V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (e : {i // w i ≠ 0} ≃ {j // v j ≠ 0})
    (hw : ∀ i, v (e i) = w i) (hB : ∀ i, C (e i) = B i) :
    weightedCoframeCenter q v C = weightedCoframeCenter q w B := by
  unfold weightedCoframeCenter weightedOrthogonalCenter
  rw [weightedMean_eq_of_supportEquiv w v
    (fun i => orthogonalMatrix (q.symm.trans (B i)))
    (fun j => orthogonalMatrix (q.symm.trans (C j))) e hw (fun i => by dsimp; rw [hB i])]

/-- Postcomposition of every coframe preserves invertibility of the actual
weighted coordinate mean. -/
theorem isUnit_weightedCoframeMean_trans
    (q : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) (w : ι → ℝ)
    (B : ι → V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (hM : IsUnit (Matrix.weightedMean w (fun i => orthogonalMatrix (q.symm.trans (B i)))))
    (g : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :
    IsUnit (Matrix.weightedMean w (fun i => orthogonalMatrix (q.symm.trans ((B i).trans g)))) := by
  have he (i : ι) : q.symm.trans ((B i).trans g) = g * q.symm.trans (B i) := rfl
  simp_rw [he, orthogonalMatrix_mul]
  rw [Matrix.weightedMean, show (∑ i, w i • (orthogonalMatrix g *
      orthogonalMatrix (q.symm.trans (B i)))) = orthogonalMatrix g *
        Matrix.weightedMean w (fun i => orthogonalMatrix (q.symm.trans (B i))) by
    simp only [Matrix.weightedMean, Finset.mul_sum, Matrix.mul_smul]]
  exact (Unitary.isUnit_coe (U := Matrix.orthogonalLinearIsometryEquiv.symm g)).mul hM

/-- One orthogonal postcomposition of the entire sample family acts on its
center by the same postcomposition. -/
theorem weightedCoframeCenter_trans
    (q : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) (w : ι → ℝ)
    (B : ι → V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (hM : IsUnit (Matrix.weightedMean w (fun i => orthogonalMatrix (q.symm.trans (B i)))))
    (g : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :
    weightedCoframeCenter q w (fun i => (B i).trans g) =
      (weightedCoframeCenter q w B).trans g := by
  have he : (fun i => q.symm.trans ((B i).trans g)) =
      (fun i => g * q.symm.trans (B i) * 1) := by
    funext i
    rw [mul_one]
    rfl
  unfold weightedCoframeCenter
  rw [he, weightedOrthogonalCenter_mul_mul w _ hM, mul_one]
  rfl

/-- Overlap data on the surviving branch indices imply the actual center
transition. References may differ and need not be smooth. The same `g` acts
on every branch, and the equivalence preserves separate branch multiplicities. -/
theorem weightedCoframeCenter_eq_trans_of_supportEquiv
    (q r : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) (w : ι → ℝ) (v : κ → ℝ)
    (B : ι → V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (C : κ → V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (hM : IsUnit (Matrix.weightedMean w (fun i => orthogonalMatrix (q.symm.trans (B i)))))
    (g : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (e : {i // w i ≠ 0} ≃ {j // v j ≠ 0})
    (hw : ∀ i, v (e i) = w i) (hB : ∀ i, C (e i) = (B i).trans g) :
    weightedCoframeCenter r v C = (weightedCoframeCenter q w B).trans g := by
  have hm : IsUnit (Matrix.weightedMean v (fun j => orthogonalMatrix (q.symm.trans (C j)))) := by
    rw [weightedMean_eq_of_supportEquiv w v
      (fun i => orthogonalMatrix (q.symm.trans ((B i).trans g)))
      (fun j => orthogonalMatrix (q.symm.trans (C j))) e hw (fun i => by dsimp; rw [hB i])]
    exact isUnit_weightedCoframeMean_trans q w B hM g
  rw [weightedCoframeCenter_eq q r v C hm,
    weightedCoframeCenter_eq_of_supportEquiv q w v (fun i => (B i).trans g) C e hw hB,
    weightedCoframeCenter_trans q w B hM]

end LinearIsometryEquiv
