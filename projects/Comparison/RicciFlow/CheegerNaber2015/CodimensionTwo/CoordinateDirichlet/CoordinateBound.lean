import RicciFlow.CheegerNaber2015.CodimensionTwo.CoordinateDirichlet.CoordinateSolutions
import DifferentialGeometry.Analysis.Elliptic.Euclidean.DivergenceMaximumPrinciple

/-! Source-independent supremum bound for each actual coordinate Dirichlet solution. -/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace DeGiorgi
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
variable {d : ℕ} [NeZero d]
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

theorem abs_le_of_coordinate_dirichlet_boundary
    (B : SmoothEllipticBilinearForm d (univ : Set (Euc d))) {R : ℝ} (hR : 0 < R)
    {v : Euc d → ℝ} (j : Fin d) (hv : ContDiffOn ℝ ∞ v (ball 0 R))
    (hc : ContinuousOn v (closedBall 0 R)) (hb : ∀ x ∈ sphere 0 R, v x = x j)
    (hdiv : ∀ x ∈ ball (0 : Euc d) R, (∑ i, fderiv ℝ
      (fun z => matMulE (B.a z) (smoothGradField v z) i) x (EuclideanSpace.single i 1)) = 0) :
    ∀ x ∈ closedBall (0 : Euc d) R, |v x| ≤ R := by
  have hcl := closure_ball (0 : Euc d) hR.ne'
  have hfr := frontier_ball (0 : Euc d) hR.ne'
  have bd (x : Euc d) (hx : x ∈ sphere 0 R) : |v x| ≤ R := by
    rw [hb x hx]
    simpa only [← Real.norm_eq_abs, ← mem_sphere_zero_iff_norm.mp hx] using PiLp.norm_apply_le x j
  have aux (w : Euc d → ℝ) (hw : ContDiffOn ℝ ∞ w (ball 0 R))
      (hcw : ContinuousOn w (closedBall 0 R))
      (hwbd : ∀ x ∈ sphere 0 R, w x ≤ R)
      (hwd : ∀ x ∈ ball (0 : Euc d) R, (∑ i, fderiv ℝ
        (fun z => matMulE (B.a z) (smoothGradField w z) i) x (EuclideanSpace.single i 1)) = 0) :
      ∀ x ∈ closedBall (0 : Euc d) R, w x ≤ R := by
    rw [← hcl]
    apply le_of_divergence_matMulE_smoothGradField_nonneg_of_le_frontier B hR.le hcl.subset
      (hcw.mono hcl.subset)
    · intro x hx
      exact ((hw x (interior_subset hx)).contDiffAt
        (isOpen_ball.mem_nhds (interior_subset hx))).of_le (by norm_cast)
    · exact fun x hx => (hwd x (interior_subset hx)).ge
    · rwa [hfr]
  have hpos := aux v hv hc (fun x hx => (le_abs_self _).trans (bd x hx)) hdiv
  have hneg := aux (fun x => -v x) hv.neg hc.neg (fun x hx => (neg_le_abs _).trans (bd x hx)) (by
    intro x hx
    have he (i : Fin d) : (fun z => matMulE (B.a z) (smoothGradField (fun y => -v y) z) i) =
        fun z => -(matMulE (B.a z) (smoothGradField v z) i) := by
      funext z
      simp [matMulE_apply, Matrix.mulVec, dotProduct, smoothGradField, fderiv_fun_neg]
    simp_rw [he, fderiv_fun_neg, neg_apply, Finset.sum_neg_distrib, hdiv x hx,
      neg_zero])
  exact fun x hx => abs_le.mpr ⟨by linarith [hneg x hx], hpos x hx⟩

end DeGiorgi
