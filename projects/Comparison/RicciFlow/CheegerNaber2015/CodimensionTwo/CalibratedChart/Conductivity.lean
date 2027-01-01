import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Normed
import DifferentialGeometry.Analysis.Elliptic.MetricExtension.GramDensity
import DifferentialGeometry.External.DeGiorgi.EllipticCoefficients

/-! The metric conductivity approaches the identity in Euclidean operator norm. -/
noncomputable section
open Set Filter Metric Matrix
open scoped Topology Matrix.Norms.Elementwise
namespace DifferentialGeometry
local notation:max "Mat" d:arg => Matrix (Fin d) (Fin d) ℝ
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)

/-- The weighted inverse metric also controls its action in every direction when the metric
entries are uniformly close to the identity in an orthonormal frame. -/
theorem exists_conductivity_tolerance (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ G : Mat d,
      (∀ i j, |G i j - (1 : Mat d) i j| < δ) → ∀ v : Euc d,
      ‖DeGiorgi.matMulE (Real.sqrt G.det • G⁻¹) v - v‖ ≤ ε * ‖v‖ := by
  let A (G : Mat d) := Real.sqrt G.det • G⁻¹
  have hc : ContinuousAt A (1 : Mat d) := by
    have hi : ContinuousAt (fun G : Mat d => G⁻¹) 1 := continuousAt_matrix_inv 1 (by
      simpa only [Matrix.det_one, Ring.inverse_eq_inv'] using
        (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)))
    exact (Real.continuous_sqrt.comp continuous_id.matrix_det).continuousAt.smul hi
  let T : Mat d →ₗ[ℝ] (Euc d →L[ℝ] Euc d) := 
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  have hT : Continuous T := T.continuous_of_finiteDimensional
  have hAT := hT.continuousAt.comp hc
  obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp hAT ε hε
  refine ⟨δ,hδ,fun G hG v => ?_⟩
  have hdist : dist G (1 : Mat d) < δ := (dist_pi_lt_iff hδ).mpr fun i =>
    (dist_pi_lt_iff hδ).mpr fun j => hG i j
  have he := H hdist
  have hone : A 1 = 1 := by simp [A]
  have hop : ‖T (A G) - T 1‖ < ε := by
    simpa only [Function.comp_apply, hone, dist_eq_norm] using he
  have h₁ : T 1 v = v := by
    change DeGiorgi.matMulE (1 : Mat d) v = v
    ext i; simp only [DeGiorgi.matMulE_apply, Matrix.one_mulVec]
  calc
    ‖DeGiorgi.matMulE (A G) v - v‖ = ‖(T (A G) - T 1) v‖ := by
      rw [_root_.sub_apply, h₁]; rfl
    _ ≤ ‖T (A G) - T 1‖ * ‖v‖ := (T (A G) - T 1).le_opNorm v
    _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right hop.le (norm_nonneg _)

end DifferentialGeometry
