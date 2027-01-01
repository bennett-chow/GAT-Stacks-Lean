import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product
import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.BusemannBasic
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Euclidean factor coordinates as intrinsic Busemann functions of the metric product. -/
noncomputable section
open Filter Metric WithLp
open scoped Topology NNReal InnerProductSpace
namespace DifferentialGeometry.Geometry.Topology

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The line parallel to a fixed unit vector in the Euclidean factor. -/
def euclideanFactorLine (e : X ≃ᵢ WithLp 2 (E × Y)) (v : E) (y : Y) (t : ℝ) : X :=
  e.symm (toLp 2 (t • v, y))

theorem isometry_euclideanFactorLine (e : X ≃ᵢ WithLp 2 (E × Y)) {v : E} (hv : ‖v‖ = 1)
    (y : Y) : Isometry (euclideanFactorLine e v y) := by
  apply Isometry.of_dist_eq
  intro s t
  rw [euclideanFactorLine, euclideanFactorLine, e.symm.dist_eq]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [prod_dist_sq_eq_of_L2]
  change dist (s • v) (t • v) ^ 2 + dist y y ^ 2 = dist s t ^ 2
  rw [dist_self, zero_pow (by norm_num : 2 ≠ 0), add_zero, dist_eq_norm, ← sub_smul,
    norm_smul, hv, mul_one, Real.dist_eq, Real.norm_eq_abs]

/-- Every scalar linear projection of the Euclidean factor onto a unit direction is
the intrinsic Busemann function for the corresponding line, based at any transverse point. -/
theorem busemann_euclideanFactorLine (e : X ≃ᵢ WithLp 2 (E × Y)) {v : E} (hv : ‖v‖ = 1)
    (y : Y) (x : X) :
    busemann (fun t : ℝ≥0 => euclideanFactorLine e v y t) x = ⟪(e x).fst, v⟫_ℝ := by
  let γ := euclideanFactorLine e v y
  let c (t : ℝ≥0) := γ t
  let a := ⟪(e x).fst, v⟫_ℝ
  let C := ‖(e x).fst‖ ^ 2 + dist (e x).snd y ^ 2
  let b (n : ℕ) := busemannApprox c n x
  have hiso : Isometry c := (isometry_euclideanFactorLine e hv y).comp NNReal.isometry_coe
  have hb : Tendsto b atTop (𝓝 (busemann c x)) :=
    (tendsto_busemannApprox hiso x).comp tendsto_natCast_atTop_atTop
  have hsq (n : ℕ) : dist x (γ n) ^ 2 = (n : ℝ) ^ 2 - 2 * n * a + C := by
    rw [← e.dist_eq]
    change dist (e x) (e (e.symm (toLp 2 ((n : ℝ) • v, y)))) ^ 2 = _
    rw [e.apply_symm_apply, prod_dist_sq_eq_of_L2]
    change dist (e x).fst ((n : ℝ) • v) ^ 2 + dist (e x).snd y ^ 2 = _
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right, norm_smul, hv, mul_one,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    dsimp [C, a]; ring
  have hident (n : ℕ) (hn : n ≠ 0) :
      b n = a + (b n ^ 2 - C) / 2 * (n : ℝ)⁻¹ := by
    have hd : b n = (n : ℝ) - dist x (γ n) := by simp [b, c, busemannApprox]
    rw [hd]
    field_simp [Nat.cast_ne_zero.mpr hn]
    nlinarith [hsq n]
  have hzero : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h₀ := ((((hb.pow 2).sub_const C).div_const 2).mul hzero).const_add a
  have h₁ : Tendsto b atTop (𝓝 a) := by
    apply (show Tendsto (fun n : ℕ => a + (b n ^ 2 - C) / 2 * (n : ℝ)⁻¹) atTop (𝓝 a) from
      by simpa only [mul_zero, add_zero] using h₀).congr'
    filter_upwards [eventually_ne_atTop 0] with n hn using (hident n hn).symm
  exact tendsto_nhds_unique hb h₁

end DifferentialGeometry.Geometry.Topology
