import RicciFlow.CheegerNaber2015.HarmonicRadius.ChartDistance
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.HarmonicGradient

/-! Interior ambient-distance control from the pullback on an embedded disk. -/
noncomputable section
open Set Manifold Metric Bundle
open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
namespace DifferentialGeometry
open DifferentialGeometry.Geometry Geometry.Riemannian
variable {n : ℕ}
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] {g : SmoothRiemannianMetric (𝓡 n) M}
  {Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (Euc n) M ∞} {r m L : ℝ}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem embedded_disk_edist_le (hs : ball (0 : Euc n) r ⊆ Φ.source)
    (hE : HarmonicRadius.IsUniformlyEllipticOn g Φ (ball 0 r) m L)
    {z w : Euc n} (hz : z ∈ ball 0 r) (hw : w ∈ ball 0 r) :
    riemannianEDistOf g (Φ z) (Φ w) ≤ ENNReal.ofReal L * edist z w := by
  let : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let C : ℝ≥0 := ⟨L, hE.upper_nonneg⟩
  have hC : (C : ℝ≥0∞) = ENNReal.ofReal L :=
    (ENNReal.ofReal_eq_coe_nnreal hE.upper_nonneg).symm
  rw [← hC]
  apply riemannianEDist_le_mul_edist_of_convex isOpen_ball
    ((Φ.contMDiffOn_toFun.mono hs).of_le (by simp)) (Subset.rfl : ball (0 : Euc n) r ⊆ ball 0 r)
    (convex_ball _ _) _ hz hw
  intro p hp v
  have hb := Real.sqrt_le_sqrt (hE.upper p hp v)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hE.upper_nonneg,
    Real.sqrt_sq (norm_nonneg _)] at hb
  have hr : ‖mfderiv (𝓡 n) (𝓡 n) Φ p v‖ ≤ L * ‖v‖ := by
    rw [norm_eq_sqrt_real_inner]
    exact hb
  simpa only [ENNReal.ofReal_mul hE.upper_nonneg, hC, ofReal_norm] using ENNReal.ofReal_le_ofReal hr

theorem embedded_disk_contains_ball [T2Space M] {s : ℝ} (hs : 0 < s) (hsr : s < r)
    (hsrc : ball (0 : Euc n) r ⊆ Φ.source)
    (hE : HarmonicRadius.IsUniformlyEllipticOn g Φ (ball 0 r) m L) :
    riemannianBallOf g (Φ 0) (s * m) ⊆ Φ '' ball 0 s := by
  intro y hy
  let C : ℝ≥0 := ⟨m⁻¹, inv_nonneg.mpr hE.lower_pos.le⟩
  have hC : 0 < C := inv_pos.mpr hE.lower_pos
  have hCe : (C : ℝ≥0∞) = ENNReal.ofReal m⁻¹ :=
    (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hE.lower_pos.le)).symm
  apply mem_chart_ball_of_riemannianEDistOf_lt g Φ.toOpenPartialHomeomorph hs
    ((closedBall_subset_ball hsr).trans hsrc) (Φ.contMDiffOn_invFun.of_le (by simp)) hC
  · rintro _ ⟨z,hz,rfl⟩ v
    have hnorm := norm_mfderiv_symm_le_inv_sqrt_mul g Φ.toOpenPartialHomeomorph
      (Φ.contMDiffOn_toFun.of_le (by simp)) (Φ.contMDiffOn_invFun.of_le (by simp))
      (hsrc (ball_subset_ball hsr.le hz)) (sq_pos_of_pos hE.lower_pos)
      (hE.lower z (ball_subset_ball hsr.le hz)) v
    rwa [Real.sqrt_sq hE.lower_pos.le] at hnorm
  · rwa [hCe, ← ENNReal.ofReal_div_of_pos (inv_pos.mpr hE.lower_pos), div_inv_eq_mul]

theorem ellipticOn_of_embedded_disk_error {δ : ℝ} (hm : 0 < m) (hL : 0 ≤ L)
    (hmδ : m ^ 2 ≤ 1 - δ) (hδL : 1 + δ ≤ L ^ 2)
    (hg : ∀ z ∈ ball 0 r, ∀ v w, |pullbackMetricCoefficients g Φ z v w - ⟪v, w⟫| ≤
      δ * ‖v‖ * ‖w‖) : HarmonicRadius.IsUniformlyEllipticOn g Φ (ball 0 r) m L := by
  refine ⟨hm,hL,?_,?_⟩ <;> intro z hz v
  all_goals
    have h := abs_le.mp (hg z hz v v)
    rw [real_inner_self_eq_norm_sq] at h
  · change m ^ 2 * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients g Φ z v v
    nlinarith [mul_le_mul_of_nonneg_right hmδ (sq_nonneg ‖v‖)]
  · change pullbackMetricCoefficients g Φ z v v ≤ L ^ 2 * ‖v‖ ^ 2
    nlinarith [mul_le_mul_of_nonneg_right hδL (sq_nonneg ‖v‖)]

theorem embedded_disk_movingBall_subset [T2Space M] {s t b : ℝ} (hs : 0 < s) (hsr : s < r)
    (ht : 0 ≤ t) (htr : t < r) (hb : 0 ≤ b) (hgap : L * t + b ≤ s * m)
    (hsrc : ball (0 : Euc n) r ⊆ Φ.source)
    (hE : HarmonicRadius.IsUniformlyEllipticOn g Φ (ball 0 r) m L)
    {z : Euc n} (hz : z ∈ closedBall 0 t) :
    riemannianBallOf g (Φ z) b ⊆ Φ '' ball 0 s := by
  intro y hy
  apply embedded_disk_contains_ball hs hsr hsrc hE
  have hdist := embedded_disk_edist_le hsrc hE (mem_ball_self (ht.trans_lt htr))
    (closedBall_subset_ball htr hz)
  have he : edist (0 : Euc n) z ≤ ENNReal.ofReal t := by
    rw [edist_dist, dist_comm]
    exact ENNReal.ofReal_le_ofReal hz
  have hle := hdist.trans (mul_le_mul' (le_refl _) he)
  rw [← ENNReal.ofReal_mul hE.upper_nonneg] at hle
  change riemannianEDistOf g (Φ z) y < ENNReal.ofReal b at hy
  change riemannianEDistOf g (Φ 0) y < ENNReal.ofReal (s*m)
  refine (riemannianEDistOf_triangle g (Φ 0) (Φ z) y).trans_lt ?_
  calc
    _ < ENNReal.ofReal (L*t) + ENNReal.ofReal b :=
      ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle) hle hy
    _ ≤ ENNReal.ofReal (s*m) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hE.upper_nonneg ht) hb]
      exact ENNReal.ofReal_le_ofReal hgap

end DifferentialGeometry
