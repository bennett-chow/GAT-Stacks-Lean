import RicciFlow.Geometry.Metric.EuclideanCone.Product

/-! A uniform obstruction to continuing radial segments through a short-link cone apex. -/

noncomputable section
open Set WithLp
namespace Metric.SplitCone

variable {k : ℕ} {Z : Type*} [MetricSpace Z]

/-- Point at distance s from the apex in a purely transverse direction. -/
def transverseRay (s : Ioi (0 : ℝ)) (a : Z) : SplitCone k Z :=
  toLp 2 (0, EuclideanCone.ray s a)

@[simp] theorem dist_transverseRay_vertex (s : Ioi (0 : ℝ)) (a : Z) :
    dist (transverseRay s a : SplitCone k Z) vertex = s.val := by
  apply (sq_eq_sq₀ dist_nonneg s.property.le).mp
  simp [transverseRay, vertex, prod_dist_sq_eq_of_L2, EuclideanCone.radius]

/-- The cone cosine law gives a bound uniform in all the horizontal and transverse
coordinates of the candidate continuation point. -/
theorem dist_sq_transverseRay_le {θ : ℝ} (hθ : θ ≤ Real.pi) (a : Z)
    (hlink : ∀ b, dist a b ≤ θ) (s : Ioi (0 : ℝ)) (z : SplitCone k Z) :
    dist (transverseRay s a) z ^ 2 ≤ s.val ^ 2 + dist vertex z ^ 2 +
      2 * s.val * dist vertex z * max 0 (-Real.cos θ) := by
  let q := max 0 (-Real.cos θ)
  have hq : 0 ≤ q := le_max_left ..
  have hz := prod_dist_sq_eq_of_L2 (vertex : SplitCone k Z) z
  have hy := prod_dist_sq_eq_of_L2 (transverseRay s a : SplitCone k Z) z
  simp only [vertex, transverseRay, toLp_fst, toLp_snd, EuclideanCone.dist_vertex_left] at hz hy
  change _ ≤ s.val ^ 2 + dist vertex z ^ 2 + 2 * s.val * dist vertex z * q
  rcases he : z.snd with _ | ⟨⟨t, ht⟩, b⟩
  · rw [he, EuclideanCone.dist_vertex_right] at hy
    rw [he] at hz
    simp only [EuclideanCone.radius, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at hz hy
    change dist (transverseRay s a) z ^ 2 = _ at hy
    change dist vertex z ^ 2 = _ at hz
    have hn := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) s.property.le)
      (dist_nonneg (x := vertex) (y := z))) hq
    nlinarith only [hy, hz, hn]
  · have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (dist_nonneg (x := a) (y := b)) hθ (hlink b)
    have hq' : -Real.cos (dist a b) ≤ q := (neg_le_neg hcos).trans (le_max_right ..)
    rw [he, EuclideanCone.dist_ray_ray, coneDistance_sq s.property.le ht.le,
      min_eq_right ((hlink b).trans hθ)] at hy
    rw [he] at hz
    change dist vertex z ^ 2 = dist (0 : EuclideanSpace ℝ (Fin k)) z.fst ^ 2 + t ^ 2 at hz
    have hle : t ≤ dist vertex z := by
      have h := WithLp.dist_snd_le (vertex : SplitCone k Z) z
      simpa only [vertex, toLp_snd, he, EuclideanCone.dist_vertex_left,
        EuclideanCone.radius] using h
    have h1 := mul_le_mul_of_nonneg_left hq'
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) s.property.le) ht.le)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) s.property.le)) hq
    dsimp only [Prod.fst, Prod.snd, Subtype.coe_mk] at hy h1
    change dist (transverseRay s a) z ^ 2 = _ at hy
    nlinarith only [hy, hz, h1, h2]

/-- At every scale s, no point in the enlarged apex ball can approximate the reflected
point of a transverse ray. The relative gap depends only on the angular bound θ<π. -/
theorem exists_transverse_antipode_gap {θ : ℝ} (hθ : θ < Real.pi) (a : Z)
    (hlink : ∀ b, dist a b ≤ θ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 16 ∧ ∀ (s : Ioi (0 : ℝ)) (z : SplitCone k Z),
      dist vertex z ≤ (1 + ε) * s.val → dist (transverseRay s a) z ≤ (2 - ε) * s.val := by
  let q := max 0 (-Real.cos θ)
  have hθ0 : 0 ≤ θ := (dist_nonneg (x := a) (y := a)).trans (hlink a)
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0 le_rfl hθ
  rw [Real.cos_pi] at hcos
  have hq : 0 ≤ q := le_max_left ..
  have hq1 : q < 1 := max_lt zero_lt_one (by linarith)
  let ε := (1 - q) / 16
  have he : 0 < ε := by dsimp [ε]; linarith
  have he1 : ε ≤ 1 / 16 := by dsimp only [ε]; linarith
  refine ⟨ε, he, he1, fun s z hz => ?_⟩
  have hbase := dist_sq_transverseRay_le hθ.le a hlink s z
  change _ ≤ s.val ^ 2 + dist vertex z ^ 2 + 2 * s.val * dist vertex z * q at hbase
  have hs := s.property
  have h2 := (sq_le_sq₀ dist_nonneg (mul_nonneg (by linarith : 0 ≤ 1 + ε) hs.le)).mpr hz
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs.le)) hq
  have halg : 1 + (1 + ε) ^ 2 + 2 * (1 + ε) * q ≤ (2 - ε) ^ 2 := by
    nlinarith only [show 16 * ε = 1 - q by dsimp only [ε]; ring,
      mul_nonneg he.le (sub_nonneg.mpr hq1.le), he.le]
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (by linarith) hs.le)).mp
  nlinarith only [hbase, h2, hmul, mul_le_mul_of_nonneg_right halg (sq_nonneg s.val)]

end Metric.SplitCone
