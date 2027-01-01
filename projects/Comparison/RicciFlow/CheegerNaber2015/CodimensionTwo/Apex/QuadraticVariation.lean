import RicciFlow.CheegerNaber2015.CodimensionTwo.Apex.CenterForm

/-! Uniform comparison with the central metric on smaller concentric coordinate balls. -/

noncomputable section
open Manifold Set Metric
open scoped Manifold ContDiff
namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] {g : SmoothRiemannianMetric (𝓡 n) M}
  {φ : OpenPartialHomeomorph (Coordinates n) M} {x : M} {r : ℝ}

/-- The squared length of v measured on the coordinate domain by the metric at φ(z). -/
def pullbackLengthSq (g : SmoothRiemannianMetric (𝓡 n) M)
    (φ : Coordinates n → M) (z v : Coordinates n) : ℝ :=
  g.inner (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z v) (mfderiv (𝓡 n) (𝓡 n) φ z v)

/-- A uniform bound on pulled-back quadratic form variation, including the dependence
on the coordinate radius of the original chart. -/
theorem IsChart.abs_pullbackLengthSq_sub_le (h : IsChart g x r φ)
    {z w : Coordinates n} (hz : z ∈ ball 0 r) (hw : w ∈ ball 0 r) (v : Coordinates n) :
    |pullbackLengthSq g φ z v - pullbackLengthSq g φ w v| ≤
      ((n : ℝ) ^ 2 * ((1 / 1000) / r)) * ‖z - w‖ * ‖v‖ ^ 2 := by
  let d := (n : ℝ) * ((1 / 1000) / r) * ‖z - w‖
  have hd : 0 ≤ d := by dsimp only [d]; positivity [h.radius_pos]
  have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n => |v i|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs, ← EuclideanSpace.real_norm_sq_eq] at hs
  simp only [pullbackLengthSq, inner_mfderiv_eq_coefficient_sum, ← Finset.sum_sub_distrib,
    ← mul_sub]
  calc
    _ ≤ ∑ i, |∑ j, v i * (v j * (coefficient g φ i j z - coefficient g φ i j w))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |v i * (v j * (coefficient g φ i j z - coefficient g φ i j w))| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |v i| * (|v j| * d) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (h.abs_coefficient_sub_le i j hz hw) (abs_nonneg _))
        (abs_nonneg _)
    _ = d * (∑ i, |v i|) ^ 2 := by
      simp only [Finset.sum_mul, Finset.mul_sum, sq]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ d * (n * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hs hd
    _ = _ := by dsimp only [d]; ring

/-- If the original chart has lower length factor 1/2, then at sufficiently small
coordinates its normalized central form approximates the actual quadratic form
with any prescribed relative error. The radius works for every such chart. -/
theorem exists_uniform_linearized_chart_radius (n : ℕ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ < r ∧ ∀ {M : Type*} [TopologicalSpace M]
      [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (x : M)
      (φ : OpenPartialHomeomorph (Coordinates n) M), IsEllipticChart g (1 / 2) 2 x r φ →
      ∃ A : Coordinates n ≃L[ℝ] Coordinates n, (∀ v, ‖A v‖ ≤ 2 * ‖v‖) ∧
        ∀ z ∈ ball (0 : Coordinates n) ρ, ∀ v,
          |pullbackLengthSq g φ (A z) (A v) - ‖v‖ ^ 2| ≤ ε * ‖v‖ ^ 2 := by
  let C := (n : ℝ) ^ 2 * ((1 / 1000) / r)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let ρ := min (r / 4) (ε / (8 * C + 1))
  have hρ : 0 < ρ := lt_min (by positivity) (div_pos hε (by positivity))
  have hρr : 2 * ρ < r := by linarith only [min_le_left (r / 4) (ε / (8 * C + 1)), hr]
  have hρε : 8 * C * ρ ≤ ε := by
    have hb := (le_div_iff₀ (by positivity : 0 < 8 * C + 1)).mp
      (min_le_right (r / 4) (ε / (8 * C + 1)))
    change ρ * (8 * C + 1) ≤ ε at hb
    nlinarith
  refine ⟨ρ, hρ, hρr, ?_⟩
  intro M _ _ _ g x φ H
  obtain ⟨A, hA, hlow, _⟩ := H.exists_normalizing_linearEquiv
  have hnorm (v) : ‖A v‖ ≤ 2 * ‖v‖ := by linarith only [hlow v]
  refine ⟨A, hnorm, ?_⟩
  intro z hz v
  have hz' := mem_ball_zero_iff.mp hz
  have hAz : ‖A z‖ ≤ 2 * ρ := (hnorm z).trans (by linarith)
  have hh := H.chart.abs_pullbackLengthSq_sub_le (mem_ball_zero_iff.mpr (hAz.trans_lt hρr))
    (mem_ball_self hr) (A v)
  change |pullbackLengthSq g φ (A z) (A v) - pullbackLengthSq g φ 0 (A v)| ≤ _ at hh
  have he : pullbackLengthSq g φ 0 (A v) = ‖v‖ ^ 2 := hA v
  rw [he, sub_zero] at hh
  have hv2 := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * ‖v‖)).mpr (hnorm v)
  calc
    _ ≤ C * ‖A z‖ * ‖A v‖ ^ 2 := hh
    _ ≤ (C * (2 * ρ)) * (2 * ‖v‖) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hAz hC) hv2 (sq_nonneg _) (by positivity)
    _ = (8 * C * ρ) * ‖v‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hρε (sq_nonneg _)

end DifferentialGeometry.HarmonicRadius
