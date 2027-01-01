import RicciFlow.CheegerNaber2015.FourManifold.OrbitVolume.TipCorrection
import RicciFlow.CheegerNaber2015.CodimensionTwo.SharpVolumeTransfer.MeasurableApproximation

/-! The sharp ball - volume bound at a tip of a flat finite quotient. -/
noncomputable section
open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian.VolumeComparison
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} [NeZero (Module.finrank ℝ (Euc n))]
  (Γ : Subgroup (Euc n ≃ₗᵢ[ℝ] Euc n)) [Fintype Γ]
local instance : MeasurableSpace (euclideanOrbitSpace Γ) := borel _
local instance : BorelSpace (euclideanOrbitSpace Γ) := ⟨rfl⟩

variable {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, SeparableSpace (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  (hf : ∀ A : Γ, A ≠ 1 → ∀ x : Euc n, A.val x = x → x = 0)
  (μ : ∀ i, Measure (X i)) [∀ i, SFinite (μ i)]

include hf

private theorem orbit_volume_comparison_at_scale
    (hGH : TendstoPointedGromovHausdorff X p (orbitProjection Γ 0))
    {v C s : ℝ} (hv : 0 ≤ v) (hC : 0 ≤ C) (hs : 0 < s)
    (hbase : ∀ᶠ i in atTop, ENNReal.ofReal v ≤ μ i (ball (p i) 1))
    (hcap : ∀ᶠ i in atTop, ∀ z, μ i (ball z (s + 3 * s ^ 2)) ≤
      ENNReal.ofReal (C * (s + 3 * s ^ 2) ^ n)) :
    (Fintype.card Γ : ℝ) * v ≤ C * (1 + 3 * s) ^ n *
      ((1 + s + 2 * s ^ 2) ^ n + (Fintype.card Γ : ℝ) *
        ((2 * (Fintype.card Γ : ℝ) + 1) * s) ^ n) := by
  let w := euclideanUnitBallVolume n
  let N : ℝ := Fintype.card Γ
  have hw : 0 < w := euclideanUnitBallVolume_pos n
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hh := hGH.compare_ball_masses μ (correctedOrbitMeasure Γ s) zero_lt_one hs
    (sq_pos_of_pos hs) (fun y _ => correctedOrbitMeasure_ball_lower Γ hf hs y) hcap
  obtain ⟨i,hi,hi'⟩ := (hh.and hbase).exists
  have hu := correctedOrbitMeasure_ball_origin_upper Γ hs (by positivity : 0 < 1 + s + 2 * s ^ 2)
  have h := (mul_le_mul' (le_refl _) hi').trans (hi.trans (mul_le_mul' (le_refl _) hu))
  have hr := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul] at hr
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_ofReal hv,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ euclideanUnitBallVolume n * s ^ n),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ C * (s + 3 * s ^ 2) ^ n),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ euclideanUnitBallVolume n * (1 + s + 2 * s ^ 2) ^ n),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ euclideanUnitBallVolume n *
      ((2 * (Fintype.card Γ : ℝ) + 1) * s) ^ n)] at hr
  change (N * (w * s ^ n)) * v ≤ C * (s + 3 * s ^ 2) ^ n *
    (w * (1 + s + 2 * s ^ 2) ^ n + N * (w * ((2 * N + 1) * s) ^ n)) at hr
  rw [show s + 3 * s ^ 2 = s * (1 + 3 * s) by ring,mul_pow] at hr
  apply (mul_le_mul_iff_right₀ (mul_pos hw (pow_pos hs n))).mp
  change (w * s ^ n) * (N * v) ≤ (w * s ^ n) * (C * (1 + 3 * s) ^ n *
    ((1 + s + 2 * s ^ 2) ^ n + N * ((2 * N + 1) * s) ^ n))
  linarith only [hr]

/-- Sharp order bound for arbitrary measured approximants of a Euclidean orthogonal quotient.
A single noncollapsed unit ball and asymptotic upper bounds for ordinary source balls suffice. -/
theorem group_order_mul_volume_le_of_pointed_orbit_limit (hn : 0 < n)
    (hGH : TendstoPointedGromovHausdorff X p (orbitProjection Γ 0))
    {v w : ℝ} (hv : 0 ≤ v) (hw : 0 < w)
    (hbase : ∀ᶠ i in atTop, ENNReal.ofReal v ≤ μ i (ball (p i) 1))
    (hcap : ∀ C > w, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ᶠ i in atTop, ∀ z,
      μ i (ball z r) ≤ ENNReal.ofReal (C * r ^ n)) : (Fintype.card Γ : ℝ) * v ≤ w := by
  let N : ℝ := Fintype.card Γ
  let F (s : ℝ) := (w + s) * (1 + 3 * s) ^ n *
    ((1 + s + 2 * s ^ 2) ^ n + N * ((2 * N + 1) * s) ^ n)
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have h₀ : Tendsto F (𝓝[>] 0) (𝓝 w) := by
    simpa [F,hn.ne'] using
      (hF.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply ge_of_tendsto h₀
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/4)).filter_mono nhdsWithin_le_nhds] with s hs h₁
  have hs : 0 < s := hs
  have ht : s + 3 * s ^ 2 ≤ 1 := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h₁.le)]
  exact orbit_volume_comparison_at_scale Γ hf μ hGH hv (by positivity : 0 ≤ w + s) hs hbase
    (hcap (w + s) (by linarith) _ (by positivity) ht)

end DifferentialGeometry.FourManifold
