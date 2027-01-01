/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.FixedBalls
import RicciFlow.CheegerNaber2015.CodimensionTwo.Splitting
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingNormalizationTransport
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ComponentSplittingBlowupGeometry

/-!
# One tuple on each rescaled good fiber in Theorem 5.2

Shrinking the chosen scale to zero makes every fixed observation radius
available. A correction at radius one in rescaled coordinates then gives
the same good coordinates on all fixed balls, with errors tending to zero.
-/

noncomputable section

open Manifold Set Filter Matrix
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Geometry.Curvature

universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

variable {n k : ℕ} (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (Eucl n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (Eucl n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  (g : ∀ i, SmoothRiemannianMetric (Eucl n) (M i))

omit [∀ i, T2Space (TangentBundle (Eucl n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] in
/-- A uniform original Ricci lower bound becomes arbitrarily close to zero
globally in the actual rescaled metrics. -/
theorem eventually_blowup_global_ricci_lower
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0)) :
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      RicciBoundedBelow (g' i)
        (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) * (-δ)) := by
  dsimp only
  intro δ hδ
  have ht2 : Tendsto (fun i => (t i) ^ 2) atTop (𝓝 0) := by simpa using ht0.pow 2
  filter_upwards [ht2.eventually_lt_const hδ, hRic] with i hi hcurv
  let a := (t i)⁻¹ ^ 2
  have ha : 0 < a := sq_pos_of_pos (inv_pos.mpr (ht i))
  intro y v
  change (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) * (-δ)) *
    (scaleMetric a ha (g i)).inner y v v ≤ ricciTensor (scaleMetric a ha (g i)) y v v
  rw [scaleMetric_inner, ricciTensor_scaleMetric]
  simp only [finrank_euclideanSpace_fin]
  have hcoeff : 1 ≤ δ * a := by
    calc
      1 = t i ^ 2 * a := by dsimp [a]; field_simp [(ht i).ne']
      _ ≤ δ * a := mul_le_mul_of_nonneg_right hi.le ha.le
  have hm : 0 ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc
    _ = (-((n - 1 : ℕ) : ℝ) * (δ * a)) * (g i).inner y v v := by ring
    _ ≤ -((n - 1 : ℕ) : ℝ) * (g i).inner y v v := by
      apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg (g i) y v)
      simpa only [mul_one] using mul_le_mul_of_nonpos_left hcoeff (neg_nonpos.mpr hm)
    _ ≤ _ := hcurv y v

omit [∀ i, T2Space (TangentBundle (Eucl n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] in
/-- On shrinking length scales, a fixed original Ricci lower bound gives
vanishing Ricci lower bounds on all fixed balls for the rescaled metrics. -/
theorem eventually_blowup_ricci_lower (x : ∀ i, M i)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0)) :
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    ∀ (R δ : ℝ), 0 < δ → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g' i) (riemannianBallOf (g' i) (x i) R)
        (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) * (-δ)) := by
  dsimp only
  intro R δ hδ
  exact (eventually_blowup_global_ricci_lower M g hRic ht ht0 δ hδ).mono
    fun i hi y _ v => hi y v

/-- From the original good-fiber slicing conclusions, one positive
triangular correction per manifold identifies the original slice with the
zero fiber and splits every fixed rescaled ball with vanishing error. -/
theorem exists_fixed_normalizations_on_rescaled_good_fibers (hn : 0 < n)
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p x : ∀ i, M i)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    (u : ∀ i, Fin k → M i → ℝ) (s : ℕ → Euc k) (G : ℕ → Set (Euc k))
    {ε t : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0))
    (hG : ∀ i, IsSlicingGoodValueSet (g i) (p i) (u i) (ε i) (G i))
    (hx : ∀ i, x i ∈ riemannianBallOf (g i) (p i) 1) (hs : ∀ i, s i ∈ G i)
    (hxs : ∀ i, euclideanTuple (u i) (x i) = s i) :
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    ∃ A : ℕ → Matrix (Fin k) (Fin k) ℝ,
      (∀ i, IsUnit (A i) ∧ (A i).IsLowerTriangular ∧ ∀ j, 0 < A i j j) ∧
      (∀ i y, (∀ j, normalizedFiberTuple (u i) (s i) (t i) (A i) j y = 0) ↔
        euclideanTuple (u i) y = s i) ∧
      ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
        IsComponentSplittingOnBall (g' i) (normalizedFiberTuple (u i) (s i) (t i) (A i))
          (x i) R η := by
  classical
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  let ρ := fun i => min 1 (t i)⁻¹
  have hρ (i : ℕ) : 0 < ρ i := lt_min zero_lt_one (inv_pos.mpr (ht i))
  have htρ (i : ℕ) : t i * ρ i ≤ 1 := by
    simpa only [mul_inv_cancel₀ (ht i).ne'] using
      mul_le_mul_of_nonneg_left (min_le_right 1 (t i)⁻¹) (ht i).le
  choose A hAu hAt hAp hA hzero using fun i =>
    (hG i).exists_rescaled_splitting_on_fiber (hx i) (hs i) (hxs i) (ht i) (hρ i) (htρ i)
  refine ⟨A, fun i => ⟨hAu i, hAt i, hAp i⟩, hzero, ?_⟩
  let v := fun i => normalizedFiberTuple (u i) (s i) (t i) (A i)
  have hg' (i : ℕ) : RiemannianMetricComplete (g' i) := (hg i).scaleMetric _ _
  apply eventually_splitting_on_fixed_balls_of_reference_normalization M g' hg' x v zero_lt_one
  · intro R _
    exact eventually_blowup_ricci_lower M g x hRic ht ht0 R 1 zero_lt_one
  · intro η hη
    filter_upwards [ht0.eventually_lt_const zero_lt_one, hε.eventually_lt_const hη] with i hti hεi
    have hρi : ρ i = 1 := min_eq_left ((one_le_inv₀ (ht i)).mpr hti.le)
    exact hρi ▸ (hA i).mono hεi.le
  · intro R hR η hη
    have hR' := zero_lt_one.trans_le hR
    filter_upwards [ht0.eventually_lt_const (one_div_pos.mpr hR'), hε.eventually_lt_const hη]
      with i hti hεi
    obtain ⟨B, _, hBt, hBp, hB, _⟩ := (hG i).exists_rescaled_splitting_on_fiber
      (hx i) (hs i) (hxs i) (ht i) hR' ((le_div_iff₀ hR').mp hti.le)
    let w := fun j y => (t i)⁻¹ * (u i j y - s i j)
    exact (exists_componentSplitting_triangular_matrix_iff (g := g' i) w (A i) (hAt i) (hAp i)).mpr
      ⟨B, hBt, hBp, hB.mono hεi.le⟩

end DifferentialGeometry
