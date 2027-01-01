/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.FiberProductBlowup
import RicciFlow.CheegerNaber2015.CodimensionTwo.Selection.NormalizedCenter

/-!
# Product and original slice convergence at weighted fiber centers

A uniform radius lower bound tending to one on each expanding exact fiber
supplies the charts for recovery of the transverse factor on the same sequence.
-/

noncomputable section

open Manifold Set Metric Matrix WithLp Filter
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.BonnetMyers

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- The point-picking bound on expanding fiber balls produces fixed metric
charts around all the exact zeros in each bounded observation region. -/
theorem eventually_metric_charts_at_weighted_fiber_centers
    {n k : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (x : ∀ i, M i) (u : ∀ i, Fin k → M i → ℝ) (s : ℕ → Euc k)
    (A : ℕ → Matrix (Fin k) (Fin k) ℝ) (hA : ∀ i, IsUnit (A i))
    {m L : ℝ} {t h : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hh : Tendsto h atTop (𝓝 0))
    (hc : ∀ i, IsNormalizedFiberCenter (fun G => HarmonicRadius.ellipticHarmonicRadius G m L)
      (g i) (euclideanTuple (u i)) (s i) (x i) (t i) (h i) (ht i)) (K : ℝ) :
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (𝓡 n) (M i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
    ∀ᶠ i in atTop, ∀ y ∈ ball (x i) K,
      euclideanTuple (normalizedFiberTuple (u i) (s i) (t i) (A i)) y = 0 →
      Metric.AdmitsEuclideanMetricChart n y ((1 / 2) / 2) (1 / 2) ((1 / 2) / 2 * m)
        (Real.toNNReal (max L (4 / m))) := by
  let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
  let R := max 1 K
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left ..)
  have hsmall : Tendsto (fun i => 4 * h i * R) atTop (𝓝 0) := by
    simpa using (hh.const_mul 4).mul_const R
  filter_upwards [hsmall.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with i hi
  intro y hy hz
  have hyR : y ∈ riemannianBallOf (g' i) (x i) R := by
    change edist (x i) y < ENNReal.ofReal R
    rw [edist_comm, edist_lt_ofReal]
    exact (mem_ball.mp hy).trans_le (le_max_right ..)
  have hys := (normalizedFiberTuple_zero_iff (u i) (s i) (ht i) (hA i) y).mp
    (fun j => congrArg (fun w : Euc k => w j) hz)
  have hrad := (hc i).2.2 R hR (by linarith) y hyR hys
  obtain ⟨φ, hφ⟩ := HarmonicRadius.hasEllipticChart_of_lt_radius (by norm_num : 0 < (1 / 2 : ℝ))
    (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr
      (by linarith : 1 / 2 < 1 - 4 * h i * R)) hrad)
  exact hφ.chart.admitsEuclideanMetricChart hφ.ellipticity

/-- A common pointed product limit, including the actual original unit-ball slices
with the rescaled ambient metric and the limiting horizontal coordinates. -/
def HasExactSliceProductBlowup
    {n k : ℕ} (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p x : ∀ i, M i)
    (u : ∀ i, Fin k → M i → ℝ) (s : ℕ → Euc k) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i)
    (hx : ∀ i, x i ∈ riemannianBallOf (g i) (p i) 1)
    (hxs : ∀ i, euclideanTuple (u i) (x i) = s i) : Prop :=
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (𝓡 n) (M i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
    ∃ A : ℕ → Matrix (Fin k) (Fin k) ℝ,
      (∀ i, IsUnit (A i) ∧ (A i).IsLowerTriangular ∧ ∀ j, 0 < A i j j) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Z : Type) (_ : MetricSpace Z) (_ : ProperSpace Z)
        (b : Z) (V : Z → Euc k), LipschitzWith 1 V ∧ ∃ hb : V b = 0,
        TendstoPointedGromovHausdorffWithCoordinates (fun i => M (φ i)) (fun i => x (φ i)) b
          (fun i => euclideanTuple (normalizedFiberTuple (u (φ i)) (s (φ i)) (t (φ i)) (A (φ i))))
          V ∧ ProperSpace {z : Z // V z = 0} ∧ PathConnectedSpace {z : Z // V z = 0} ∧
        (∃ e : Z ≃ᵢ WithLp 2 (Euc k × {z : Z // V z = 0}),
          e b = toLp 2 (0, ⟨b, hb⟩) ∧ ∀ z, (e z).fst = V z) ∧
        TendstoPointedGromovHausdorff (fun i => {y : M (φ i) //
          y ∈ riemannianBallOf (g (φ i)) (p (φ i)) 1 ∧ euclideanTuple (u (φ i)) y = s (φ i)})
          (fun i => ⟨x (φ i), hx (φ i), hxs (φ i)⟩)
          (⟨b, hb⟩ : {z : Z // V z = 0})

/-- The normalized weighted centers selected from shrinking interior witnesses
give a common product blowup and pointed convergence of the actual original
unit-ball slices. The transverse zero set is proper and path connected. -/
theorem exists_product_blowup_of_normalized_fiber_centers
    {n k : ℕ} (hn : 2 ≤ n) {m L : ℝ} (hm : 0 < m)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p x : ∀ i, M i)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    (u : ∀ i, Fin k → M i → ℝ) (s : ℕ → Euc k) (G : ℕ → Set (Euc k))
    {ε t h : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (ht : ∀ i, 0 < t i)
    (hth : ∀ i, t i ≤ h i) (hh : Tendsto h atTop (𝓝 0))
    (hG : ∀ i, IsSlicingGoodValueSet (g i) (p i) (u i) (ε i) (G i))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hx : ∀ i, x i ∈ riemannianBallOf (g i) (p i) ρ)
    (hs : ∀ i, s i ∈ G i) (hxs : ∀ i, euclideanTuple (u i) (x i) = s i)
    (hc : ∀ i, IsNormalizedFiberCenter (fun G => HarmonicRadius.ellipticHarmonicRadius G m L)
      (g i) (euclideanTuple (u i)) (s i) (x i) (t i) (h i) (ht i)) :
    HasExactSliceProductBlowup M g p x u s t ht
      (fun i => riemannianBallOf_mono _ _ hρ1.le (hx i)) hxs := by
  have ht0 := squeeze_zero (fun i => (ht i).le) hth hh
  let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  have hx1 (i : ℕ) := riemannianBallOf_mono (g i) (p i) hρ1.le (hx i)
  obtain ⟨A, hA, hzero, φ, hφ, Z, dZ, pZ, b, V, hV, hb, hcoord, hproper, e, he, hproj⟩ :=
    exists_product_blowup_on_good_fibers hn M g hg p x hRic u s G hε ht ht0 hG hx1 hs hxs
  let v := fun i => euclideanTuple (normalizedFiberTuple (u i) (s i) (t i) (A i))
  have hz (i : ℕ) (y : M i) : v i y = 0 ↔ euclideanTuple (u i) y = s i := by
    rw [← hzero i y]
    exact ⟨fun hv j => congrArg (fun w : Euc k => w j) hv, fun hv => PiLp.ext hv⟩
  have hvx (i : ℕ) : v i (x i) = 0 := (hz i _).mpr (hxs i)
  let : ProperSpace {z : Z // V z = 0} := hproper
  let : PathConnectedSpace {z : Z // V z = 0} := hcoord.to_pointed.pathConnectedSpace_transverse e
    (fun i z w => exists_constant_speed_path (g' (φ i)) ((hg (φ i)).scaleMetric _ _) z w)
  refine ⟨A, hA, φ, hφ, Z, dZ, pZ, b, V, hV, hb, hcoord, hproper, inferInstance,
    ⟨e, he, hproj⟩, ?_⟩
  apply tendstoPointedGromovHausdorff_subtypes_of_eventual_iff (fun i => x (φ i))
    (P := fun i y => v (φ i) y = 0)
    (Q := fun i y => y ∈ riemannianBallOf (g (φ i)) (p (φ i)) 1 ∧
      euclideanTuple (u (φ i)) y = s (φ i))
    (fun i => hvx (φ i)) (fun i => ⟨hx1 (φ i), hxs (φ i)⟩) (⟨b, hb⟩ : {z : Z // V z = 0})
  · intro R hR
    filter_upwards [hφ.tendsto_atTop.eventually (ht0.eventually_lt_const
      (div_pos (sub_pos.mpr hρ1) hR))] with i hi
    intro y hy
    have hy' : y ∈ riemannianBallOf (g' (φ i)) (x (φ i)) R := by
      change edist (x (φ i)) y < ENNReal.ofReal R
      rwa [edist_comm, edist_lt_ofReal]
    have hball := riemannianBallOf_scaleMetric ((t (φ i))⁻¹ ^ 2)
      (sq_pos_of_pos (inv_pos.mpr (ht (φ i)))) (g (φ i)) (x (φ i)) (t (φ i) * R)
    rw [Real.sqrt_sq (inv_nonneg.mpr (ht (φ i)).le), inv_mul_cancel_left₀ (ht (φ i)).ne'] at hball
    rw [show riemannianBallOf (g' (φ i)) (x (φ i)) R = _ from hball] at hy'
    have hy1 : y ∈ riemannianBallOf (g (φ i)) (p (φ i)) 1 := by
      apply (riemannianEDistOf_triangle _ _ (x (φ i)) _).trans_lt
      apply (ENNReal.add_lt_add (hx (φ i)) hy').trans_le
      rw [← ENNReal.ofReal_add hρ (mul_nonneg (ht (φ i)).le hR.le)]
      apply ENNReal.ofReal_le_ofReal
      linarith [(lt_div_iff₀ hR).mp hi]
    exact (hz (φ i) y).trans (and_iff_right hy1).symm
  apply hcoord.zeroFibers e ⟨b, hb⟩ he hproj (fun i => hvx (φ i))
    (a := (1 / 2) / 2) (A := 1 / 2)
    (ρ := (1 / 2) / 2 * m) (by norm_num) (by norm_num) (by positivity)
  · intro K
    exact hφ.tendsto_atTop.eventually
      (eventually_continuousOn_normalized_good_fibers M g p x u s G A ht ht0 hG hx1 hs hxs K)
  · intro K
    exact hφ.tendsto_atTop.eventually
      (eventually_metric_charts_at_weighted_fiber_centers M g x u s A (fun i => (hA i).1)
        ht hh hc K)


end DifferentialGeometry
