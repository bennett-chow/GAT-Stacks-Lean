/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.RescaledFiberCharts
import RicciFlow.CheegerNaber2015.AlmostSplitting.GoodFiberLimit
import RicciFlow.CheegerNaber2015.AlmostSplitting.PointedFiber
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.RicciLimit.Geodesic

/-!
# Convergence of the original minimizing slices in the blowup of Section 5.2

The exact level sets on the original manifolds converge in their rescaled
ambient distances to the transverse factor of the same pointed product
limit. The literal entrywise convention in Definition 2.9 supplies the
uniform chart estimates here when the dimension is below 1000.
-/

noncomputable section

open Manifold Set Metric Matrix WithLp Filter
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace Metric

/-- Restricting an original fiber to an observation domain which exhausts
all fixed balls leaves its pointed limit unchanged. The metric is the ambient
subspace distance and the maps are restricted on the same balls. -/
theorem tendstoPointedGromovHausdorff_subtypes_of_eventual_iff
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] (o : ∀ i, X i)
    {P Q : ∀ i, X i → Prop} (hoP : ∀ i, P i (o i)) (hoQ : ∀ i, Q i (o i))
    {Y : Type*} [PseudoMetricSpace Y] (p : Y)
    (h : ∀ R > 0, ∀ᶠ i in atTop, ∀ x ∈ ball (o i) R, P i x ↔ Q i x)
    (hg : TendstoPointedGromovHausdorff (fun i => {x // P i x}) (fun i => ⟨o i, hoP i⟩) p) :
    TendstoPointedGromovHausdorff (fun i => {x // Q i x}) (fun i => ⟨o i, hoQ i⟩) p := by
  intro R hR ε hε
  filter_upwards [hg R hR ε hε, h R hR] with i hi hpq
  obtain ⟨f, hb, hd, hden⟩ := hi
  let bp : {x // P i x} := ⟨o i, hoP i⟩
  let bq : {x // Q i x} := ⟨o i, hoQ i⟩
  let e (x : ball bq R) : ball bp R :=
    ⟨⟨x.val.val, (hpq x.val.val x.property).mpr x.val.property⟩, x.property⟩
  refine ⟨f ∘ e, hb, fun x y => hd (e x) (e y), ?_⟩
  intro y hy
  obtain ⟨x, hx⟩ := hden y hy
  exact ⟨⟨⟨x.val.val, (hpq x.val.val x.property).mp x.val.property⟩, x.property⟩, hx⟩

end Metric

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.BonnetMyers

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- For the minimizing original slices in Section 5.2, the limiting
simultaneous zero set is the pointed limit of the original exact slices
themselves in the rescaled distances. The ambient and fiber conclusions
hold along the same subsequence and identify the same transverse factor. -/
theorem exists_product_blowup_with_convergent_minimizing_fibers
    {n k : ℕ} (hn : 2 ≤ n) (hnorm : n < 1000)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p x : ∀ i, M i)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    (u : ∀ i, Fin k → M i → ℝ) (s : ℕ → Euc k) (G : ℕ → Set (Euc k))
    {ε t : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0))
    (hG : ∀ i, IsSlicingGoodValueSet (g i) (p i) (u i) (ε i) (G i))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hx : ∀ i, x i ∈ riemannianBallOf (g i) (p i) ρ)
    (hs : ∀ i, s i ∈ G i) (hxs : ∀ i, euclideanTuple (u i) (x i) = s i)
    (hxscale : ∀ i, harmonicRadius (g i) (x i) = ENNReal.ofReal (t i))
    (hmin : ∀ i, IsMinOn (harmonicRadius (g i))
      (riemannianBallOf (g i) (p i) 1 ∩ (euclideanTuple (u i)) ⁻¹' {s i}) (x i)) :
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
          (fun i => ⟨x (φ i), riemannianBallOf_mono _ _ hρ1.le (hx (φ i)), hxs (φ i)⟩)
          (⟨b, hb⟩ : {z : Z // V z = 0}) := by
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
    (ρ := (1 / 2) / 2 * Real.sqrt (1 - (n : ℝ) / 1000)) (by norm_num) (by norm_num)
  · have hn' : (n : ℝ) < 1000 := by exact_mod_cast hnorm
    positivity [Real.sqrt_pos.mpr (by linarith : 0 < 1 - (n : ℝ) / 1000)]
  · intro K
    exact hφ.tendsto_atTop.eventually
      (eventually_continuousOn_normalized_good_fibers M g p x u s G A ht ht0 hG hx1 hs hxs K)
  · intro K
    exact hφ.tendsto_atTop.eventually
      (eventually_metric_charts_at_rescaled_fiber_minima M g hnorm p x u s A (fun i => (hA i).1)
        hρ hρ1 hx ht ht0 hxscale hmin K)

end DifferentialGeometry
