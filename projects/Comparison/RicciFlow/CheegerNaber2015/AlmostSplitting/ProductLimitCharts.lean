/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.PointedFiber
import RicciFlow.CheegerNaber2015.AlmostSplitting.PointedLimitChart
import RicciFlow.CheegerNaber2015.AlmostSplitting.FiberRecenter

/-!
# Metric regularity throughout a product limit from charts on the original slices

Every limiting transverse point is approached by exact source zeros. Charts
based there pass to a local bi-Lipschitz parametrization in the ambient
limit. Horizontal translations extend this conclusion to the entire product.
-/

noncomputable section

open Set Metric WithLp Filter
open scoped Topology NNReal

namespace Metric

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Euclidean metric charts transport through an onto isometry. -/
theorem AdmitsEuclideanMetricChart.isometryEquiv {n : ℕ} {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {x : X} {a A ρ : ℝ} {C : ℝ≥0}
    (h : AdmitsEuclideanMetricChart n x a A ρ C) (e : X ≃ᵢ Y) :
    AdmitsEuclideanMetricChart n (e x) a A ρ C := by
  obtain ⟨φ, hb, hu, hl, hcov⟩ := h
  refine ⟨e ∘ φ, congrArg e hb, ?_, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    simpa only [Function.comp_apply, e.dist_eq] using hu.dist_le_mul v hv w hw
  · intro v hv w hw
    simpa only [Function.comp_apply, e.dist_eq] using hl v hv w hw
  · rw [← e.image_ball]
    exact (image_mono hcov).trans_eq (image_comp ..).symm

/-- For a coordinate-preserving product limit with proper connected transverse
factor, uniform metric charts at actual source zeros imply uniform charts
at every point of the ambient limit. -/
theorem TendstoPointedGromovHausdorffWithCoordinates.admitsEuclideanMetricChart_everywhere
    {n k : ℕ} {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] {o : ∀ i, X i}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [PreconnectedSpace Y]
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] {p : Z}
    {u : ∀ i, X i → Euc k} {v : Z → Euc k}
    (h : TendstoPointedGromovHausdorffWithCoordinates X o p u v)
    (e : Z ≃ᵢ WithLp 2 (Euc k × Y)) (s₀ : Y) (he : e p = toLp 2 (0, s₀))
    (hv : ∀ z, (e z).fst = v z) (hbase : ∀ i, u i (o i) = 0)
    {a A ρ : ℝ} {C : ℝ≥0} (haA : a < A) (hA : 0 < A) (hρ : 0 < ρ)
    (hu : ∀ K : ℝ, ∀ᶠ i in atTop, ContinuousOn (u i) (ball (o i) K))
    (hc : ∀ K : ℝ, ∀ᶠ i in atTop, ∀ x ∈ ball (o i) K, u i x = 0 →
      AdmitsEuclideanMetricChart n x a A ρ C) :
    ∀ z : Z, AdmitsEuclideanMetricChart n z a A ρ C := by
  let Q := WithLp 2 (Euc k × Y)
  let : ProperSpace Q := ⟨fun y r => by
    rw [← e.apply_symm_apply y, ← e.image_closedBall]
    exact (isCompact_closedBall _ _).image e.continuous⟩
  let R (i : ℕ) := (i : ℝ) + 1
  let δ (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hR (i : ℕ) : 0 < R i := by dsimp [R]; positivity
  have hδ (i : ℕ) : 0 < δ i := by dsimp [δ]; positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hRtop : Tendsto R atTop atTop := tendsto_atTop_mono (f := fun i : ℕ => (i : ℝ))
    (fun i => by dsimp [R]; linarith) tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, F, hF, hfill, _⟩ := h.exists_subseq_fiber_approximations e s₀ he hv hbase
    R δ hR hRtop hδ hδ0 haA hA hρ hu hc
  intro z
  let q : Q := toLp 2 (0, (e z).snd)
  let b : Q := toLp 2 (0, s₀)
  have hq : (e z).snd ∈ approximableTransverseValues (fun i => o (φ i)) R
      (fun i => u (φ i)) F := hfill ▸ mem_univ _
  obtain ⟨ψ, hψ, x, hx, hxb, hlim⟩ := exists_recentered_subseq_of_approximable_points
    (fun i => o (φ i)) b q (fun i w => u (φ i) w = 0) F hR hRtop hδ0 hF hq
  have hchart : AdmitsEuclideanMetricChart n q a A ρ C := by
    apply hlim.admitsEuclideanMetricChart haA hA hρ
    filter_upwards [hψ.tendsto_atTop.eventually (hφ.tendsto_atTop.eventually
      (hc (dist q b + 3)))] with i hi
    exact hi (x i) (show dist (x i) (o (φ (ψ i))) < dist q b + 3 by linarith [hxb i]) (hx i)
  let T : Q ≃ᵢ Q := (IsometryEquiv.addRight (e z).fst).withLpProdCongr 2 (IsometryEquiv.refl Y)
  have hT : T q = e z := by
    change toLp 2 ((0 : Euc k) + (e z).fst, (e z).snd) = e z
    rw [zero_add]
    rfl
  simpa only [hT, e.symm_apply_apply] using (hchart.isometryEquiv T).isometryEquiv e.symm

end Metric
