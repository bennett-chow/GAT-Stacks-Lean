/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.SharpFamilyCompactness
import DifferentialGeometry.Geometry.Metric.Distance.ClosedBall
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! Sharp compactness for actual centered functions on realized Riemannian balls. -/
noncomputable section
open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual closed-ball Lipschitz bounds with constants tending to L construct
a globally L-Lipschitz realization limit of the centered functions. The actual
metric on each source ball and a common value bound are constructed internally. -/
theorem exists_intrinsic_sharp_family_limit
    (M : ℕ → Type*) {ι : Type*} [Countable ι]
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {ρ : ℝ} (hρ : 0 < ρ) {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) ρ → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    (S : TopologicalSpace.NonemptyCompacts Z)
    (hHaus : Tendsto (fun i => hausdorffDist (range (e i)) (S : Set Z)) atTop (𝓝 0))
    (u : ∀ i, ι → M i → ℝ) {C : ι → ℕ → ℝ≥0} {L : ι → ℝ≥0}
    (hC : ∀ j, Tendsto (fun i => (C j i : ℝ)) atTop (𝓝 (L j : ℝ)))
    (hu : ∀ i j x y, x ∈ riemannianClosedBallOf (g i) (o i) ρ →
      y ∈ riemannianClosedBallOf (g i) (o i) ρ →
      edist (u i j x) (u i j y) ≤ (C j i : ℝ≥0∞) * riemannianEDistOf (g i) x y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ι → Z → ℝ,
      (∀ j, LipschitzWith (L j) (F j)) ∧
      ∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) ρ,
          |u (φ i) j x - u (φ i) j (o (φ i)) - F j (e (φ i) x)| < ε := by
  classical
  let X (i : ℕ) := riemannianClosedBallOf (g i) (o i) ρ
  choose m htop hdist using fun i => exists_metricSpace_closedBall (g i) (o i) (r := ρ)
  let : ∀ i, MetricSpace (X i) := fun i => (m i).replaceTopology (htop i).symm
  let : ∀ i, CompactSpace (X i) := fun i =>
    isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) ρ)
  let p (i : ℕ) : X i := ⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact bot_le⟩
  let : ∀ i, Nonempty (X i) := fun i => ⟨p i⟩
  have hiso (i : ℕ) : Isometry (e i) := by
    apply Isometry.of_dist_eq
    intro x y
    have hh := congrArg ENNReal.toReal (he i x y)
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hh
    exact hh.trans (hdist i x y).symm
  have hed (i : ℕ) (x y : X i) : edist x y = riemannianEDistOf (g i) x y :=
    ((hiso i).edist_eq x y).symm.trans (he i x y)
  let f (i : ℕ) (j : ι) (x : X i) := u i j x - u i j (o i)
  have hf (i : ℕ) (j : ι) : LipschitzWith (C j i) (f i j) := by
    intro x y
    change edist (u i j x - u i j (o i)) (u i j y - u i j (o i)) ≤
      (C j i : ℝ≥0∞) * edist x y
    rw [edist_sub_right, hed i]
    exact hu i j x y x.property y.property
  choose b hcb using fun j => (hC j).bddAbove_range
  let K (j : ι) : ℝ := max 0 (b j)
  have hK (j : ι) : 0 ≤ K j := le_max_left _ _
  have hCK (j : ι) (i : ℕ) : (C j i : ℝ) ≤ K j :=
    (hcb j (mem_range_self i)).trans (le_max_right _ _)
  have hb (i : ℕ) (j : ι) (x : X i) : |f i j x| ≤ K j * ρ := by
    have hd : dist x (p i) ≤ ρ := by
      rw [hdist i]
      change (riemannianEDistOf (g i) (x : M i) (o i)).toReal ≤ ρ
      rw [riemannianEDistOf_comm (g i) (x : M i) (o i)]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top x.property).trans_eq
        (ENNReal.toReal_ofReal hρ.le)
    have hh := (hf i j).dist_le_mul x (p i)
    have hp : f i j (p i) = 0 := sub_self _
    rw [hp, dist_zero_right, Real.norm_eq_abs] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hd (C j i).coe_nonneg).trans
      (mul_le_mul_of_nonneg_right (hCK j i) hρ.le))
  obtain ⟨φ, hφ, F, hF, _, happ⟩ :=
    exists_sharp_family_limit_subseq_of_isometric_embeddings e hiso
      S.isCompact S.nonempty hHaus f hC hf (fun j => mul_nonneg (hK j) hρ.le) hb
  exact ⟨φ, hφ, F, hF, happ⟩
end DifferentialGeometry
