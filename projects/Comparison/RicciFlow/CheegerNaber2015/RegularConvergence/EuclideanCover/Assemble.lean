/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.EuclideanCover.Capture
import RicciFlow.CheegerNaber2015.RegularConvergence.EuclideanCover.Joint
import RicciFlow.CheegerNaber2015.RegularConvergence.EuclideanCover.Seeds
import RicciFlow.CheegerNaber2015.RegularConvergence.EuclideanStrain

/-! A finite smooth chart family on the original Euclidean two-ball with its marked center. -/
noncomputable section
open Manifold Metric Filter Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle
universe u
variable {n : ℕ} {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
local notation "E" => Coordinates n

/-- Coverage of a fixed interior Euclidean ball, with the chart metric and the original
two-ball comparisons on one common subsequence. -/
structure IsEuclideanTwoBallCover {J : Type*}
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {p : ∀ i, M i} (W : TwoBallComparisons g p)
    (C : RegularChartFamily J E M g) : Prop where
  metric : C.HasEuclideanMetric
  agreement : ∀ j, ∀ ε > 0, ∀ᶠ i in atTop, ∀ z ∈ closedBall 0 (C.middle j),
    dist (C.model j z) (W.map i (C.chart j i z)) < ε
  interior : ∀ j i, ∀ z ∈ closedBall 0 (C.middle j),
    (riemannianEDistOf (g i) (C.chart j i z) (p i)).toReal < 2
  cover : ∀ x ∈ closedBall (0 : E) (4 / 3 : ℝ), ∃ j, x ∈ C.model j '' ball 0 (C.inner j)
  marked : ∃ j, (∀ i, C.chart j i 0 = p i) ∧ C.model j 0 = 0
  source_cover : ∀ᶠ i in atTop, ∀ x, (riemannianEDistOf (g i) x (p i)).toReal ≤ 2 →
    W.map i x ∈ closedBall 0 (4 / 3 : ℝ) → ∃ j, x ∈ C.chart j i '' ball 0 (C.inner j)

variable [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]

theorem exists_euclideanTwoBallCover_of_marked_charts [NeZero (Module.finrank ℝ E)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p : ∀ i, M i)
    (W : TwoBallComparisons g p) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    {J : Finset E} (h0 : 0 ∈ J)
    (hnet : ∀ x ∈ closedBall (0 : E) (4 / 3 : ℝ), ∃ j ∈ J, dist x j < r / 8192)
    (c : J → ∀ i, M i) (φ : J → ∀ i, OpenPartialHomeomorph E (M i))
    (h : ∀ j i, IsEllipticChart (g i) (1 / 2) 2 (c j i) r (φ j i))
    (hc : ∀ j i, (riemannianEDistOf (g i) (c j i) (p i)).toReal ≤ 3 / 2)
    (he : ∀ (j : J) i, dist (W.map i (c j i)) j.val ≤ 2 * W.error i)
    (hbase : ∀ j : J, j.val = 0 → ∀ i, c j i = p i)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ η i) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ)
      (C : RegularChartFamily J E (fun i => M (σ i)) (fun i => g (σ i))),
      IsEuclideanTwoBallCover (W.reindex σ hσ) C := by
  classical
  obtain ⟨σ, e, hσ, A⟩ := exists_joint_alignedTwoBallCharts g p c φ hr hr₁ h hc W hη hRic
  let W' := W.reindex σ hσ
  let C : RegularChartFamily J E (fun i => M (σ i)) (fun i => g (σ i)) := {
    radius := fun _ => r
    outer := fun _ => r / 64
    middle := fun _ => r / 128
    inner := fun _ => r / 512
    inner_pos := fun _ => by positivity
    inner_lt := fun _ => by linarith
    middle_lt := fun _ => by linarith
    outer_le := fun _ => by linarith
    center := fun j i => c j (σ i)
    chart := fun j i => φ j (σ i)
    harmonic := fun j i => h j (σ i)
    model := e
    source_eq := fun j => (A j).source_eq
    smooth := fun j => contMDiffOn_iff_contDiffOn.mpr (A j).smooth
    smooth_inverse := fun j => contMDiffOn_iff_contDiffOn.mpr (A j).inverse
    cross := W'.cross_of_aligned (fun i => g (σ i)) (fun i => p (σ i))
      (fun j i => c j (σ i)) (fun j i => φ j (σ i)) hr hr₁
      (fun j i => h j (σ i)) (fun j i => hc j (σ i)) e A }
  refine ⟨σ, hσ, C, fun j => (A j).metric, fun j => (A j).uniform, ?_, ?_, ?_, ?_⟩
  · intro j i x hx
    exact (h j (σ i)).disk_in_twoBall hr₁ (hc j (σ i))
      (closedBall_subset_closedBall (by linarith : r / 128 ≤ r / 32) hx)
  · intro x hx
    obtain ⟨j, hj, hdist⟩ := hnet x hx
    let k : J := ⟨j, hj⟩
    obtain ⟨z, hz, hez⟩ := (A k).ball_subset_image W' hr (fun i => h k (σ i))
      (fun i => hc k (σ i)) (fun i => he k (σ i))
      (closedBall_subset_closedBall (by norm_num) hx) hdist
    exact ⟨k, z, closedBall_subset_ball (by linarith : r / 1024 < r / 512) hz, hez⟩
  · let k : J := ⟨0, h0⟩
    exact ⟨k, fun i => (h k (σ i)).chart.center.trans (hbase k rfl (σ i)),
      (A k).center_eq W' hr (fun i => h k (σ i)) (fun i => he k (σ i))⟩
  · have H := eventually_all.mpr fun j : J => W'.eventually_mem_source_disk hr
      (fun i => h j (σ i)) (fun i => hc j (σ i)) (fun i => he j (σ i))
    filter_upwards [H] with i hi x hx hy
    obtain ⟨j, hj, hjx⟩ := hnet _ hy
    let k : J := ⟨j, hj⟩
    obtain ⟨z, hz, hzx⟩ := hi k x hx (hjx.trans (by linarith))
    exact ⟨k, z, ball_subset_ball (by linarith : r / 1024 ≤ r / 512) hz, hzx⟩

end DifferentialGeometry.HarmonicRadius
