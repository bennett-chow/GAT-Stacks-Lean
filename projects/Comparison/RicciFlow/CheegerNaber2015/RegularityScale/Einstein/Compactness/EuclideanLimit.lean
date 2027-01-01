/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.Compactness.Curvature
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.Compactness.FlatNeighborhood
import RicciFlow.CheegerNaber2015.HarmonicRadius.SmoothLimit.Regularity

/-! # Einstein curvature tends to zero in an intrinsically Euclidean limit neighborhood -/

noncomputable section
open Set Filter Manifold Metric
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Curvature Tensor0SBundle

variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {r : ℝ} {M : ℕ → Type*}
    [∀ s, TopologicalSpace (M s)] [∀ s, ChartedSpace (Coordinates n) (M s)]
    [∀ s, IsManifold (𝓡 n) ∞ (M s)] [∀ s, T2Space (M s)] [∀ s, SigmaCompactSpace (M s)]
    [∀ s, ConnectedSpace (M s)] {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)} {o : ∀ s, M s}
    {φ : ∀ s, OpenPartialHomeomorph (Coordinates n) (M s)} {c : ℕ → ℝ}
local notation "E" => Coordinates n

/-- A metric ball in the pointed limit is Euclidean. The source metrics are Einstein with
Ricci norm tending to zero and admit a uniform centered elliptic harmonic chart radius.
The conclusion concerns the invariant curvature of those source metrics themselves. -/
theorem exists_curvature_tendsto_zero_of_euclidean_limit_ball
    (hr : r ≤ 1) (h : ∀ i, IsEllipticChart (g i) (1 / 2) 2 (o i) r (φ i))
    (hE : ∀ i, HasEinsteinConstantOn (g i) (φ i '' ball 0 r) (c i))
    {N : ℝ} (hc : ∀ i, |c i| ≤ N) {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hR : ∀ i (z : coordinateBall n r),
      Real.sqrt (normSq0S (g i) (φ i z) 2 (metricRicciAt (g i) (φ i z))) ≤ η i)
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (p : Y) {d : ℝ} (hd : 0 < d)
    (J : ball p d ≃ᵢ ball (0 : E) d) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M o p → ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun i => riemannCurvatureNorm (g (σ i)) (o (σ i))) atTop (𝓝 0) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim
  have hr0 := (h 0).chart.radius_pos
  let s := r / 2
  let a := r / 64
  have hs : 0 < s := half_pos hr0
  have hsR : s < r := half_lt_self hr0
  have ha : 0 < a := by dsimp [a]; positivity
  have has : a < s := by dsimp [a, s]; linarith
  have hmargin : 2 * a < s * (1 / 2) / 3 := by dsimp [a, s]; linarith
  obtain ⟨σ, G, H, _, ⟨C⟩⟩ := exists_weaklyRicciFlat_holder_metricCoefficientChart hr h hη hR
    ha has hsR hmargin p hlim
  have hQ i j := H.smooth_covariant (hη.comp H.strictMono.tendsto_atTop)
    (fun i => hR (σ i)) i j
  have hP (z : coordinateBall n r) (v : E) (hv : v ≠ 0) : 0 < G z v v :=
    (mul_pos (by norm_num : 0 < ((1 : ℝ) / 2) ^ 2) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
      (H.elliptic z v).1
  obtain ⟨g₀, HG⟩ := exists_coefficientMetric G hsR.le H.symmetric hP
    (fun i j => (hQ i j).mono (ball_subset_ball hsR.le))
  have hconv := H.tendsto_einstein_riemannCurvatureNorm hr hE hc hs HG
  rw [C.curvature_eq_zero_of_euclidean_ball hs HG hd J] at hconv
  exact ⟨σ, H.strictMono, hconv⟩

end DifferentialGeometry.HarmonicRadius
