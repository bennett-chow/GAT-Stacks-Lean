/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.InvariantModulus
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.LocalMass
import RicciFlow.CheegerNaber2015.Slicing.RadialImage
import RicciFlow.CheegerNaber2015.Splitting.Component

/-! # Small splitting maps on a uniform interior harmonic-chart region -/

noncomputable section
open Set Metric Manifold Filter MeasureTheory
open scoped ENNReal NNReal ContDiff Manifold Topology ProbabilityTheory
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure

variable {n k : ℕ}
local notation "E" => Coordinates n

theorem IsEllipticChart.image_ball_subset_original_six {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Coordinates n) X] [IsManifold (𝓡 n) ∞ X]
    {g : SmoothRiemannianMetric (𝓡 n) X} {p o : X} {r : ℝ} {φ : OpenPartialHomeomorph E X}
    (h : IsEllipticChart g (1 / 2) 2 o r φ) (hr : r ≤ 1) (ho : o ∈ riemannianBallOf g p 4) :
    φ '' ball 0 r ⊆ riemannianBallOf g p 6 := by
  rintro _ ⟨x, hx, rfl⟩
  have hh := h.chart.edist_map_le h.ellipticity (mem_ball_self h.chart.radius_pos) hx
  rw [h.chart.center, edist_dist, dist_zero_left] at hh
  have hrad : ‖x‖ < 1 := (mem_ball_zero_iff.mp hx).trans_le hr
  have hxy : φ x ∈ riemannianBallOf g o 2 := by
    apply hh.trans_lt
    rw [← ENNReal.ofReal_mul (by norm_num)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    linarith
  convert riemannianBallOf_subset_of_center_mem g (by norm_num : 0 ≤ (4 : ℝ))
    (by norm_num : 0 ≤ (2 : ℝ)) ho hxy using 1
  norm_num

variable {M : ℕ → Type*} [∀ s, TopologicalSpace (M s)] [∀ s, ChartedSpace (Coordinates n) (M s)]
    [∀ s, IsManifold (𝓡 n) ∞ (M s)] [∀ s, T2Space (M s)] [∀ s, SigmaCompactSpace (M s)]
    [∀ s, ConnectedSpace (M s)] {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)}
    {p : ∀ s, M s} {u : ∀ s, Fin k → M s → ℝ} {ε : ℕ → ℝ} {r : ℝ}

structure IsInteriorSplittingSequence (g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s))
    (p : ∀ s, M s) (u : ∀ s, Fin k → M s → ℝ) (ε : ℕ → ℝ) (r : ℝ) : Prop where
  radius_pos : 0 < r
  radius_le : r ≤ 1
  complete : ∀ s, RiemannianMetricComplete (g s)
  ricciLower : ∀ s, RicciBoundedBelow (g s) (-((n - 1 : ℕ) : ℝ))
  ricciNorm : ∀ s, ∀ y ∈ riemannianBallOf (g s) (p s) 6,
    Real.sqrt (normSq0S (g s) y 2 (metricRicciAt (g s) y)) ≤ 1
  charts : ∀ s, ∀ y ∈ riemannianBallOf (g s) (p s) 4, HasEllipticChart (g s) (1 / 2) 2 y r
  splitting : ∀ s, IsComponentSplittingOnBall (g s) (u s) (p s) 8 (ε s)
  based : ∀ s a, u s a (p s) = 0
  tolerance_le : ∀ s, ε s ≤ 1
  tolerance_tendsto : Tendsto ε atTop (𝓝 0)

omit [∀ s, ConnectedSpace (M s)] in
theorem IsInteriorSplittingSequence.subsequence (H : IsInteriorSplittingSequence g p u ε r)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    IsInteriorSplittingSequence (fun s => g (σ s)) (fun s => p (σ s)) (fun s => u (σ s))
      (ε ∘ σ) r :=
  ⟨H.radius_pos, H.radius_le, fun s => H.complete (σ s), fun s => H.ricciLower (σ s),
    fun s => H.ricciNorm (σ s), fun s => H.charts (σ s), fun s => H.splitting (σ s),
    fun s => H.based (σ s), fun s => H.tolerance_le (σ s),
    H.tolerance_tendsto.comp hσ.tendsto_atTop⟩

variable [NeZero (Module.finrank ℝ (Coordinates n))] [∀ s, T2Space (TangentBundle (𝓡 n) (M s))]

theorem IsInteriorSplittingSequence.scalar_bound (H : IsInteriorSplittingSequence g p u ε r)
    (s : ℕ) (a : Fin k) {y : M s} (hy : y ∈ riemannianBallOf (g s) (p s) 8) :
    |u s a y| ≤ 16 := by
  have hh := abs_sub_le_radius_mul_of_gradient_bound (g s) (H.complete s) (p s)
    (by norm_num : (0 : ℝ) < 8) (by norm_num : (0 : ℝ) ≤ 2)
    (((H.splitting s).smooth a).of_le (by simp))
    (fun x hx => ((H.splitting s).gradient a x hx).trans (by linarith [H.tolerance_le s])) hy
  simpa only [H.based, sub_zero, show (8 : ℝ) * 2 = 16 by norm_num] using hh

omit [∀ s, ConnectedSpace (M s)] [NeZero (Module.finrank ℝ (Coordinates n))]
  [∀ s, T2Space (TangentBundle (𝓡 n) (M s))] in
theorem IsInteriorSplittingSequence.energy_tendsto (H : IsInteriorSplittingSequence g p u ε r) :
    Tendsto (fun s => ENNReal.ofReal (ε s ^ 2)) atTop (𝓝 0) := by
  simpa using ENNReal.tendsto_ofReal (H.tolerance_tendsto.pow 2)

end DifferentialGeometry.HarmonicRadius
