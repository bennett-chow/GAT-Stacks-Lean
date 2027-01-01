/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.Concentration
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.SplittingSequence

/-! # Splitting errors vanish pointwise at arbitrary moving interior centers -/

noncomputable section
open Set Metric Manifold Filter MeasureTheory
open scoped ENNReal NNReal ContDiff Manifold Topology ProbabilityTheory
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Riemannian Geometry.Curvature Geometry.Operator Geometry.Connection
  Tensor0SBundle Integral.Measure

variable {n k : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {M : ℕ → Type*}
    [∀ s, TopologicalSpace (M s)] [∀ s, ChartedSpace (Coordinates n) (M s)]
    [∀ s, IsManifold (𝓡 n) ∞ (M s)] [∀ s, T2Space (M s)] [∀ s, SigmaCompactSpace (M s)]
    [∀ s, ConnectedSpace (M s)] [∀ s, T2Space (TangentBundle (𝓡 n) (M s))]
    {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)}
    {p o : ∀ s, M s} {u : ∀ s, Fin k → M s → ℝ} {ε : ℕ → ℝ} {r : ℝ}
    {φ : ∀ s, OpenPartialHomeomorph (Coordinates n) (M s)}
local notation "E" => Coordinates n
local notation "U" => ball (0 : E) r
private local instance (s : ℕ) : MeasurableSpace (M s) := borel (M s)
private local instance (s : ℕ) : BorelSpace (M s) := ⟨rfl⟩

private theorem scalar_data (H : IsInteriorSplittingSequence g p u ε r)
    (ho : ∀ s, o s ∈ riemannianBallOf (g s) (p s) 4)
    (h : ∀ s, IsEllipticChart (g s) (1 / 2) 2 (o s) r (φ s)) (a : Fin k) :
    (∀ s, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (u s a) (φ s '' U)) ∧
    (∀ s, ∀ x ∈ φ s '' U, laplacian (LeviCivita (g s)) (g s) (u s a) x = 0) ∧
    (∀ s, ∀ x ∈ U, |u s a (φ s x)| ≤ 16) ∧
    (∀ s, ∀ x ∈ U, Real.sqrt (normGradSqFun (g s) (u s a) (φ s x)) ≤ 2) := by
  have hsub s := ((h s).image_ball_subset_original_six H.radius_le (ho s)).trans
    (riemannianBallOf_mono (g s) (p s) (by norm_num : (6 : ℝ) ≤ 8))
  exact ⟨fun s => ((H.splitting s).smooth a).mono (hsub s),
    fun s y hy => (H.splitting s).harmonic a y (hsub s hy),
    fun s x hx => H.scalar_bound s a (hsub s ⟨x, hx, rfl⟩),
    fun s x hx => ((H.splitting s).gradient a _ (hsub s ⟨x, hx, rfl⟩)).trans
      (by linarith [H.tolerance_le s])⟩

theorem IsInteriorSplittingSequence.eventually_hessianEnergy_center_lt
    (H : IsInteriorSplittingSequence g p u ε r) (ho : ∀ s, o s ∈ riemannianBallOf (g s) (p s) 4)
    (a : Fin k) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in atTop, normSq0S (g s) (o s) 2 (hessTensorAt (g s) (u s a) (o s)) < δ := by
  choose φ h using fun s => H.charts s (o s) (ho s)
  obtain ⟨hf, hh, hv, hg⟩ := scalar_data H ho h a
  have hR (s : ℕ) (z : coordinateBall n r) :=
    H.ricciNorm s _ ((h s).image_ball_subset_original_six H.radius_le (ho s) ⟨z, z.property, rfl⟩)
  obtain ⟨t, ht, htr, hF⟩ := exists_uniformHolderBound_hessianEnergy H.radius_le h hR
    (fun s => u s a) hf hh hv hg (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num)
  apply eventually_lt_at_moving_centers H.radius_le h H.complete H.ricciLower ho
    (fun s y => normSq0S (g s) y 2 (hessTensorAt (g s) (u s a) y))
    ht htr (by norm_num : (0 : ℝ≥0) < 1 / 2) hF _ hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H.energy_tendsto
    (fun _ => zero_le) fun s => ?_
  apply le_trans _ ((H.splitting s).hessian a).le
  exact le_mul_of_one_le_left' (by norm_num)

theorem IsInteriorSplittingSequence.eventually_gramError_center_lt
    (H : IsInteriorSplittingSequence g p u ε r) (ho : ∀ s, o s ∈ riemannianBallOf (g s) (p s) 4)
    (a b : Fin k) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in atTop, |(g s).inner (o s) (gradFun (g s) (u s a) (o s))
      (gradFun (g s) (u s b) (o s)) - if a = b then 1 else 0| < δ := by
  choose φ h using fun s => H.charts s (o s) (ho s)
  let t := r / 2
  let K := closedBall (0 : E) t
  have hK : IsCompact K := isCompact_closedBall ..
  have ht := half_pos H.radius_pos
  have htr := half_lt_self H.radius_pos
  have hKU : K ⊆ U := closedBall_subset_ball htr
  obtain ⟨hf, hh, hv, hg⟩ := scalar_data H ho h a
  obtain ⟨hf', hh', hv', hg'⟩ := scalar_data H ho h b
  let α : ℝ≥0 := 1 / 2
  have ha : 0 < α := by norm_num [α]
  have ha' : α < 1 := by norm_num [α]
  have hc := uniformHolderBound_gradientPair h (fun s => u s a) (fun s => u s b) hf hf'
    ha'.le hK.isBounded hKU (uniformHolderBound_harmonic_differential h _ hf hh hv hg ha ha' hK hKU)
    (uniformHolderBound_harmonic_differential h _ hf' hh' hv' hg' ha ha' hK hKU)
  let e (s : ℕ) (y : M s) := (g s).inner y (gradFun (g s) (u s a) y)
    (gradFun (g s) (u s b) y) - if a = b then 1 else 0
  have herr : UniformHolderBound α (fun s (x : K) => e s (φ s x)) :=
    hc.sub (uniformHolderBound_const (if a = b then 1 else 0 : ℝ))
  have hsq : UniformHolderBound α (fun s (x : K) => e s (φ s x) ^ 2) := by
    simpa only [sq] using herr.mul herr
  have he := eventually_lt_at_moving_centers H.radius_le h H.complete H.ricciLower ho
    (fun s y => (e s y) ^ 2) ht htr ha hsq
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H.energy_tendsto
      (fun _ => zero_le) fun s => ((H.splitting s).gram a b).le) (sq_pos_of_pos hδ)
  filter_upwards [he] with s hs
  change |e s (o s)| < δ
  exact (sq_lt_sq₀ (abs_nonneg _) hδ.le).mp (by simpa only [sq_abs] using hs)

end DifferentialGeometry.HarmonicRadius
