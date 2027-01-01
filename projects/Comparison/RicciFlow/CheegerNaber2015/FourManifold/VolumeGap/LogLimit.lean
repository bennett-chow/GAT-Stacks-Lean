/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.GoodScales.Scaling
import RicciFlow.CheegerNaber2015.FourManifold.GoodAnnuli.Uniform

/-! Section 8 volume quantization and its normalization under blowup. -/
noncomputable section
open Set Metric Manifold Filter MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure HarmonicRadius VolumeScales
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- The measured convergence needed in the four-dimensional group-order gap argument:
a sequence converging to a cone at its vertex has a subsequence whose unit-ball volumes
converge to the Euclidean volume divided by a positive integer. -/
def HasQuantizedFourConeVolumes : Prop :=
  ∀ (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
    (_hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {κ : ℕ → ℝ},
    Tendsto κ atTop (𝓝 0) →
    (∀ᶠ i in atTop, ∀ y, Real.sqrt (normSq0S (g i) y 2 (metricRicciAt (g i) y)) ≤ κ i) →
    ∀ {v : ℝ}, 0 < v → ∀ (Z : Type) [MetricSpace Z] [CompactSpace Z],
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) →
    TendstoPointedGromovHausdorff M p (SplitCone.vertex : SplitCone 0 Z) →
    ∃ (ψ : ℕ → ℕ) (m : ℕ), StrictMono ψ ∧ 0 < m ∧ Tendsto (fun j =>
      (riemannianVolumeMeasure (𝓡 4) (M (ψ j)) (g (ψ j))).real
        (riemannianBallOf (g (ψ j)) (p (ψ j)) 1)) atTop (𝓝 (euclideanUnitBallVolume 4 / m))

/-- The genuine logarithmic Bishop ratio on a shrinking scale tends to the log of the
integer determined by the volume of its unit blowup. -/
theorem tendsto_logVolumeRatio_of_blowup_volume
    (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (x : ∀ i, M i) {k : ℝ} (hk : 0 ≤ k)
    {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (ht : Tendsto s atTop (𝓝 0)) {m : ℕ} (hm : 0 < m) :
    let G i := scaleMetric ((s i)⁻¹^2) (sq_pos_of_pos (inv_pos.mpr (hs i))) (g i)
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianVolumeMeasure (𝓡 4) (M i) (G i)).real
      (riemannianBallOf (G i) (x i) 1)) atTop (𝓝 (euclideanUnitBallVolume 4 / m)) →
    Tendsto (fun i => logVolumeRatio (g i) k (x i) (s i)) atTop (𝓝 (Real.log m)) := by
  intro G
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol
  let q (i : ℕ) := s i * Real.sqrt k
  have hq : Tendsto q atTop (𝓝 0) := by simpa [q] using ht.mul_const (Real.sqrt k)
  have he (i) : q i ^ 2 = s i ^ 2 * k := by simp [q,mul_pow,Real.sq_sqrt hk]
  have hrad := tendsto_hyperbolicRadialVolume_zero 3 1 zero_le_one q
    (Eventually.of_forall fun i => mul_nonneg (hs i).le (Real.sqrt_nonneg k)) hq
  have hmodel : Tendsto (fun i => modelVolume (-(s i^2*k)) 4 1) atTop
      (𝓝 (euclideanUnitBallVolume 4)) := by
    have hh := hrad.const_mul (4 * euclideanUnitBallVolume 4)
    convert hh using 1
    · ext i
      rw [← he, modelVolume_neg_sq _ 4 1 (mul_nonneg (hs i).le (Real.sqrt_nonneg k))]
      norm_num [q]
    · norm_num [hyperbolicRadialVolume_zero]
      ring
  have hw := euclideanUnitBallVolume_pos 4
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlim := ((hvol.div hmodel hw.ne').log (div_pos (div_pos hw hm') hw).ne').neg
  have hval : -(Real.log ((euclideanUnitBallVolume 4 / m) / euclideanUnitBallVolume 4)) =
      Real.log m := by rw [div_right_comm, div_self hw.ne', one_div, Real.log_inv, neg_neg]
  rw [hval] at hlim
  apply hlim.congr fun i => ?_
  have hb := logVolumeRatio_blowup (g i) (x i) (by simp) (hs i) hk 1
  simpa only [mul_one, logVolumeRatio, finrank_euclideanSpace_fin, Pi.div_apply] using hb

end DifferentialGeometry.FourManifold
