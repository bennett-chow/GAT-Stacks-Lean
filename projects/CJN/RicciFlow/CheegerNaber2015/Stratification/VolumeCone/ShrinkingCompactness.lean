/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.ScaledMetric
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.TangentExistence

/-! Pointed compactness at prescribed shrinking radius units for the original smooth metrics. -/

noncomputable section

open Manifold Filter Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]

/-- Original complete Ricci-lower-bounded spaces have a proper pointed limit along a
subsequence after magnification by any prescribed factors at least one. -/
theorem exists_pointed_limit_at_scales (hn : 1 ≤ n)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ))) (o : ∀ i, M i)
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (ht₁ : ∀ i, t i ≤ 1) :
    letI : ∀ i, MetricSpace (M i) := fun i => (g i).metricSpaceAtScale (t i) (ht i)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (p : Y),
      Metric.TendstoPointedGromovHausdorff (fun j => M (φ j)) (fun j => o (φ j)) p := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using (show n ≠ 0 by omega)⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let G := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  have hG i : RiemannianMetricComplete (G i) := (hg i).scaleMetric _ _
  have hRicG i : RicciBoundedBelow (G i) (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) *
      (-((1 : ℝ)^2))) := by
    have hs : 1 ≤ (t i)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ (ht i)).mpr (ht₁ i))
    simpa only [G, finrank_euclideanSpace_fin, one_pow, mul_neg, mul_one] using
      (hRic i).scaleMetric_of_one_le (by positivity) _ hs
  let S := fun j : ℕ => (j : ℝ) + 2
  have hS j : 1 < S j := by dsimp [S]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hmono : StrictMono S := by
    intro i j hij
    dsimp [S]
    linarith [show (i : ℝ) < j by exact_mod_cast hij]
  have htop : Tendsto S atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, Y, mY, pY, p, h⟩ := exists_pointed_riemannian_limit M G hG o zero_le_one
    S hS hmono htop hRicG
  refine ⟨φ, hφ, Y, mY, pY, p, ?_⟩
  have he : (fun j => (G (φ j)).toPseudoMetricSpace) =
      (fun j => ((g (φ j)).metricSpaceAtScale (t (φ j)) (ht (φ j))).toPseudoMetricSpace) :=
    funext fun j => (g (φ j)).toPseudoMetricSpace_tangent_scale (t (φ j)) (ht (φ j))
  exact Eq.mp (congrArg (fun m => @Metric.TendstoPointedGromovHausdorff
    (fun j => M (φ j)) m (fun j => o (φ j)) Y _ p) he) h

end DifferentialGeometry
