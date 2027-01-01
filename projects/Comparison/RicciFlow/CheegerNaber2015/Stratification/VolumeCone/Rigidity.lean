/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PinchedCharts
import RicciFlow.CheegerNaber2015.Stratification.VolumeConeHypothesis

/-! Centered almost-volume-cone rigidity from the original two Bishop ratios. -/

noncomputable section
open Set Filter Manifold Metric MeasureTheory
open scoped ENNReal NNReal Topology ContDiff Manifold
universe u
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Centered almost-volume-cone rigidity for complete smooth manifolds in dimensions
at least two. The observation scale and the permitted log drop are uniform over all the
original metrics and centers. -/
theorem hasVolumeConeRigidity_of_two_le {n : ℕ} (hn : 2 ≤ n) (v : ℝ) :
    HasVolumeConeRigidity.{u} n v := by
  classical
  intro ε hε
  by_contra! hbad
  let L := fun i : ℕ => (i : ℝ) + 1
  let δ := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have hL i : 1 ≤ L i := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hδ i : 0 < δ i := by dsimp [δ]; positivity
  have hδ₁ i : δ i ≤ 1 := by
    dsimp [δ]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hLlim : Tendsto L atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose M top chart man sep tan σ conn g hg hRic p hvol o ho s hs hst hpin hfail using
    fun i => hbad (L i) (δ i) (δ i) (hL i) (hδ i) (hδ i)
  let : ∀ i, TopologicalSpace (M i) := top
  let : ∀ i, ChartedSpace (Euc n) (M i) := chart
  let : ∀ i, IsManifold (𝓡 n) ∞ (M i) := man
  let : ∀ i, T2Space (M i) := sep
  let : ∀ i, T2Space (TangentBundle (𝓡 n) (M i)) := tan
  let : ∀ i, SigmaCompactSpace (M i) := σ
  let : ∀ i, ConnectedSpace (M i) := conn
  have ht : Tendsto (fun i => (s i : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun i => (s i).property) hst hδlim
  obtain ⟨φ, _, hc⟩ := exists_subsequence_based_cone_charts_of_pinched_window M hn g hg hRic o hs
    (fun i => (hst i).trans (hδ₁ i)) ht hLlim hδlim hpin hε
  obtain ⟨i, hi⟩ := hc.exists
  exact hfail (φ i) hi

end DifferentialGeometry
