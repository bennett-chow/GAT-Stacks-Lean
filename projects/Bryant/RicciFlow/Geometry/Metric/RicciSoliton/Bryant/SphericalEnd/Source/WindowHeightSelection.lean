/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.BlowdownObservableWindow
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeatCircleConvergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyHeightCompactness

/-! # Tracking a single real height through nested subsequences of a measured window -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology
namespace BryantBlueprint.SphericalEnd.ObservableWindow
universe u
variable {W : Set ℝ} {P : ℕ → MetricFlowPair.{u} W} {Q : MetricFlowPair.{u} W}
    (D : ObservableWindow P Q)

/-- A retained actual slice at which all source and target embeddings are defined. -/
structure Time where
  val : ℝ
  good : val ∈ D.good
  source_mem : ∀ n, val ∈ (P n).times
  target_mem : val ∈ Q.times

namespace Time
variable {D} (a : D.Time)

abbrev source (n : ℕ) : (P n).times := ⟨a.val, a.source_mem n⟩
abbrev target : Q.times := ⟨a.val, a.target_mem⟩
abbrev ambient : W := ⟨a.val, D.good_subset a.good⟩

def sourceMap (n : ℕ) : (P n).flow.Slice (a.source n) → D.comparison.Space a.ambient :=
  D.comparison.embedding (some n) ⟨a.val, (D.source_times n).symm ▸ a.source_mem n⟩

def targetMap : Q.flow.Slice a.target → D.comparison.Space a.ambient :=
  D.comparison.embedding none ⟨a.val, D.limit_times.symm ▸ a.target_mem⟩

theorem exists_points (η : ℕ → ℕ) (hη : StrictMono η) (q : Q.flow.Slice a.target) :
    ∃ x : ∀ n, (P (D.subsequence (η n))).flow.Slice (a.source _),
      Tendsto (fun n => a.sourceMap _ (x n)) atTop (𝓝 (a.targetMap q)) := by
  classical
  let : SeparableSpace (D.comparison.Space a.ambient) := D.separable _
  have hd := (D.retained {a.val} (by simpa using a.good)).comp hη.tendsto_atTop
  apply D.comparison.exists_approximating_points_on_retained_slice
    (fun o => (sequenceFamily P Q o).conjugate) (fun n => some (D.subsequence (η n))) none
    a.ambient (fun n => (D.source_times _).symm ▸ a.source_mem _)
    (D.limit_times.symm ▸ a.target_mem)
    (J := ({a.val} : Finset ℝ)) (by simp) hd q
  change q ∈ (Q.conjugate.probability a.target : Measure _).support
  rw [Q.fullSupport]
  exact mem_univ _

end Time

variable {D}

/-- A single centered real height with convergence at every moving target point. -/
structure HeightLimit (a : D.Time) (k : ℕ → ℕ)
    (H : ∀ n, (P n).flow.Slice (a.source n) → ℝ) (L : ℝ≥0) (q : Q.flow.Slice a.target) where
  anchor : ∀ n, (P (k n)).flow.Slice (a.source _)
  value : Q.flow.Slice a.target → ℝ
  lipschitz : LipschitzWith L value
  zero : value q = 0
  anchor_tendsto : Tendsto (fun n => a.sourceMap _ (anchor n)) atTop (𝓝 (a.targetMap q))
  tendsto : ∀ y (x : ∀ n, (P (k n)).flow.Slice (a.source _)),
    Tendsto (fun n => a.sourceMap _ (x n)) atTop (𝓝 (a.targetMap y)) →
    Tendsto (fun n => H _ (x n) - H _ (anchor n)) atTop (𝓝 (value y))

theorem Time.exists_heightLimit (a : D.Time) (η : ℕ → ℕ) (hη : StrictMono η)
    (H : ∀ n, (P n).flow.Slice (a.source n) → ℝ) {L : ℝ≥0}
    (hH : ∀ n, LipschitzWith L (H n)) (q : Q.flow.Slice a.target) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Nonempty (HeightLimit a (D.subsequence ∘ η ∘ σ) H L q) := by
  obtain ⟨o, ho⟩ := a.exists_points η hη q
  let k := D.subsequence ∘ η
  obtain ⟨σ, g, hσ, hg, hq, hh⟩ := @exists_limit_of_lipschitz_heights
    (fun n => (P (k n)).flow.Slice (a.source _)) (fun n => (P (k n)).flow.metric _)
    (Q.flow.Slice a.target) (D.comparison.Space a.ambient) (Q.flow.metric _) (Q.flow.separable _)
    (D.comparison.metric _)
    (fun n => a.sourceMap (k n)) (fun n => D.comparison.isometry_embedding _ _)
    a.targetMap (D.comparison.isometry_embedding _ _) L
    (fun n y => H (k n) y - H (k n) (o n)) (fun n => LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using (hH (k n)).dist_le_mul x y) o
    (fun _ => sub_self _) q ho
  exact ⟨σ, hσ, ⟨fun n => o (σ n), g, hg, hq, ho.comp hσ.tendsto_atTop, hh⟩⟩

end BryantBlueprint.SphericalEnd.ObservableWindow
