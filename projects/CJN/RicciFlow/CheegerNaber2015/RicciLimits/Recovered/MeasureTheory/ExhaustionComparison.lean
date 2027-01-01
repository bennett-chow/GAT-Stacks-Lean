/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.ExhaustionSphere

/-! Exact compact-stage closed-ball masses and sharp comparison at every global center. -/

noncomputable section
open Set Filter Metric TopologicalSpace MeasureTheory
open scoped Topology ENNReal
namespace MeasureTheory.Measure

theorem closedBall_eq_of_compact_stage
    {A Y : Type*} [MetricSpace A] [SecondCountableTopology A] [MetricSpace Y]
    [MeasurableSpace A] [MeasurableSpace Y] [BorelSpace A] [BorelSpace Y]
    (L : NonemptyCompacts A) (μ : Measure A) (ν : Measure Y)
    (k : L → Y) (hk : Isometry k) (b : Y) (R : ℝ)
    (hμ : μ.support ⊆ (L : Set A))
    (hν : ν.restrict (ball b R) = (μ.comap (Subtype.val : L → A)).map k)
    (z : L) (r : ℝ) (hr : dist (k z) b + r < R) :
    ν (closedBall (k z) r) = μ (closedBall (z : A) r) := by
  have hsub : closedBall (k z) r ⊆ ball b R := by
    intro y hy
    have hy' : dist y (k z) ≤ r := hy
    change dist y b < R
    have hh := dist_triangle y (k z) b
    linarith
  have h := congrArg (fun ρ : Measure Y => ρ (closedBall (k z) r)) hν
  rw [restrict_apply isClosed_closedBall.measurableSet, inter_eq_left.mpr hsub,
    map_apply hk.continuous.measurable isClosed_closedBall.measurableSet,
    hk.preimage_closedBall] at h
  have hmap : (μ.comap (Subtype.val : L → A)).map Subtype.val = μ := by
    calc
      _ = μ.restrict (L : Set A) :=
        map_comap_subtype_coe (s := (L : Set A)) L.isCompact.measurableSet μ
      _ = μ := by
        apply restrict_eq_self_of_ae_mem
        rw [ae_iff]
        exact measure_mono_null (compl_subset_compl.mpr hμ) measure_compl_support
  have hh := congrArg (fun ρ : Measure A => ρ (closedBall (z : A) r)) hmap
  rw [map_apply measurable_subtype_coe isClosed_closedBall.measurableSet] at hh
  change (μ.comap (Subtype.val : L → A)) (closedBall z r) = μ (closedBall (z : A) r) at hh
  exact h.trans hh

/-- Sharp local ball comparison passes through a cofinal compact isometric exhaustion. -/
theorem closedBall_ratio_of_compact_exhaustion
    (Z : ℕ → Type*) [∀ m, MetricSpace (Z m)] [∀ m, CompactSpace (Z m)]
    [∀ m, MeasurableSpace (Z m)] [∀ m, BorelSpace (Z m)]
    (L : ∀ m, NonemptyCompacts (Z m)) (μ : ∀ m, Measure (Z m))
    (p : ∀ m, L m) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (k : ∀ m, L m → Y) (hk : ∀ m, Isometry (k m)) (b : Y)
    (hbase : ∀ m, k m (p m) = b)
    (hcap : ∀ m, ball b (R m) ⊆ range (k m)) (ν : Measure Y)
    (hμ : ∀ m, (μ m).support ⊆ (L m : Set (Z m)))
    (hν : ∀ m, ν.restrict (ball b (R m)) =
      ((μ m).comap (Subtype.val : L m → Z m)).map (k m))
    (C : ℝ → ℝ → ℝ≥0∞)
    (hcomp : ∀ m (z : L m) r s, 0 < r → r ≤ s →
      dist (z : Z m) (p m : Z m) + s < R m →
      μ m (closedBall (z : Z m) s) ≤ C r s * μ m (closedBall (z : Z m) r)) :
    ∀ z : Y, ∀ r s : ℝ, 0 < r → r ≤ s →
      ν (closedBall z s) ≤ C r s * ν (closedBall z r) := by
  intro z r s hr hrs
  obtain ⟨m, hm⟩ := (hR.eventually_gt_atTop (dist z b + s)).exists
  have hz : z ∈ ball b (R m) := by change dist z b < R m; linarith
  obtain ⟨x, rfl⟩ := hcap m hz
  have hmr : dist (k m x) b + r < R m := by linarith
  rw [closedBall_eq_of_compact_stage (L m) (μ m) ν (k m) (hk m) b (R m)
      (hμ m) (hν m) x s hm,
    closedBall_eq_of_compact_stage (L m) (μ m) ν (k m) (hk m) b (R m)
      (hμ m) (hν m) x r hmr]
  apply hcomp m x r s hr hrs
  have heq : dist (x : Z m) (p m : Z m) = dist (k m x) b := by
    rw [← hbase m, (hk m).dist_eq]
    rfl
  rw [heq]
  exact hm
end MeasureTheory.Measure
