/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.ProperMeasuredExhaustion

/-! Interior null spheres pass from compact stages to every positive-radius global sphere. -/

noncomputable section
open Set Filter Metric TopologicalSpace MeasureTheory
open scoped Topology
namespace MeasureTheory.Measure

private theorem sphere_eq_of_compact_stage
    {A Y : Type*} [MetricSpace A] [SecondCountableTopology A] [MetricSpace Y]
    [MeasurableSpace A] [MeasurableSpace Y] [BorelSpace A] [BorelSpace Y]
    (L : NonemptyCompacts A) (μ : Measure A) (ν : Measure Y)
    (k : L → Y) (hk : Isometry k) (b : Y) (R : ℝ)
    (hμ : μ.support ⊆ (L : Set A))
    (hν : ν.restrict (ball b R) = (μ.comap (Subtype.val : L → A)).map k)
    (z : L) (r : ℝ) (hr : dist (k z) b + r < R) :
    ν (sphere (k z) r) = μ (sphere (z : A) r) := by
  have hsub : sphere (k z) r ⊆ ball b R := by
    intro y hy
    have hy' : dist y (k z) = r := hy
    change dist y b < R
    have hh := dist_triangle y (k z) b
    rw [hy'] at hh
    linarith
  have h := congrArg (fun ρ : Measure Y => ρ (sphere (k z) r)) hν
  rw [restrict_apply isClosed_sphere.measurableSet, inter_eq_left.mpr hsub,
    map_apply hk.continuous.measurable isClosed_sphere.measurableSet, hk.preimage_sphere] at h
  have hmap : (μ.comap (Subtype.val : L → A)).map Subtype.val = μ := by
    calc
      _ = μ.restrict (L : Set A) :=
        map_comap_subtype_coe (s := (L : Set A)) L.isCompact.measurableSet μ
      _ = μ := by
        apply restrict_eq_self_of_ae_mem
        rw [ae_iff]
        exact measure_mono_null (compl_subset_compl.mpr hμ) measure_compl_support
  have hh := congrArg (fun ρ : Measure A => ρ (sphere (z : A) r)) hmap
  rw [map_apply measurable_subtype_coe isClosed_sphere.measurableSet] at hh
  change (μ.comap (Subtype.val : L → A)) (sphere z r) = μ (sphere (z : A) r) at hh
  exact h.trans hh

theorem sphere_eq_zero_of_compact_exhaustion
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
    (hsphere : ∀ m (z : L m) r, 0 < r → dist (z : Z m) (p m : Z m) + r < R m →
      μ m (sphere (z : Z m) r) = 0) :
    ∀ z : Y, ∀ r : ℝ, 0 < r → ν (sphere z r) = 0 := by
  intro z r hr
  obtain ⟨m, hm⟩ := (hR.eventually_gt_atTop (dist z b + r)).exists
  have hz : z ∈ ball b (R m) := by change dist z b < R m; linarith
  obtain ⟨x, rfl⟩ := hcap m hz
  rw [sphere_eq_of_compact_stage (L m) (μ m) ν (k m) (hk m) b (R m)
    (hμ m) (hν m) x r hm]
  apply hsphere m x r hr
  have heq : dist (x : Z m) (p m : Z m) = dist (k m x) b := by
    rw [← hbase m, (hk m).dist_eq]
    rfl
  rw [heq]
  exact hm
end MeasureTheory.Measure
