/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Exact local-to-global image bounds and finite-piece slack removal

Source: Chow--Jiang--Naber, working revision V200, Chapter2,
p:spherical:embedded_c1_image, and Chapter6,
c:reifenberg:intrinsic_old_spherical_image.
The exact maps, original metric and arbitrary queried subsets are retained.
-/

open Set MeasureTheory
open scoped ENNReal

namespace MeasureTheory

/-- Bounds on every carrier subset in a countable measurable cover
combine with the same constant, without counting overlaps of the cover. -/
theorem measure_image_le_of_countable_cover
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → Y) (C : ℝ≥0∞)
    (Γ : Set X) (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n))
    (hlocal : ∀ n, ∀ T ⊆ Γ ∩ A n, ν (f '' T) ≤ C * μ T)
    (S : Set X) (hSΓ : S ⊆ Γ) (hS : S ⊆ ⋃ n, A n) :
    ν (f '' S) ≤ C * μ S := by
  let B := disjointed A
  have hB (n : ℕ) : MeasurableSet (B n) := MeasurableSet.disjointed hA n
  have hcover : S ⊆ ⋃ n, B n := by simpa only [B, iUnion_disjointed] using hS
  have hdecomp : S = ⋃ n, S ∩ B n := by
    rw [← inter_iUnion, inter_eq_left.mpr hcover]
  have hsum : (∑' n, μ (S ∩ B n)) = μ S := by
    calc
      (∑' n, μ (S ∩ B n)) = ∑' n, (μ.restrict S) (B n) := by
        congr 1
        funext n
        rw [Measure.restrict_apply (hB n), inter_comm]
      _ = (μ.restrict S) (⋃ n, B n) :=
        (measure_iUnion (disjoint_disjointed A) hB).symm
      _ = μ S := Measure.restrict_apply_superset hcover
  calc
    ν (f '' S) = ν (⋃ n, f '' (S ∩ B n)) := by
      congr 1
      rw [← image_iUnion, ← hdecomp]
    _ ≤ ∑' n, ν (f '' (S ∩ B n)) := measure_iUnion_le _
    _ ≤ ∑' n, C * μ (S ∩ B n) :=
      ENNReal.tsum_le_tsum fun n => hlocal n _
        (fun x hx => ⟨hSΓ hx.1, disjointed_subset A n hx.2⟩)
    _ = C * ∑' n, μ (S ∩ B n) := ENNReal.tsum_mul_left
    _ = C * μ S := by rw [hsum]

end MeasureTheory

open Set MeasureTheory
open scoped ENNReal

namespace MeasureTheory

/-- A uniform local image bound on a Lindelof carrier holds on every subset
of that carrier. Countable disjointization preserves the original constant. -/
theorem measure_image_le_of_locally_le
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → Y) (C : ℝ≥0∞)
    {Γ : Set X} (hΓ : IsLindelof Γ)
    (hlocal : ∀ x ∈ Γ, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      ∀ T ⊆ Γ ∩ O, ν (f '' T) ≤ C * μ T)
    (S : Set X) (hS : S ⊆ Γ) : ν (f '' S) ≤ C * μ S := by
  classical
  rcases Γ.eq_empty_or_nonempty with hΓempty | ⟨a, ha⟩
  · have hSempty : S = ∅ := subset_empty_iff.mp (hΓempty ▸ hS)
    simp only [hSempty, image_empty, measure_empty, mul_zero, le_refl]
  choose O hOo hmem hbound using fun x : Γ => hlocal x x.property
  have hcover : Γ ⊆ ⋃ x : Γ, O x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨J, hJcount, hJcover⟩ := hΓ.elim_countable_subcover O hOo hcover
  have hJne : J.Nonempty := by
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hJcover ha)
    obtain ⟨hxJ, _⟩ := mem_iUnion.mp hx
    exact ⟨x, hxJ⟩
  obtain ⟨e, he⟩ := hJcount.exists_eq_range hJne
  apply measure_image_le_of_countable_cover μ ν f C Γ (fun n => O (e n))
    (fun n => (hOo (e n)).measurableSet) (fun n => hbound (e n)) S hS
  intro x hx
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hJcover (hS hx))
  obtain ⟨hyJ, hyO⟩ := mem_iUnion.mp hy
  obtain ⟨n, rfl⟩ := he ▸ hyJ
  exact mem_iUnion.mpr ⟨n, hyO⟩

end MeasureTheory

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace MeasureTheory

private theorem image_bound_remove_slack
    {A B : ℝ≥0∞} (hB : B ≠ (⊤ : ℝ≥0∞)) (L : ℝ≥0) (k : ℕ)
    (h : ∀ K C : ℝ≥0, L < K → 1 < C → A ≤ ((K * C : ℝ≥0) : ℝ≥0∞) ^ k * B) :
    A ≤ (L : ℝ≥0∞) ^ k * B := by
  have hcont : Continuous (fun t : ℝ =>
      ENNReal.ofReal (((L : ℝ) + t) * (1 + t)) ^ k * B) :=
    (ENNReal.continuous_mul_const hB).comp
      ((ENNReal.continuous_pow k).comp (ENNReal.continuous_ofReal.comp
        ((continuous_const.add continuous_id).mul (continuous_const.add continuous_id))))
  have hlim := (hcont.tendsto 0).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply ge_of_tendsto (by
    simpa only [add_zero, mul_one, ENNReal.ofReal_coe_nnreal] using hlim)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < t := ht
  let K : ℝ≥0 := ⟨(L : ℝ) + t, by positivity⟩
  let C : ℝ≥0 := ⟨1 + t, by positivity⟩
  have hLK : L < K := by change (L : ℝ) < (L : ℝ) + t; linarith
  have hC : 1 < C := by change (1 : ℝ) < 1 + t; linarith
  change A ≤ ENNReal.ofReal ((K : ℝ) * (C : ℝ)) ^ k * B
  rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul]
  exact h K C hLK hC

/-- Local image bounds with arbitrary multiplicative slack imply the exact
bound on a Lindelof carrier with locally finite old mass. The finite-mass
localization is used before sending the constants to their limits. -/
theorem measure_image_le_of_locally_slack_le
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → Y) (L : ℝ≥0) (k : ℕ)
    {Γ : Set X} (hΓ : IsLindelof Γ)
    (hfinite : ∀ x ∈ Γ, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ μ (Γ ∩ O) ≠ (⊤ : ℝ≥0∞))
    (hlocal : ∀ K C : ℝ≥0, L < K → 1 < C →
      ∀ x ∈ Γ, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ∀ T ⊆ Γ ∩ O, ν (f '' T) ≤ ((K * C : ℝ≥0) : ℝ≥0∞) ^ k * μ T)
    (S : Set X) (hS : S ⊆ Γ) :
    ν (f '' S) ≤ (L : ℝ≥0∞) ^ k * μ S := by
  apply measure_image_le_of_locally_le μ ν f ((L : ℝ≥0∞) ^ k) hΓ ?_ S hS
  intro x hx
  obtain ⟨O, hO, hxO, hfin⟩ := hfinite x hx
  refine ⟨O, hO, hxO, ?_⟩
  intro T hT
  have hTfinite : μ T ≠ (⊤ : ℝ≥0∞) := ne_top_of_le_ne_top hfin (measure_mono hT)
  apply image_bound_remove_slack hTfinite L k
  intro K C hLK hC
  exact measure_image_le_of_locally_le μ ν f
    (((K * C : ℝ≥0) : ℝ≥0∞) ^ k) hΓ (hlocal K C hLK hC) T
      (hT.trans inter_subset_left)

end MeasureTheory
