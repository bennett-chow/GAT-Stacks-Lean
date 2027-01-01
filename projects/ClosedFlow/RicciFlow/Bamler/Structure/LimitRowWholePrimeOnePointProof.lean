/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeWholeSequencePrimePoint
import RicciFlow.Bamler.Structure.LimitRowWholePrimeOnePointCriterion
import RicciFlow.Bamler.Structure.Thm1528FullSublevelCoverPole

/-! # One point, countably many tests

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 6.10 (journal);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

`limitRowWholePrimeOnePointTests` proves `LimitRowWholePrimeOnePointTestsStatement E`. The test
with index `j`, decoded as `(a, b, m) ∈ ℚ × ℚ × ℕ`, asks at index `k` of a row point `z`, when
`[a, b]` lies in the open past of `p`, that the slab point `(z, sₖ)` satisfy the one-index
conditions of Definition 6.7 on `[a, b]` with tolerance `1/(m+1)` (`onePointSlabGood`).
By `pointConvergesWithin_empty_iff_good` these tests characterize convergence within `C`. The
one-index conditions at index `n` of the correspondence reindexed along `κ` are those of the
correspondence reindexed along the constant `κ n`, at index `0`
(`onePointSlabGood` is stated that way, and the comparison is definitional). The slab point
of a row point at a time `sₖ ∈ (shiftStart, 0)` exists since the pole kernel has full support
there (`thm1528Pole_slabConjugate_support_eq_univ`), and is unique (`onePoint_slab_ext`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A point of the slab pair of a row is determined by its time and its underlying row
point. -/
theorem onePoint_slab_ext [NeZero (Module.finrank ℝ E)] {Y : ℝ} (X : LimitRow.{u} E Y)
    (w w' : X.slabPair.flow.SpaceTime) (ht : (w.time : ℝ) = w'.time)
    (hp : Subtype.val w.point = Subtype.val w'.point) : w = w' := by
  obtain ⟨⟨t, htm⟩, ⟨x, hx⟩⟩ := w
  obtain ⟨⟨t', htm'⟩, ⟨x', hx'⟩⟩ := w'
  change t = t' at ht
  subst ht
  change x = x' at hp
  subst hp
  rfl

/-- **The one-point test at a slab point.** The slab point `w` of the row `Z (φ k)` satisfies,
with the limit point `p`, the one-index conditions of Definition 6.7 on the rational interval
`[a, b]` with tolerance `1/(m+1)`, read in the correspondence reindexed along the constant
`k` at index `0`. -/
def onePointSlabGood [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (p : R.flow.SpaceTime) (k : ℕ) (w : (Z (φ k)).slabPair.flow.SpaceTime) (a b : ℚ)
    (m : ℕ) : Prop :=
  ∃ D, PointGood ((C.reindex (Option.map fun _ : ℕ => k)).restrictTime
      (inter_subset_left : Iic (0 : ℝ) ∩ Icc (a : ℝ) b ⊆ Iic 0))
    (fun o => (extend (P := fun o => limitRowFamily Z φ R (o.map fun _ : ℕ => k)) p
      (fun _ => w) o).time)
    (fun o => (extend (P := fun o => limitRowFamily Z φ R (o.map fun _ : ℕ => k)) p
      (fun _ => w) o).point) 0 ((m : ℝ≥0∞) + 1)⁻¹ D

/-- **Reindexing at one index.** The one-index conditions at index `n` of the correspondence
reindexed along `κ`, for slab points `xs`, are the one-point test at `xs n`. -/
theorem onePointSlabGood_iff [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (p : R.flow.SpaceTime) (κ : ℕ → ℕ) (xs : ∀ n, (Z (φ (κ n))).slabPair.flow.SpaceTime)
    (a b : ℚ) (m n : ℕ) :
    (∃ D, PointGood ((C.reindex (Option.map κ)).restrictTime
        (inter_subset_left : Iic (0 : ℝ) ∩ Icc (a : ℝ) b ⊆ Iic 0))
      (fun o => (extend (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs o).time)
      (fun o => (extend (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs o).point) n
      ((m : ℝ≥0∞) + 1)⁻¹ D) ↔ onePointSlabGood C p (κ n) (xs n) a b m :=
  Iff.rfl

/-- **One point, countably many tests** (`LimitRowWholePrimeOnePointTestsStatement`). -/
theorem limitRowWholePrimeOnePointTests : LimitRowWholePrimeOnePointTestsStatement.{u} E := by
  intro _ Y Z φ R C p s hs hst
  have hA : NullMeasurableSet (Iic (0 : ℝ)) volume := measurableSet_Iic.nullMeasurableSet
  refine ⟨fun j k z => ∀ (a b : ℚ) (m : ℕ), Denumerable.ofNat (ℚ × ℚ × ℕ) j = (a, b, m) →
      Icc (a : ℝ) b ⊆ R.times ∩ Iio (p.time : ℝ) →
      ∀ w : (Z (φ k)).slabPair.flow.SpaceTime, (w.time : ℝ) = s k →
        Subtype.val w.point = z → onePointSlabGood C p k w a b m, ?_, ?_⟩
  · intro κ _ y hy j
    obtain ⟨xs, hxs, hconv⟩ := hy
    have hgood := ((pointConvergesWithin_empty_iff_good _ hA _ _).1 hconv).2
    by_cases hH : Icc ((Denumerable.ofNat (ℚ × ℚ × ℕ) j).1 : ℝ)
        (Denumerable.ofNat (ℚ × ℚ × ℕ) j).2.1 ⊆ R.times ∩ Iio (p.time : ℝ)
    · filter_upwards [hgood _ _ hH (Denumerable.ofNat (ℚ × ℚ × ℕ) j).2.2] with n hn
      intro a b m hj _ w hw1 hw2
      have hw : w = xs n := onePoint_slab_ext _ w (xs n) (hw1.trans (hxs n).1.symm)
        (hw2.trans (hxs n).2.symm)
      subst hw
      rw [hj] at hn
      exact (onePointSlabGood_iff C p κ xs a b m n).1 hn
    · refine Eventually.of_forall fun n a b m hj hab => ?_
      rw [hj] at hH
      exact absurd hab hH
  · intro y hy
    let xs : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime := fun k =>
      ⟨⟨s k, Ioo_subset_Icc_self (hs k)⟩, ⟨y k, Set.eq_univ_iff_forall.1
        ((Z (φ k)).thm1528Pole_slabConjugate_support_eq_univ ⟨s k, hs k⟩) (y k)⟩⟩
    refine ⟨xs, fun k => ⟨rfl, rfl⟩, (pointConvergesWithin_empty_iff_good _ hA _ _).2
      ⟨hst, fun a b hab m => ?_⟩⟩
    obtain ⟨j, hj⟩ : ∃ j, Denumerable.ofNat (ℚ × ℚ × ℕ) j = (a, b, m) :=
      ⟨_, Denumerable.ofNat_encode (a, b, m)⟩
    filter_upwards [hy j] with k hk
    exact (onePointSlabGood_iff C p id xs a b m k).2 (hk a b m hj hab (xs k) rfl rfl)

end RicciFlow.Bamler.Structure
