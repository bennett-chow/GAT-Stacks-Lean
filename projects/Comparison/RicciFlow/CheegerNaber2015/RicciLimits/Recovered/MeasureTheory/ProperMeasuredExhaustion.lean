/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.InductiveLimitMeasure
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.CompactMeasureTransport
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! A proper metric exhaustion with its canonical unit-normalized full-support measure.
The hypotheses describe compatible finite compact stages; properness and the global measure
are constructed on Mathlib's metric inductive limit. -/

noncomputable section
open Set Metric TopologicalSpace MeasureTheory
namespace TopologicalSpace.NonemptyCompacts
open MeasureTheory MeasureTheory.Measure Metric Filter
open scoped Topology

universe u

theorem exists_proper_measured_exhaustion
    (Z : ℕ → Type u) [∀ n, MetricSpace (Z n)] [∀ n, CompactSpace (Z n)]
    [∀ n, MeasurableSpace (Z n)] [∀ n, BorelSpace (Z n)]
    (L : ∀ n, NonemptyCompacts (Z n))
    (j : ∀ n, L n → L (n + 1)) (hj : ∀ n, Isometry (j n))
    (p : ∀ n, L n) (hp : ∀ n, j n (p n) = p (n + 1))
    (R : ℕ → ℝ) (hR : Monotone R) (hRtop : Tendsto R atTop atTop)
    (hR0 : 1 ≤ R 0) (μ : ∀ n, FiniteMeasure (Z n))
    (hsupp : ∀ n, (μ n : Measure (Z n)).support = (L n : Set (Z n)))
    (hunit : μ 0 (ball (p 0 : Z 0) 1) = 1)
    (hbound : ∀ n, (L n : Set (Z n)) ⊆ closedBall (p n : Z n) (R n))
    (hcapture : ∀ n, ball (p (n + 1) : Z (n + 1)) (R n) ∩
      (L (n + 1) : Set (Z (n + 1))) ⊆ range (fun x : L n => (j n x : Z (n + 1))))
    (hcompat : ∀ n, ((μ n).comap (Subtype.val : L n → Z n)).map
      (fun x => (j n x : Z (n + 1))) =
        (μ (n + 1)).restrict (ball (p (n + 1) : Z (n + 1)) (R n))) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y),
      let : MeasurableSpace Y := borel Y
      let : BorelSpace Y := ⟨rfl⟩
      ∃ (k : ∀ n, L n → Y) (o : Y) (ν : Measure Y),
        (∀ n, Isometry (k n)) ∧ (∀ n, k (n + 1) ∘ j n = k n) ∧
        (∀ n, k n (p n) = o) ∧ (⋃ n, range (k n)) = univ ∧
        (∀ n, ball o (R n) ⊆ range (k n)) ∧
        (∀ n, range (k n) ⊆ closedBall o (R n)) ∧
        IsLocallyFiniteMeasure ν ∧ ν.support = univ ∧ ν (ball o 1) = 1 ∧
        ∀ n, ν.restrict (ball o (R n)) =
          ((μ n : Measure (Z n)).comap (Subtype.val : L n → Z n)).map (k n) := by
  have hcap (n : ℕ) : ball (p (n + 1)) (R n) ⊆ range (j n) := by
    intro x hx
    obtain ⟨y, hy⟩ := hcapture n ⟨hx, x.property⟩
    exact ⟨y, Subtype.ext hy⟩
  let Y := InductiveLimit hj
  let : ProperSpace Y := properSpace_inductiveLimit_of_ball_capture hj p hp R hR hRtop hcap
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let k (n : ℕ) := toInductiveLimit hj n
  let o : Y := k 0 (p 0)
  let ρ (n : ℕ) : Measure (L n) := (μ n : Measure (Z n)).comap Subtype.val
  have hρsupp (n : ℕ) : (ρ n).support = univ := by
    dsimp only [ρ]
    exact Measure.support_comap_subtype_eq_univ (μ n : Measure (Z n))
      (K := (L n : Set (Z n))) (L n).isCompact.isClosed (hsupp n)
  have hρcompat (n : ℕ) : (ρ n).map (j n) =
      (ρ (n + 1)).restrict (ball (p (n + 1)) (R n)) := by
    apply Measure.map_comap_subtype_eq_restrict_of_ambient (μ n) (μ (n + 1))
      (L (n + 1)).isCompact.isClosed (hsupp (n + 1)) (j n) (hj n).continuous
      (p (n + 1)) (R n)
    exact congrArg (fun σ : FiniteMeasure (Z (n + 1)) => (σ : Measure (Z (n + 1))))
      (hcompat n)
  have hν := measure_inductiveLimit_of_ball_restrictions hj p hp R hR hRtop ρ hρcompat hρsupp
  let ν : Measure Y := ⨆ n, (ρ n).map (k n)
  have hunitρ : ρ 0 (ball (p 0) 1) = 1 := by
    have hmap : (ρ 0).map (Subtype.val : L 0 → Z 0) = (μ 0 : Measure (Z 0)) := by
      calc
        (ρ 0).map (Subtype.val : L 0 → Z 0) =
            (μ 0 : Measure (Z 0)).restrict (L 0 : Set (Z 0)) :=
          map_comap_subtype_coe (s := (L 0 : Set (Z 0)))
            (L 0).isCompact.measurableSet (μ 0 : Measure (Z 0))
        _ = (μ 0 : Measure (Z 0)) := by
          apply Measure.restrict_eq_self_of_ae_mem
          rw [ae_iff, ← hsupp 0]
          exact Measure.measure_compl_support
    have hh := congrArg (fun σ : Measure (Z 0) => σ (ball (p 0 : Z 0) 1)) hmap
    rw [Measure.map_apply measurable_subtype_coe measurableSet_ball] at hh
    change ρ 0 (ball (p 0) 1) = (μ 0 : Measure (Z 0)) (ball (p 0 : Z 0) 1) at hh
    rw [hh]
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hunit]
    rfl
  have hunitν : ν (ball o 1) = 1 := by
    have hh := congrArg (fun σ : Measure Y => σ (ball o 1)) (hν.2.2 0)
    rw [Measure.restrict_apply measurableSet_ball,
      inter_eq_left.mpr (ball_subset_ball hR0),
      Measure.map_apply (toInductiveLimit_isometry hj 0).continuous.measurable measurableSet_ball,
      (toInductiveLimit_isometry hj 0).preimage_ball] at hh
    exact hh.trans hunitρ
  refine ⟨Y, inferInstance, inferInstance, k, o, ν,
    (fun n => toInductiveLimit_isometry hj n), (fun n => toInductiveLimit_commute hj n),
    (fun n => toInductiveLimit_basepoint hj p hp n), ?_,
    (fun n => ball_subset_range_toInductiveLimit hj p hp R hR hcap n), ?_,
    hν.1, hν.2.1, hunitν, hν.2.2⟩
  · apply eq_univ_of_forall
    rintro ⟨n, x⟩
    exact mem_iUnion.mpr ⟨n, mem_range_self x⟩
  · intro n y hy
    obtain ⟨x, rfl⟩ := hy
    change dist (k n x) o ≤ R n
    rw [show o = k n (p n) from (toInductiveLimit_basepoint hj p hp n).symm,
      (toInductiveLimit_isometry hj n).dist_eq]
    exact hbound n x.property
end TopologicalSpace.NonemptyCompacts
