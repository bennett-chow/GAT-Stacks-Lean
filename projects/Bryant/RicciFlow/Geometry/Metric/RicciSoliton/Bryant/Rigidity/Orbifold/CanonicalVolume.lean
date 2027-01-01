/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.VolumeDescent
import Mathlib.MeasureTheory.Measure.Sum

/-! # Existence and uniqueness of the orbifold Riemannian volume
Distinct centered charts can overlap only at regular points, where the finite-sheet
change of variables identifies their normalized measures. A countable disjointified
cover then glues them into the canonical Borel measure. -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace BryantOrbifold.RiemannianMetric

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] {A : Atlas X}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Chart measures coincide on the overlap of their open footprints. -/
theorem chartMeasure_overlap (g : RiemannianMetric A) (p q : X) :
    let U := range (A.chart p).project ∩ range (A.chart q).project
    (g.chartMeasure p).restrict U = (g.chartMeasure q).restrict U := by
  classical
  by_cases hpq : p = q
  · subst q
    rfl
  apply restrict_eq_of_locally_eq
    ((A.chart p).open_project.isOpen_range.inter
      (A.chart q).open_project.isOpen_range).measurableSet
  intro x hx
  obtain ⟨u, hu⟩ := hx.1
  obtain ⟨v, hv⟩ := hx.2
  have hreg : A.Regular x := by
    by_cases hxp : x = p
    · exact hv ▸ A.regular_away_from_center q v (hv ▸ hxp ▸ hpq)
    · exact hu ▸ A.regular_away_from_center p u (hu ▸ hxp)
  obtain ⟨T⟩ := A.exists_sheets p x u hu hreg
  obtain ⟨L⟩ := A.exists_sheets q x v hv hreg
  let W := (A.chart x).project '' (T.window : Set (A.chart x).Domain)
  let Z := (A.chart x).project '' (L.window : Set (A.chart x).Domain)
  have hW : IsOpen W := (A.chart x).open_project _ T.window.isOpen
  have hZ : IsOpen Z := (A.chart x).open_project _ L.window.isOpen
  refine ⟨W ∩ Z, hW.inter hZ, ⟨⟨_, T.contains, A.center x⟩, ⟨_, L.contains, A.center x⟩⟩, ?_⟩
  intro S hS hsub
  exact (T.chartMeasure_eq g hreg hS (hsub.trans inter_subset_left)).trans
    (L.chartMeasure_eq g hreg hS (hsub.trans inter_subset_right)).symm

/-- There is a Borel measure with all the prescribed normalized chart restrictions. -/
theorem exists_volume (g : RiemannianMetric A) : ∃ μ : Measure X, g.HasVolume μ := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨0, fun x => isEmptyElim x⟩
  | inr h =>
    let O (p : X) := range (A.chart p).project
    have hO (p : X) : IsOpen (O p) := (A.chart p).open_project.isOpen_range
    have hcov : univ ⊆ ⋃ p, O p := fun x _ => mem_iUnion.mpr ⟨x, _, A.center x⟩
    obtain ⟨j, hj⟩ := isLindelof_univ.indexed_countable_subcover O hO hcov
    let B := disjointed (fun n => O (j n))
    have hB (n : ℕ) : MeasurableSet (B n) :=
      MeasurableSet.disjointed (fun i => (hO (j i)).measurableSet) n
    have hBsub (n : ℕ) : B n ⊆ O (j n) := disjointed_le _ _
    let μ := Measure.sum fun n : ℕ => (g.chartMeasure (j n)).restrict (B n)
    refine ⟨μ, fun p S hS hsub => ?_⟩
    have hI (n : ℕ) : MeasurableSet (S ∩ B n) := hS.inter (hB n)
    have heq (n : ℕ) : g.chartMeasure (j n) (S ∩ B n) = g.chartMeasure p (S ∩ B n) := by
      let U := O (j n) ∩ O p
      have hSU : S ∩ B n ⊆ U := fun x hx => ⟨hBsub n hx.2, hsub hx.1⟩
      have he := congrArg (fun k : Measure X => k (S ∩ B n)) (g.chartMeasure_overlap (j n) p)
      change ((g.chartMeasure (j n)).restrict U) (S ∩ B n) =
        ((g.chartMeasure p).restrict U) (S ∩ B n) at he
      simpa only [Measure.restrict_apply (hI n), inter_eq_self_of_subset_left hSU] using he
    have hcover : (⋃ n, S ∩ B n) = S := by
      rw [← inter_iUnion, iUnion_disjointed, eq_univ_of_univ_subset hj, inter_univ]
    have hdis : Pairwise (fun i j : ℕ => Disjoint (S ∩ B i) (S ∩ B j)) :=
      fun i k hik => (disjoint_disjointed (fun n => O (j n)) hik).mono inter_subset_right
        inter_subset_right
    rw [← g.chartMeasure_apply p hS, Measure.sum_apply _ hS]
    calc
      _ = ∑' n, g.chartMeasure p (S ∩ B n) := tsum_congr fun n => by
        rw [Measure.restrict_apply hS, heq n]
      _ = _ := by rw [← measure_iUnion hdis hI, hcover]

/-- The normalized chart restrictions determine a unique measure. -/
theorem HasVolume.unique {g : RiemannianMetric A} {μ ν : Measure X}
    (hμ : g.HasVolume μ) (hν : g.HasVolume ν) : μ = ν := by
  have he : μ.restrict univ = ν.restrict univ := by
    refine restrict_eq_of_locally_eq MeasurableSet.univ fun p _ =>
      ⟨range (A.chart p).project, (A.chart p).open_project.isOpen_range, ⟨_, A.center p⟩, ?_⟩
    intro S hS hsub
    exact (hμ p S hS hsub).trans (hν p S hS hsub).symm
  simpa only [Measure.restrict_univ] using he

/-- The intrinsic volume measure determined by the full orbifold metric. -/
def volume (g : RiemannianMetric A) : Measure X := (g.exists_volume).choose

theorem hasVolume_volume (g : RiemannianMetric A) : g.HasVolume g.volume :=
  g.exists_volume.choose_spec

end BryantOrbifold.RiemannianMetric
