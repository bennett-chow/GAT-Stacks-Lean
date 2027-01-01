/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedTimeContinuation
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof

/-! # A genuine global regular flow box from two-sided survival -/
noncomputable section
open Set Filter Topology TopologicalSpace Manifold Bamler
open Bamler.MetricFlow RicciFlow.Geometry
open scoped Topology Manifold
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hN : I.Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
local notation "𝒮" => F.regularPartSpacetime hI hN hc

/-- Recover any regular point of the base time from surjectivity of its native smooth slice. -/
theorem SliceManifold.exists_val_of_surjective_toSlice {t : ℝ} {n : ℕ} {ht : t ∈ I}
    (hbase : Function.Surjective (SliceManifold.toSlice (F := F) (t := t) (n := n) ht))
    (w : F.regularPart) (hw : (w.val.time : ℝ) = t) :
    ∃ x : SliceManifold F t n, (x : F.regularPart) = w := by
  rcases w with ⟨⟨⟨a, ha⟩, b⟩, hreg⟩
  change a = t at hw
  subst t
  obtain ⟨x, hx⟩ := hbase b
  refine ⟨x, Subtype.ext ?_⟩
  exact (SliceManifold.mk_toSlice ht x).symm.trans (congrArg (fun v =>
    (⟨⟨a, ht⟩, v⟩ : F.SpaceTime)) hx)

/-- Every physical slice of the global worldline flow box is covered, provided the base slice
is covered and every point in the time domain survives back to the base time. -/
theorem exists_surjective_regularChart_of_survival {J : Set ℝ} {t : ℝ} {n : ℕ}
    (hJ : J.OrdConnected) (ho : IsOpen J) (hJI : J ⊆ I) (ht : t ∈ J)
    (hreg : ∀ z : F.SpaceTime, (z.time : ℝ) ∈ J → F.IsRegularPoint z)
    (hbase : Function.Surjective (SliceManifold.toSlice (F := F) (t := t) (n := n) (hJI ht)))
    (hsur : ∀ x : F.regularPart, (x.val.time : ℝ) ∈ J → J ⊆ (𝒮).survivalTimes x) :
    ∃ φ : F.RegularChart, φ.dim = n ∧ φ.times = J ∧
      ∀ r : φ.times, Function.Surjective (φ.slice r) := by
  let U : Opens (SliceManifold F t n) := ⊤
  have hsrc (x : SliceManifold F t n) (_ : x ∈ U) : J ⊆ (𝒮).survivalTimes x :=
    hsur _ (x.time_val.symm ▸ ht)
  let φ := RegularChart.flowBox hI hN hc U hJ hJI
    (fun _ hr => mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hr)) hsrc
  refine ⟨φ, rfl, rfl, ?_⟩
  intro r y
  let z : F.SpaceTime := ⟨⟨r, hJI r.2⟩, y⟩
  let w : F.regularPart := ⟨z, hreg z r.2⟩
  have hback := RicciFlowSpacetime.survivesTo_survivalPoint (hsur w r.2 ht)
  obtain ⟨x, hxe⟩ := SliceManifold.exists_val_of_surjective_toSlice hbase
    ((𝒮).survivalPoint w t) hback.time_eq
  let u : U := ⟨x, Opens.mem_top _⟩
  refine ⟨u, ?_⟩
  have htrack := (hxe.symm ▸ hback.reverse_track).survivalPoint_eq
  have he := SliceManifold.mk_flowBoxSlice hI hN hc U r (hJI r.2) (fun x hx => hsrc x hx r.2) u
  have he' : (⟨⟨r, hJI r.2⟩, φ.slice r u⟩ : F.SpaceTime) = z :=
    he.trans (congrArg Subtype.val htrack)
  exact eq_of_heq (SpaceTime.mk.inj he').2

end Bamler.MetricFlow
