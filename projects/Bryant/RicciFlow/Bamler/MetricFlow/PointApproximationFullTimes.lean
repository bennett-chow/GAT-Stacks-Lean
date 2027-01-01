/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointRepresentation
import RicciFlow.Bamler.MetricFlow.NaturalTopology

/-! # Approximating every limit point from full-time source pairs

The completed Bamler II point-representation theorem is applied after deriving
source time admission from convergence. Only an arbitrary finite source prefix
uses fallback times; eventually all approximating points have the limit time.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace Bamler.MetricFlowPair
universe u v
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Every actual limit point is approached by original source points, at the
same time eventually. Nonempty source time sets permit arbitrary finite prefixes;
no approximating family or source time-admission sequence is supplied. -/
theorem ConvergesWithinOnCompacts.exists_pointConvergesWithin_of_full_times
    (hconv : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected)
    (hfull : ∀ n, I (some n) ⊆ (P (some n)).times)
    (hne : ∀ n, (P (some n)).times.Nonempty)
    {H : ℝ≥0} (hH : ∀ o, (P o).flow.IsHConcentrated H)
    (z : (P none).flow.SpaceTime) :
    ∃ x : ∀ o, (P o).flow.SpaceTime, x none = z ∧
      C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) J ∧
      ∀ᶠ n in atTop, ((x (some n)).time : ℝ) = z.time := by
  classical
  let t : Option ℕ → ℝ := fun o => match o with
    | none => z.time
    | some n => if hz : (z.time : ℝ) ∈ (P (some n)).times then z.time else (hne n).choose
  have ht : ∀ o, t o ∈ (P o).times := by
    rintro (_ | n)
    · exact z.time.2
    · dsimp only [t]
      split_ifs with hz
      · exact hz
      · exact (hne n).choose_spec
  have hadmit : ∀ᶠ n in atTop, (z.time : ℝ) ∈ (P (some n)).times := by
    have hsingle : Icc (z.time : ℝ) z.time ⊆ I none := by
      simpa only [Icc_self, singleton_subset_iff] using (P none).subset z.time.2
    filter_upwards [(hconv z.time z.time hsingle).2.1] with n hn
    exact hfull n (hn.1 ⟨le_rfl, le_rfl⟩)
  have hteq : ∀ᶠ n in atTop, t (some n) = (z.time : ℝ) :=
    hadmit.mono fun n hn => by simp [t, hn]
  have htlim : Tendsto (fun n => t (some n)) atTop (𝓝 (t none)) :=
    (tendsto_congr' hteq).mpr tendsto_const_nhds
  obtain ⟨xs, hx0, hx⟩ := hconv.exists_pointConvergesWithin t ht hI hH htlim z.point
  refine ⟨fun o => ⟨⟨t o, ht o⟩, xs o⟩, ?_, hx, hteq⟩
  exact congrArg (fun p => (⟨z.time, p⟩ : (P none).flow.SpaceTime)) hx0

end Bamler.MetricFlowPair
