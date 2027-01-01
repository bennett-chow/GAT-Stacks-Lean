/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportDistance
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes
/-! # Original point approximation from actual compact kernel convergence
Canonical source supports supply genuine approximants. Projection retains the
original correspondence, every retained time and eventually the exact limit time.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
/-- Every full-support limit point has a full original-source approximating family,
with the same time eventually, in the same actual correspondence. -/
theorem exists_pointConvergesWithin_of_compact_kernel_convergence
    {Iinf : Set ℝ} {D : ℕ → Set ℝ} (Finf : MetricFlow.{u} Iinf)
    (F : ∀ n, MetricFlow.{u} (D n)) (ν : Finf.ConjugateHeatFlow)
    (hν : ∀ t, (ν.probability t : Measure (Finf.Slice t)).support = univ)
    (μ : ∀ n, (F n).ConjugateHeatFlow)
    {A J : Set ℝ} (hI : Iinf.OrdConnected) (hne : ∀ n, (D n).Nonempty)
    {H : ℝ≥0} (hHinf : Finf.IsHConcentrated H) (hH : ∀ n, (F n).IsHConcentrated H) :
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let full : ∀ o, MetricFlow.{u} (domains o) := fun o => match o with
      | none => Finf | some n => F n
    ∀ C : Correspondence.{u, v} full A,
      (∀ a b : ℝ, Icc a b ⊆ Iinf →
        volume (Icc a b \ A) = 0 ∧
        (∀ᶠ n in atTop, Icc a b ⊆ D n) ∧
        Tendsto (fun n => (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).fDistanceWithin
          (some n) none (μ n) ν (J ∩ Icc a b)) atTop (𝓝 0)) →
      ∀ z : Finf.SpaceTime,
        ∃ x : ∀ o, (full o).SpaceTime, x none = z ∧
          C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) J ∧
          ∀ᶠ n in atTop, ((x (some n)).time : ℝ) = z.time := by
  classical
  intro domains full C hconv z
  let G : ∀ o, MetricFlow.{u} (domains o) := fun o => match o with
    | none => Finf | some n => (μ n).restrictSupport
  let η : ∀ o, (G o).ConjugateHeatFlow := fun o => match o with
    | none => ν | some n => (μ n).onSupport
  have hη : ∀ o t, ((η o).probability t : Measure ((G o).Slice t)).support = univ := by
    intro o
    cases o with
    | none => exact hν
    | some n => exact (μ n).onSupport_support
  let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o =>
    MetricFlowPair.ofConjugateHeatFlow (G o) (η o) (hη o)
  let Cp : Correspondence.{u, v} (fun o => (P o).flow) A := C.restrictSourceSupport μ
  have hp : MetricFlowPair.ConvergesWithinOnCompacts P Cp J := by
    apply (MetricFlowPair.convergesWithinOnCompacts_iff P Cp J).mpr
    intro a b hab
    refine ⟨(hconv a b hab).1, (hconv a b hab).2.1, ?_⟩
    have he : Cp.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A) =
        (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).restrictSourceSupport μ := by
      unfold Cp restrictSourceSupport restrictTime
      congr 1
      funext o
      cases o <;> rfl
    apply ((hconv a b hab).2.2).congr'
    apply Eventually.of_forall
    intro n
    change _ = (Cp.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).fDistanceWithin
      (some n) none (μ n).onSupport ν (J ∩ Icc a b)
    rw [he]
    exact ((C.restrictTime (inter_subset_left :
      A ∩ Icc a b ⊆ A)).fDistanceWithin_restrictSourceSupport μ n ν (J ∩ Icc a b)).symm
  have hHs : ∀ o, (P o).flow.IsHConcentrated H := by
    intro o
    cases o with
    | none => exact hHinf
    | some n => exact (hH n).restrictSupport (μ n)
  obtain ⟨xs, hx0, hx, ht⟩ := hp.exists_pointConvergesWithin_of_full_times hI
    (fun _ => subset_rfl) hne hHs z
  let tm : ∀ o, (P o).times := fun o => (xs o).time
  have hxs : Cp.PointConvergesWithin tm
      (fun o => match o with | none => (xs none).point | some n => (xs (some n)).point) J := by
    convert hx using 1
    funext o
    cases o <;> rfl
  have hfull := (C.restrictSourceSupport_pointConvergesWithin_iff μ tm
    (xs none).point (fun n => (xs (some n)).point) J).mp hxs
  let xp : ∀ o, (full o).Slice (tm o) := fun o => match o with
    | none => (xs none).point | some n => (xs (some n)).point.val
  let x : ∀ o, (full o).SpaceTime := fun o => ⟨tm o, xp o⟩
  exact ⟨x, hx0, hfull, ht⟩

end Bamler.MetricFlow.Correspondence
