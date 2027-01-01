/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Bamler.MetricFlow.NaturalTopology
/-! # Eventual equality of point families preserves convergence in the same correspondence -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} F A}

/-- A finite or otherwise eventually absent change of source points preserves point convergence. -/
theorem PointConvergesWithin.congr_eventually
    {x y : ∀ o, (F o).SpaceTime} {J : Set ℝ}
    (h : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) J)
    (h0 : x none = y none) (he : ∀ᶠ k in atTop, x (some k) = y (some k)) :
    C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) J := by
  apply (C.pointConvergesWithin_iff _ _ _).mpr
  obtain ⟨ht,hc⟩ := (C.pointConvergesWithin_iff _ _ _).mp h
  constructor
  · have hy := ht.congr' (he.mono fun k hk => congrArg (fun z => (z.time : ℝ)) hk)
    simpa only [h0] using hy
  · intro a b hab
    have hab' : Icc a b ⊆ I none ∩ Iio ((x none).time : ℝ) := by simpa only [h0] using hab
    obtain ⟨hJ, heJ, E, hE, hgood, hvol, hw⟩ := hc a b hab'
    refine ⟨?_, ?_, E, hE, ?_, hvol, ?_⟩
    · simpa only [h0] using hJ
    · filter_upwards [heJ,he] with k hk hke
      simpa only [hke] using hk
    · filter_upwards [hgood,he] with k hk hke
      simpa only [h0,hke] using hk
    · intro ε hε
      filter_upwards [hw ε hε,he] with k hk hke
      intro t hn hnone hc htE
      have hn' : t ∈ I (some k) ∩ Iio ((x (some k)).time : ℝ) := by
        simpa only [hke] using hn
      have hnone' : t ∈ I none ∩ Iio ((x none).time : ℝ) := by
        simpa only [h0] using hnone
      have hrow {o : Option ℕ} (z w : (F o).SpaceTime) (hzw : z = w)
          (s : I o) (hsz : s ≤ z.time) (hsw : s ≤ w.time) :
          (F o).kernelProbability s z.time hsz z.point =
            (F o).kernelProbability s w.time hsw w.point := by
        subst w
        rfl
      have hh := hk t hn' hnone' hc htE
      change wassersteinOnePrimal
        (((F (some k)).kernelProbability ⟨t, hn'.1⟩ (x (some k)).time hn'.2.le
          (x (some k)).point).map
            ((C.restrictTime inter_subset_left).embedding (some k) ⟨t,hc.1⟩))
        (((F none).kernelProbability ⟨t, hnone'.1⟩ (x none).time hnone'.2.le
          (x none).point).map
            ((C.restrictTime inter_subset_left).embedding none ⟨t,hc.2⟩)) ≤ ε at hh
      rw [hrow _ _ hke _ _ hn.2.le, hrow _ _ h0 _ _ hnone.2.le] at hh
      exact hh
end Bamler.MetricFlow.Correspondence
