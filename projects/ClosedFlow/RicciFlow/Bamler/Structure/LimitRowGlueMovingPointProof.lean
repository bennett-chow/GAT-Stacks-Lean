/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWindowTiedCompactnessChildren
import RicciFlow.Bamler.Structure.CentredRowMapLocalDistanceProof

/-! # (G′-mv): Theorem 9.31(c) for moving points, proved

Bamler II, arXiv:2008.09298v2, `Thm_smooth_convergence` (Theorem 9.31(c)).

`limitRowGlueMovingPoint` proves the frozen child (G′-mv) `LimitRowGlueMovingPointStatement`
(`LimitRowWindowTiedCompactnessChildren.lean`) with no children, from proved results:

* the point clause `Dg.point_tendsto` at `x`, at whole-sequence slab times that read `t(xₙ)` at
  the index `σ n` (and `lrwspTime` elsewhere), passed to `σ` (`LimitRowAlongPointsConverge.comp'`);
* the local uniform continuity of the glued maps into the rows, `limitRowMapLocalDistance`
  (`CentredRowMapLocalDistanceProof.lean`): `d_{T + t(xₙ)}(ψ_{σ n} x, ψ_{σ n} xₙ) → 0`;
* the stability of convergence within `C` under small same-time perturbations
  (`PointConvergesWithin.of_tendsto_edist`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The distance of two points of a slab slice is the row distance at the untranslated time. -/
theorem lrgmp_slab_edist_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : LimitRow.{u} E Y)
    (τ : Z.slabPair.times) (s : ℝ) (hs : (τ : ℝ) = s) (y z : Z.slabPair.flow.Slice τ) :
    edist y z = riemannianEDistOf (Z.S.base.metric (Z.T + s)) y.val z.val := by
  subst hs
  rw [← Z.shiftMetric_apply]
  rfl

/-- **(G′-mv): Theorem 9.31(c) for moving points** (Bamler II Theorem 9.31(c)). See the module
docstring. -/
theorem limitRowGlueMovingPoint : LimitRowGlueMovingPointStatement.{u} E := by
  classical
  intro _ Y Z htol φ R C hZ a M _ha hlt hS hI hIn hcompat Dg σ hσ x hx xs hxs _hxsS hxst
  have hxw : (x.time : ℝ) ∈ Ioo a 0 := hx.1
  -- whole-sequence slab times reading `t(xₙ)` at `σ n`
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ k, g k = if h : ∃ m, σ m = k then ((xs h.choose).time : ℝ)
      else lrwspTime Z φ x.time k := ⟨_, fun _ => rfl⟩
  have hgσ : ∀ n, g (σ n) = ((xs n).time : ℝ) := fun n => by
    have h : ∃ m, σ m = σ n := ⟨n, rfl⟩
    rw [hg, dite_eq_left h, hσ.injective h.choose_spec]
  have hgmem : ∀ k, g k ∈ Ico (Z (φ (id k))).shiftStart 0 := fun k => by
    by_cases h : ∃ m, σ m = k
    · rw [hg, dite_eq_left h]
      have h1 := hxst h.choose
      rw [h.choose_spec] at h1
      exact h1
    · rw [hg, dite_eq_right h]
      exact Ioo_subset_Ico_self (lrwspTime_mem Z φ _ k)
  have hxst' : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (x.time : ℝ)) :=
    (R.flow.continuous_time.tendsto x).comp hxs
  have hgt : Tendsto g atTop (𝓝 (x.time : ℝ)) := by
    have hl := tendsto_lrwspTime Z φ hlt hxw.1 hxw.2
    intro U hU
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hxst' hU)
    obtain ⟨N', hN'⟩ := eventually_atTop.1 (hl hU)
    rw [mem_map, mem_atTop_sets]
    refine ⟨max (σ N) N', fun k hk => ?_⟩
    change g k ∈ U
    by_cases h : ∃ m, σ m = k
    · rw [hg, dite_eq_left h]
      refine hN _ ?_
      have h1 : σ N ≤ σ h.choose := by
        rw [h.choose_spec]
        exact le_of_max_le_left hk
      exact hσ.le_iff_le.1 h1
    · rw [hg, dite_eq_right h]
      exact hN' k (le_of_max_le_right hk)
  -- the point clause at `x`, along `σ`
  obtain ⟨ys, hys, hc⟩ := (Dg.point_tendsto x hx g hgt hgmem).comp' hσ
  have hyt : ∀ n, ((ys n).time : ℝ) = ((xs n).time : ℝ) := fun n => (hys n).1.trans (hgσ n)
  have hyneg : ∀ n, ((ys n).time : ℝ) < 0 := fun n => (hyt n).trans_lt (hxst n).2
  -- the moved points at the same slab times
  let zs : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime :=
    fun n => (Z (φ (σ n))).slabPointAt (ys n).time (hyneg n) (Dg.map (σ n) (xs n))
  unfold CentredLimitPointsConverge
  refine ⟨zs, fun n => ⟨hyt n, rfl⟩, ?_⟩
  let X : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map σ)).flow.SpaceTime :=
    MetricFlow.SmoothConvergence.extend (P := fun o => limitRowFamily Z φ R (o.map σ)) x ys
  let yo : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map σ)).flow.Slice (X o).time := fun o =>
    match o with
    | none => x.point
    | some n => (zs n).point
  have hd : Tendsto (fun n => edist (yo (some n)) (X (some n)).point) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact Eventually.of_forall fun _ => le_top
    obtain ⟨U, hU, hev⟩ := limitRowMapLocalDistance htol hZ hlt hS
      Dg.toLimitRowSpacetimeMapsAlong' hx (ENNReal.toReal_pos hε.ne' hεt)
    filter_upwards [hσ.tendsto_atTop.eventually hev, hxs hU] with n hn hxn
    have he := lrgmp_slab_edist_eq (Z (φ (σ n))) (ys n).time ((xs n).time : ℝ) (hyt n)
      (zs n).point (ys n).point
    rw [(hys n).2] at he
    have h1 := hn (xs n) hxn ((xs n).time : ℝ) (Or.inr rfl)
    rw [riemannianEDistOf_comm] at h1
    exact he.trans_le (h1.trans_eq (ENNReal.ofReal_toReal hεt))
  have h := hc.of_tendsto_edist (x' := yo) rfl hd
  have hY : (fun o : Option ℕ => (⟨(X o).time, yo o⟩ :
      (limitRowFamily Z φ R (o.map σ)).flow.SpaceTime)) =
      MetricFlow.SmoothConvergence.extend (P := fun o => limitRowFamily Z φ R (o.map σ)) x zs := by
    funext o
    cases o <;> rfl
  exact (pointConvergesWithin_congr hY ∅).1 h

end RicciFlow.Bamler.Structure
