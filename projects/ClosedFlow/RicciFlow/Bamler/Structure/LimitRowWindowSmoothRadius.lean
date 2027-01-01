/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWindowSmoothSubseqPiece
import RicciFlow.Bamler.Structure.Thm1528WindowStarCompareProof
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusFloorProof

/-! # Witness independence of Definition 9.20 on limit-row windows

Bamler II (Inventiones 2023), Definition 9.20, Theorem 9.21 and Lemma 9.23; Bamler III,
arXiv:2009.03243v2, `Cl_rrm_RRstar_conv` (a), (b) in the proof of `Lem_tdrrm`.

`limitRowWindowSmoothRadius` proves `LimitRowWindowSmoothRadiusStatement`
(`LimitRowWindowSmoothSubseqPiece.lean`): at a point `x` of `ℛ*` of a window, the row curvature
radii along every family `x_k → x` converging within the window correspondence have positive
`liminf`.

## The argument

* *Floor at the witness.* The Definition 9.20 witness `w` at `x` has `|Rm| ≤ ρ⁻²` on
  `P(w_k; ρ)` in the regular parts of the window rows. Far out in the tail the slab start of the
  row lies below `a` (`LimitRow.shiftStart_tendsto_atBot`), and
  `selbr_ofReal_le_slabRadius_of_rmBoundedOn` with `selbr_ofReal_le_rowRadius_of_slab` give
  `r_Rm(w_k) ≥ r/2` in the original rows, for `r = min(ρ, √c)`, `c = min((t(x) - a)/2, -t(x)/2)`.
* *Proximity.* The uniform charts of Lemma 9.23 (`lemma923_chart_uniform_bounded`) and the fixed
  worldlines of window-row charts (`LimitRow.windowRegularChart_worldline`) give
  `d_{g_k(t(w_k))}(w_k, x_k) → 0` (`tendsto_edist_of_worldline`), along a further subsequence of
  every subsequence (taken inside the tail where the slab start lies below `a`).
* *Comparison.* `r_Rm` is `1`-Lipschitz in space with `|∂_t r_Rm²| ≤ C(n)`, so both families have
  the same `liminf` of radii (`curvatureRadius_liminf_limsup_eq_of_tendsto`).

This is the argument of `selbr_window_compare_of_smooth_gen` and `thm1560WindowStarSlabFloor`,
without their global hypothesis `∀ k, shiftStart < a`. No radius transfer, Nash transfer,
`ℛ ⊆ ℛ*` or window null statement is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open scoped ENNReal NNReal Topology Manifold
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness independence of Definition 9.20 on limit-row windows** (Bamler II Theorem 9.21,
Lemma 9.23; see the module docstring). -/
theorem limitRowWindowSmoothRadius : LimitRowWindowSmoothRadiusStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hS hIn W hsm hconv
  have hsm' := hsm
  obtain ⟨w⟩ := hsm'
  set t : ℝ := ((W none).time : ℝ) with ht_def
  have htw : t ∈ Ioo a 0 := (W none).time.2.1.2
  -- the tail in which the slab start lies below `a`
  have hev : ∀ᶠ j in atTop, (Z (φ (j + M))).shiftStart < a :=
    ((LimitRow.shiftStart_tendsto_atBot Z hlim).comp
      (hZ.1.tendsto_atTop.comp (tendsto_add_atTop_nat M))).eventually (eventually_lt_atBot a)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  -- the floor at the witness points
  set c : ℝ := min ((t - a) / 2) (-t / 2) with hc_def
  have hcpos : 0 < c := lt_min (by linarith [htw.1]) (by linarith [htw.2])
  have hc1 : c ≤ (t - a) / 2 := min_le_left _ _
  have hc2 : c ≤ -t / 2 := min_le_right _ _
  set r : ℝ := min w.scale (Real.sqrt c) with hr_def
  have hr : 0 < r := lt_min w.scale_pos (Real.sqrt_pos.mpr hcpos)
  have hrρ : r ≤ w.scale := min_le_left _ _
  have hr2 : r ^ 2 ≤ c := by
    calc r ^ 2 ≤ Real.sqrt c ^ 2 := pow_le_pow_left₀ hr.le (min_le_right _ _) 2
      _ = c := Real.sq_sqrt hcpos.le
  have htime : Tendsto (fun k => ((w.point k).time : ℝ)) atTop (𝓝 t) := w.converges.1
  have hfloor : ∀ᶠ k in atTop, ENNReal.ofReal (r / 2) ≤
      curvatureRadius (Z (φ (k + M))).S (w.point k).point.val
        ((Z (φ (k + M))).T + ((w.point k).time : ℝ)) := by
    filter_upwards [w.curvature, Metric.tendsto_nhds.mp htime c hcpos, hev] with k hk hd hlt
    obtain ⟨h, hRm⟩ := hk
    rw [Real.dist_eq, abs_lt] at hd
    have hslab := selbr_ofReal_le_slabRadius_of_rmBoundedOn Z R (φ (k + M)) a _ _ _
      ⟨w.point k, h⟩ hr hrρ (fun s hs => ⟨⟨?_, ?_⟩, ?_, ?_⟩) hRm
    · have hr2' : 0 < r / 2 := half_pos hr
      refine selbr_ofReal_le_rowRadius_of_slab Z R (φ (k + M)) _ hr2'
        ((ENNReal.ofReal_lt_ofReal_iff hr).2 (half_lt_self hr) |>.trans_le hslab) ?_
      intro s hs
      have hsq : (r / 2) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr2'.le (half_le_self hr.le) 2
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · linarith [hs.1]
    · linarith [hs.2]
    · linarith [hs.1]
    · linarith [hs.2]
  -- the witness family and the uniform charts of Lemma 9.23
  let X : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime := extend (W none) w.point
  have h0 : X none = W none := rfl
  have hX : (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0) := w.converges
  obtain ⟨Wn, hWn, hcharts⟩ := uniformChartAt_of_export
    (P := limitRowWindow Z φ R M a) (C := limitRowWindowCorrespondence Z φ R C M a)
    (J := ∅ ∩ Ioo a 0) _ _ _ (lemma923_chart_uniform_bounded hS _ _ _) (W none) hsm
    (limitRowWindow_htop (W none))
  have hext : ∀ (Xs : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime) (κ : ℕ → ℕ),
      (fun o : Option ℕ => Xs (o.map κ)) = extend
        (P := fun o : Option ℕ => limitRowWindow Z φ R M a (o.map κ))
        (Xs none) (fun k => Xs (some (κ k))) := by
    intro Xs κ
    funext o
    cases o <;> rfl
  -- proximity, along a further subsequence of every subsequence inside the tail
  have hprox : Tendsto (fun k => riemannianEDistOf ((Z (φ (k + M))).shiftMetric
      ((X (some k)).time : ℝ)) (X (some k)).point.val (W (some k)).point.val) atTop
      (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    apply eventually_of_forall_subseq
    intro σ₀ hσ₀
    have hadd : StrictMono (fun i : ℕ => i + N) := fun i j hij => Nat.add_lt_add_right hij N
    let σ : ℕ → ℕ := σ₀ ∘ (fun i : ℕ => i + N)
    have hσ : StrictMono σ := hσ₀.comp hadd
    have hσN : ∀ k, N ≤ σ k := fun k => (Nat.le_add_left N k).trans (hσ₀.id_le (k + N))
    obtain ⟨ns, hns, Q, hcover, hbelow⟩ := hcharts σ hσ
    have hm : StrictMono (σ ∘ ns) := hσ.comp hns
    obtain ⟨⟨p, t'⟩, hpt⟩ := hcover (mem_of_mem_nhds hWn)
    obtain ⟨s, hs, hts⟩ := hbelow (Q.lim.toSpaceTime (p, t')) ⟨(p, t'), rfl⟩
    have hti := Q.mem_interior_times (hS.comp_strictMono hm) p t'.2
      (hS.fullyDefined none hs) hts
    have hx := (pointConvergesWithin_congr (hext X (σ ∘ ns)) _).mp (hX.comp_strictMono hm)
    have hx' := (pointConvergesWithin_congr (hext W (σ ∘ ns)) _).mp
      (hconv.comp_strictMono hm)
    rw [h0, ← hpt] at hx
    rw [← hpt] at hx'
    have hd := tendsto_edist_of_worldline
      (P := fun o : Option ℕ => limitRowWindow Z φ R M a (o.map (σ ∘ ns)))
      (C := (limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map (σ ∘ ns)))
      (M := fun k => (Z (φ ((σ ∘ ns) k + M))).M)
      (fun k (z : (limitRowWindow Z φ R M a (some ((σ ∘ ns) k))).flow.SpaceTime) =>
        (show (Z (φ ((σ ∘ ns) k + M))).M from z.point.val))
      (fun k t => riemannianEDistOf ((Z (φ ((σ ∘ ns) k + M))).shiftMetric t))
      (fun k t => riemannianEDistOf_comm _)
      (fun k t => riemannianEDistOf_triangle _)
      (fun k c t ht y z => rfl)
      (fun k c _ _ hab y s t => LimitRow.windowRegularChart_worldline _ a
        (hN _ (hσN (ns k))) c (hS.hConcentrated (some ((σ ∘ ns) k))) hab y s t)
      Q p hti (fun k => X (some ((σ ∘ ns) k))) (fun k => W (some ((σ ∘ ns) k))) hx hx'
    exact ⟨(fun i : ℕ => i + N) ∘ ns, hadd.comp hns, ENNReal.tendsto_nhds_zero.mp hd ε hε⟩
  -- comparison of the two families
  have h1 : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 t) := htime
  have h2 : Tendsto (fun k => ((W (some k)).time : ℝ)) atTop (𝓝 t) := hconv.1
  have hgap : Tendsto (fun k => |((Z (φ (k + M))).T + ((W (some k)).time : ℝ)) -
      ((Z (φ (k + M))).T + ((X (some k)).time : ℝ))|) atTop (𝓝 0) := by
    have h := (h2.sub h1).abs
    rw [sub_self, abs_zero] at h
    refine h.congr fun k => ?_
    congr 1
    ring
  have hdist : Tendsto (fun k => riemannianEDistOf ((Z (φ (k + M))).S.base.metric
      ((Z (φ (k + M))).T + ((X (some k)).time : ℝ))) (X (some k)).point.val
      (W (some k)).point.val) atTop (𝓝 0) := by
    refine hprox.congr fun k => ?_
    rw [← LimitRow.shiftMetric_apply]
  obtain ⟨hli, -⟩ := curvatureRadius_liminf_limsup_eq_of_tendsto
    (fun k => (Z (φ (k + M))).S) (fun k => (Z (φ (k + M))).isSolutionOn)
    (fun k => (Z (φ (k + M))).interval) (fun k => (Z (φ (k + M))).regular)
    (fun k => (X (some k)).point.val) (fun k => (W (some k)).point.val)
    (fun k => (Z (φ (k + M))).T + ((W (some k)).time : ℝ))
    (fun k => (Z (φ (k + M))).T + ((X (some k)).time : ℝ))
    (Eventually.of_forall fun k => ⟨(Z (φ (k + M))).T_add_mem_D (W (some k)).time.2.1.1,
      (Z (φ (k + M))).T_add_mem_D (X (some k)).time.2.1.1⟩) hgap hdist
  change 0 < liminf (fun k => curvatureRadius (Z (φ (k + M))).S (W (some k)).point.val
    ((Z (φ (k + M))).T + ((W (some k)).time : ℝ))) atTop
  rw [← hli]
  exact (ENNReal.ofReal_pos.mpr (half_pos hr)).trans_le
    (le_liminf_of_le (by isBoundedDefault) hfloor)

end RicciFlow.Bamler.Structure
