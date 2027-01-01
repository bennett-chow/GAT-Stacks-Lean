/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowConvergentRadiusFloorAlongProof

/-! # Capture of row points converging to a regular point by the glued maps

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(c),
l.5430), direction "only if", at varying times.

`limitRowSliceChartCaptureAtRegular`, with no children: for glued maps `Dg` along the whole
sequence tied to the convergence (`LimitRowSpacetimeMapsAlong''`, e.g. from
`limitRowSlab_nonempty_mapsAlong''`), a regular point `z` with `t(z) ∈ (w, 0)` and row points
`(p m, s m)` of the rows `φ ∘ κ` converging to `z` within `C`, there is a regular chart `c` with
`z = c(q₀, t(z))` and `t(z)` an **interior** chart time, with a compact piece
`Q = c(V' × [t(z) - ε, t(z) + ε]) ⊆ ℛ*`, such that for every neighbourhood `V` of `q₀`,
eventually `p m = Dg.map (κ m) c(q', s m)` with `q' ∈ V`.

At constant times `s m = t(z)` this is the capture at the slice `t(z)`: then `p m` is the
image of `q'` under the slice chart `q ↦ Dg.map (κ m) c(q, t(z))`.

The proof is the argument of the proved `limitRowConvergentRadiusFloorAlong`, without the
contradiction:

* `z ∈ ℛ*` (`limitRowRegularStar`, proved; `ℛ = ℛ*` is not assumed) and the chart piece
  `limitRow_regularChartPiece` about `z`; floors `ρ'` at `Dg.map k θ`, `θ ∈ Q`
  (`radius_lower`, `density_lower`, ages in `[a/2, 2a]`, `a = -t(z)`);
* the clamped times `σ' k → t(z)` on the whole sequence, equal to `s m` at `k = κ m`
  eventually, and `Dg.point_tendsto` at them, passed to `κ`;
* the varying capture `limitRowSpacetimeMapsSliceCaptureVarying` applied to the glued points
  `Dg.map (κ m) z` gives them the floor `ρ'`; `limitRowFloorPointsCloseVarying` gives
  `d(p m, Dg.map (κ m) z) → 0`; the varying capture again writes `p m` as a chart point.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*` nor the static-limit times clause is a binder.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Classical in
/-- A sequence on the whole index set that reads `s m` at the index `κ m` and `t₀` elsewhere
tends to `t₀` once `s` does. -/
theorem tendsto_lrsc_spread {κ : ℕ → ℕ} (hκ : StrictMono κ) {s : ℕ → ℝ} {t₀ : ℝ}
    (hs : Tendsto s atTop (𝓝 t₀)) :
    Tendsto (fun k => if h : ∃ m, κ m = k then s h.choose else t₀) atTop (𝓝 t₀) := by
  intro U hU
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs hU)
  rw [mem_map, mem_atTop_sets]
  refine ⟨κ N, fun k hk => ?_⟩
  change (if h : ∃ m, κ m = k then s h.choose else t₀) ∈ U
  split_ifs with h
  · refine hN _ ?_
    have hk' : κ N ≤ κ h.choose := by
      rw [h.choose_spec]
      exact hk
    exact hκ.le_iff_le.1 hk'
  · exact mem_of_mem_nhds hU

open scoped Classical in
/-- At the index `κ m` the spread sequence reads `s m`. -/
theorem lrsc_spread_apply {κ : ℕ → ℕ} (hκ : StrictMono κ) (s : ℕ → ℝ) (t₀ : ℝ) (m : ℕ) :
    (if h : ∃ m', κ m' = κ m then s h.choose else t₀) = s m := by
  split_ifs with h
  · rw [hκ.injective h.choose_spec]
  · exact absurd ⟨m, rfl⟩ h

open scoped Classical in
/-- **Capture of row points converging to a regular point by the glued maps** (Theorem 9.31(c);
see the module docstring). The chart time `t(z)` is interior to the chart times, and the chart
piece `Q ⊆ ℛ*` with its neighbourhood `V'` is returned with the chart, so that consumers read
the fields of `Dg` on `Q` in the same chart. -/
theorem limitRowSliceChartCaptureAtRegular [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {M : ℕ} {w : ℝ}
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w))
    (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M w hI hIn hcompat id)
    {z : R.flow.SpaceTime} (hz : z ∈ R.flow.regularPart) (hzw : (z.time : ℝ) ∈ Ioo w 0)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) {s : ℕ → ℝ} {p : ∀ m, (Z (φ (κ m))).M}
    (hconv : LimitRowPointsConvergeWithin C κ s p z) :
    ∃ (c : R.flow.RegularChart) (q₀ : c.Carrier) (ht₀ : (z.time : ℝ) ∈ interior c.times),
      z = c.toSpaceTime (q₀, ⟨z.time, interior_subset ht₀⟩) ∧
      ∃ V' ∈ 𝓝 q₀, ∃ ε : ℝ, 0 < ε ∧ ∃ Q : Set R.flow.SpaceTime, IsCompact Q ∧
        Q ⊆ limitRowStar Z φ R C M w hI hIn hcompat ∧
        (∀ θ ∈ Q, (θ.time : ℝ) ∈ Icc ((z.time : ℝ) - ε) ((z.time : ℝ) + ε)) ∧
        (∀ q' ∈ V', ∀ (τ : ℝ) (hτ : τ ∈ c.times), |τ - z.time| ≤ ε →
          c.toSpaceTime (q', ⟨τ, hτ⟩) ∈ Q) ∧
        ∀ V ∈ 𝓝 q₀, ∀ᶠ m in atTop, ∃ q' ∈ V, ∃ hτ : s m ∈ c.times,
          p m = Dg.map (κ m) (c.toSpaceTime (q', ⟨s m, hτ⟩)) := by
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = -(z.time : ℝ) := ⟨_, rfl⟩
  have ha : 0 < a := by linarith [hzw.2]
  have hxp : LimitRowAlongPointsConverge C κ s p z := hconv
  have hs : Tendsto s atTop (𝓝 (z.time : ℝ)) := by
    obtain ⟨xs, hxs, hc⟩ := hxp
    have h := ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hc).1
    exact h.congr fun n => (hxs n).1
  have hzstar : z ∈ limitRowStar Z φ R C M w hI hIn hcompat :=
    mem_limitRowStar_of_regularStar (limitRowRegularStar.{u} E) htol hZ hS hI hIn hcompat hz hzw
  -- the chart piece
  have hm0 : 0 < min (a / 2) (((z.time : ℝ) - w) / 2) :=
    lt_min (half_pos ha) (by linarith [hzw.1])
  have hm1 : min (a / 2) (((z.time : ℝ) - w) / 2) ≤ a / 2 := min_le_left _ _
  have hm2 : min (a / 2) (((z.time : ℝ) - w) / 2) ≤ ((z.time : ℝ) - w) / 2 := min_le_right _ _
  obtain ⟨c, q₀, ht₀, hpc, V', hV', ε, hε, hεle, Q, hQc, hQs, hQt, hVQ⟩ :=
    limitRow_regularChartPiece htol hZ hS hI hIn hcompat hz hm0
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  refine ⟨c, q₀, ht₀, hpc, V', hV', ε, hε, Q, hQc, hQs, hQt, hVQ, ?_⟩
  intro V hV
  let D := Dg.toLimitRowSpacetimeMapsAlong'
  -- floors of `D` on `Q`, at the ages `-t(θ) ∈ [a/2, 2a]`
  obtain ⟨r, hr, hrQ⟩ := D.radius_lower Q hQc hQs
  obtain ⟨η, hη, cc, hcc, hcQ⟩ := D.density_lower Q hQc hQs
  have hB : 0 < |Real.log cc| + (Module.finrank ℝ E : ℝ) / 2 *
      (|Real.log (2 * Real.pi * a)| + |Real.log (8 * Real.pi * a)|) + 1 := by positivity
  set ρ' := min r (|Real.log cc| + (Module.finrank ℝ E : ℝ) / 2 *
      (|Real.log (2 * Real.pi * a)| + |Real.log (8 * Real.pi * a)|) + 1)⁻¹ with hρ'def
  have hρ' : 0 < ρ' := lt_min hr (inv_pos.mpr hB)
  have hfloorQ : ∀ᶠ k in atTop, ∀ θ ∈ Q,
      (Z (φ k)).RegularScaleFloor' (-(θ.time : ℝ)) ρ' (D.map k θ) := by
    filter_upwards [hrQ, hcQ] with k hk1 hk2 θ hθ
    have hθt := hQt θ hθ
    have hσ : -(θ.time : ℝ) ∈ Icc (a / 2) (2 * a) :=
      ⟨by linarith [hθt.2], by linarith [hθt.1]⟩
    have h1 : ENNReal.ofReal r ≤ curvatureRadius (Z (φ k)).S (D.map k θ)
        ((Z (φ k)).T + -(-(θ.time : ℝ))) := by
      rw [neg_neg]
      exact hk1 θ hθ
    have h2 : cc ≤ (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T (D.map k θ)
        ((Z (φ k)).T + -(-(θ.time : ℝ)) + 0) := by
      rw [neg_neg]
      exact hk2 0 ⟨by linarith, hη.le⟩ θ hθ
    refine (limitRow_regularScaleFloor'_of_floors _ hr hcc _ h1 h2).mono hρ'
      (min_le_min le_rfl ?_)
    exact inv_anti₀ (by positivity) (regularScaleFloor_log_bound ha (Nat.cast_nonneg _) hσ)
  -- the clamped times on the whole sequence
  set g : ℕ → ℝ := fun k => if h : ∃ m, κ m = k then s h.choose else (z.time : ℝ) with hgdef
  have hgt : Tendsto g atTop (𝓝 (z.time : ℝ)) := tendsto_lrsc_spread hκ hs
  set σ' : ℕ → ℝ := fun k => max (min (g k) ((z.time : ℝ) / 2)) (Z (φ k)).shiftStart
    with hσ'def
  have hσ'mem : ∀ k, σ' k ∈ Ico (Z (φ (id k))).shiftStart 0 := by
    intro k
    have h1 : (Z (φ k)).shiftStart ≤ -1 := by
      have h0 := (Z (φ k)).tolerance_mem.1
      have h1 : 1 ≤ (Z (φ k)).tolerance⁻¹ := (one_le_inv₀ h0).2 (Z (φ k)).tolerance_mem.2.le
      simp only [LimitRow.shiftStart, splittingStart, one_pow, mul_one, zero_sub]
      linarith
    refine ⟨le_max_right _ _, max_lt ?_ (by linarith)⟩
    exact (min_le_right _ _).trans_lt (by linarith [hzw.2])
  have hσ'eq : ∀ᶠ k in atTop, σ' k = g k := by
    filter_upwards [limitRow_eventually_shiftStart_le htol hZ.1
        ((2 * (z.time : ℝ) + w) / 3 - 1),
      hgt.eventually (Ioo_mem_nhds (show (2 * (z.time : ℝ) + w) / 3 < z.time by
        linarith [hzw.1]) (show (z.time : ℝ) < (z.time : ℝ) / 2 by linarith [hzw.2]))]
      with k hk1 hk2
    simp only [hσ'def]
    rw [min_eq_left hk2.2.le, max_eq_left (by linarith [hk2.1])]
  have hσ't : Tendsto σ' atTop (𝓝 (z.time : ℝ)) :=
    hgt.congr' (hσ'eq.mono fun k hk => hk.symm)
  -- the times along `κ`
  set τ : ℕ → ℝ := fun m => σ' (κ m) with hτdef
  have hτt : Tendsto τ atTop (𝓝 (z.time : ℝ)) := hσ't.comp hκ.tendsto_atTop
  have hτeq : ∀ᶠ m in atTop, τ m = s m := by
    filter_upwards [hκ.tendsto_atTop.eventually hσ'eq] with m hm
    simp only [hτdef]
    rw [hm]
    exact lrsc_spread_apply hκ s _ m
  have hτε : ∀ᶠ m in atTop, |τ m - z.time| ≤ ε := by
    filter_upwards [hτt.eventually (Metric.closedBall_mem_nhds _ hε)] with m hm
    rwa [Real.dist_eq] at hm
  have hy : LimitRowAlongPointsConverge C κ τ (fun m => D.map (κ m) z) z :=
    (Dg.point_tendsto z hzstar σ' hσ't hσ'mem).comp' hκ
  have hP : c.toSpaceTime (q₀, ⟨z.time, interior_subset ht₀⟩) ∈
      limitRowStar Z φ R C M w hI hIn hcompat := by
    rw [← hpc]
    exact hzstar
  -- the glued points `D.map (κ m) z` are chart points at the times `τ m`, with floors
  have hA := limitRowSpacetimeMapsSliceCaptureVarying.{u} (E := E) Y Z φ R C M w hI hIn
    hcompat _ D c q₀ (z.time : ℝ) ht₀ hP κ hκ τ hτt (fun m => D.map (κ m) z)
    (fun r hr => Eventually.of_forall fun m => by
      simp only [id]
      rw [← hpc, riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 hr) V' hV'
  have hall : ∀ᶠ m in atTop,
      (Z (φ (κ m))).RegularScaleFloor' (-τ m) ρ' (D.map (κ m) z) ∧ τ m = s m := by
    filter_upwards [hA, hκ.tendsto_atTop.eventually hfloorQ, hτeq, hτε] with m hAk hQk hτk hεk
    obtain ⟨q', hq'V, hτc, hmap⟩ := hAk
    have hmap' : D.map (κ m) z = D.map (κ m) (c.toSpaceTime (q', ⟨τ m, hτc⟩)) := hmap
    refine ⟨?_, hτk⟩
    rw [hmap']
    have h := hQk _ (hVQ q' hq'V (τ m) hτc hεk)
    exact h
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp hall
  have hσ₀ : StrictMono (fun k : ℕ => k + K0) := fun _ _ h => Nat.add_lt_add_right h K0
  have hx' : LimitRowAlongPointsConverge C (fun k => κ (k + K0))
      (fun k => s (k + K0)) (fun k => p (k + K0)) z :=
    hxp.comp' hσ₀
  have hy' : LimitRowAlongPointsConverge C (fun k => κ (k + K0))
      (fun k => -(-τ (k + K0))) (fun k => D.map (κ (k + K0)) z) z := by
    have e : (fun k => -(-τ (k + K0))) = fun k => τ (k + K0) := funext fun k => neg_neg _
    rw [e]
    exact hy.comp' hσ₀
  have hage : Tendsto (fun k => -τ (k + K0)) atTop (𝓝 a) := by
    rw [hadef]
    exact (hτt.comp (tendsto_add_atTop_nat K0)).neg
  have hd := limitRowFloorPointsCloseVarying.{u} (E := E) Y Z htol φ R C hZ a ha ρ' hρ'
    (fun k => κ (k + K0)) (hκ.comp hσ₀) (fun k => -τ (k + K0)) hage
    (fun k => s (k + K0)) (fun k => p (k + K0))
    (fun k => D.map (κ (k + K0)) z) z
    (Eventually.of_forall fun k => by
      rw [neg_neg]
      exact ((hK0 (k + K0) (Nat.le_add_left _ _)).2).symm)
    (fun k => (hK0 (k + K0) (Nat.le_add_left _ _)).1) hx' hy'
  have hd' : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      riemannianEDistOf ((Z (φ (κ (k + K0)))).S.base.metric
          ((Z (φ (κ (k + K0)))).T + τ (k + K0)))
        (D.map (κ (k + K0)) (c.toSpaceTime (q₀, ⟨z.time, interior_subset ht₀⟩)))
        (p (k + K0)) < ENNReal.ofReal r := by
    intro r hr
    filter_upwards [hd r hr] with k hk
    rw [← hpc, riemannianEDistOf_comm, ← sub_neg_eq_add]
    exact hk
  have hcap := limitRowSpacetimeMapsSliceCaptureVarying.{u} (E := E) Y Z φ R C M w hI
    hIn hcompat _ D c q₀ (z.time : ℝ) ht₀ hP (fun k => κ (k + K0)) (hκ.comp hσ₀)
    (fun k => τ (k + K0)) (hτt.comp (tendsto_add_atTop_nat K0)) (fun k => p (k + K0)) hd' V hV
  obtain ⟨K1, hK1⟩ := eventually_atTop.mp hcap
  rw [eventually_atTop]
  refine ⟨K1 + K0, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = j + K0 := ⟨m - K0, by omega⟩
  obtain ⟨q', hq'V, hτc, hxe⟩ := hK1 j (by omega)
  have hτs : τ (j + K0) = s (j + K0) := (hK0 (j + K0) (by omega)).2
  have hτc' : s (j + K0) ∈ c.times := hτs ▸ hτc
  refine ⟨q', hq'V, hτc', ?_⟩
  have e : (⟨τ (j + K0), hτc⟩ : c.times) = ⟨s (j + K0), hτc'⟩ := Subtype.ext hτs
  rw [← e]
  exact hxe

end RicciFlow.Bamler.Structure
