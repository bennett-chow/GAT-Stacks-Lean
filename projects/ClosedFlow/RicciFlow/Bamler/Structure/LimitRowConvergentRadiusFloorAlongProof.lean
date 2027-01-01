/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialSplitSmallConcentration
import RicciFlow.Bamler.Structure.WeakBckwdsDevAlong2VaryingProof
import RicciFlow.Bamler.Structure.LimitRowConvergentPointFloorProof

/-! # Curvature-radius floors along row points converging at varying times

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(c),
l.5430), direction "only if", at varying times; Bamler III, arXiv:2009.03243v2,
`Cl_rrm_RRstar_conv` (a), l.4764.

`limitRowConvergentRadiusFloorAlong` proves `LimitRowConvergentRadiusFloorAlongStatement`
(`WeakBckwdsDevRowRadialSplitSmallConcentration.lean`) with no children, by the argument of the
proved constant-time `limitRowConvergentPointFloor`. Write `t₀ = t(p) = -a < 0`.

* By contradiction, a subsequence `j` along which `r_Rm(x (j m), T + s (j m)) < 1/(m + 1)`.
* On the window `(-a - 1, 0)`: `p ∈ ℛ*`, a regular chart `c` at `p = c(q₀, t₀)` with `t₀`
  interior to its times, and a compact `Q = c(K₀ × [t₀ - ε, t₀ + ε]) ⊆ ℛ*`
  (`limitRow_regularChartPiece`). Glued maps `D` along `κ ∘ j ∘ ns` tied to the convergence
  (`limitRowGlueMapsCoreTendsto'`); `radius_lower` and `density_lower` on `Q` give a floor `ρ'`
  at `D.map k θ`, at the age `-t(θ)`, for all `θ ∈ Q` (the ages lie in `[a/2, 2a]`, so one
  constant serves, `regularScaleFloor_log_bound`).
* With the clamped times `τ k → t₀` (equal to `s (j (ns k))` eventually): the varying capture
  `limitRowSpacetimeMapsSliceCaptureVarying`, applied to the points `D.map k p` themselves,
  writes `D.map k p = D.map k c(q', τ k)` with `c(q', τ k) ∈ Q`, so `D.map k p` has the floor
  `ρ'` at the time `T + τ k`.
* `limitRowFloorPointsCloseVarying` then gives `d_{T + τ k}(x, D.map k p) → 0`, and the varying
  capture again writes the row points as `D.map k c(q', τ k)`, with the floor `ρ'`: this
  contradicts `1/(m + 1) < ρ'`.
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

/-- The density constant of `limitRow_regularScaleFloor'_of_floors` is bounded uniformly for
ages `σ ∈ [a/2, 2a]`. -/
theorem regularScaleFloor_log_bound {a c σ n : ℝ} (ha : 0 < a) (hn : 0 ≤ n)
    (hσ : σ ∈ Icc (a / 2) (2 * a)) :
    |-Real.log c - n / 2 * Real.log (4 * Real.pi * σ)| + 1 ≤
      |Real.log c| + n / 2 * (|Real.log (2 * Real.pi * a)| + |Real.log (8 * Real.pi * a)|) +
        1 := by
  have hπ := Real.pi_pos
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have h1 : Real.log (2 * Real.pi * a) ≤ Real.log (4 * Real.pi * σ) :=
    Real.log_le_log (by positivity) (by nlinarith [hσ.1])
  have h2 : Real.log (4 * Real.pi * σ) ≤ Real.log (8 * Real.pi * a) :=
    Real.log_le_log (by positivity) (by nlinarith [hσ.2])
  have hL : |Real.log (4 * Real.pi * σ)| ≤
      |Real.log (2 * Real.pi * a)| + |Real.log (8 * Real.pi * a)| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log (2 * Real.pi * a)),
      le_abs_self (Real.log (8 * Real.pi * a)), abs_nonneg (Real.log (2 * Real.pi * a)),
      abs_nonneg (Real.log (8 * Real.pi * a))]
  have hn2 : 0 ≤ n / 2 := by linarith
  have h3 : |-Real.log c - n / 2 * Real.log (4 * Real.pi * σ)| ≤
      |Real.log c| + n / 2 * |Real.log (4 * Real.pi * σ)| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (Real.log c), neg_abs_le (Real.log c),
      mul_le_mul_of_nonneg_left (le_abs_self (Real.log (4 * Real.pi * σ))) hn2,
      mul_le_mul_of_nonneg_left (neg_abs_le (Real.log (4 * Real.pi * σ))) hn2]
  linarith [mul_le_mul_of_nonneg_left hL hn2]

/-- **A regular chart piece about a regular point.** About `p ∈ ℛ` with
`[t(p) - ε₀, t(p) + ε₀] ⊆ (w, 0)`: a regular chart `c` with `p = c(q₀, t(p))` and `t(p)` interior
to its times, a neighbourhood `V` of `q₀`, `0 < ε ≤ ε₀` and a compact `Q ⊆ ℛ*` at times in
`[t(p) - ε, t(p) + ε]` containing every `c(q', τ)` with `q' ∈ V` and `|τ - t(p)| ≤ ε`. -/
theorem limitRow_regularChartPiece [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {M : ℕ} {w : ℝ}
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)) {p : R.flow.SpaceTime}
    (hp : p ∈ R.flow.regularPart) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hwin : Icc ((p.time : ℝ) - ε₀) ((p.time : ℝ) + ε₀) ⊆ Ioo w 0) :
    ∃ (c : R.flow.RegularChart) (q₀ : c.Carrier) (ht₀ : (p.time : ℝ) ∈ interior c.times),
      p = c.toSpaceTime (q₀, ⟨p.time, interior_subset ht₀⟩) ∧
      ∃ V ∈ 𝓝 q₀, ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ∃ Q : Set R.flow.SpaceTime, IsCompact Q ∧
        Q ⊆ limitRowStar Z φ R C M w hI hIn hcompat ∧
        (∀ θ ∈ Q, (θ.time : ℝ) ∈ Icc ((p.time : ℝ) - ε) ((p.time : ℝ) + ε)) ∧
        ∀ q' ∈ V, ∀ (τ : ℝ) (hτ : τ ∈ c.times), |τ - p.time| ≤ ε →
          c.toSpaceTime (q', ⟨τ, hτ⟩) ∈ Q := by
  obtain ⟨c, hct, ⟨q₀, t'⟩, hq⟩ := hp
  have ht' : (t' : ℝ) = p.time := by rw [← hq]; rfl
  have hp0 : (p.time : ℝ) < 0 :=
    (hwin ⟨by linarith, by linarith⟩ : (p.time : ℝ) ∈ Ioo w 0).2
  have hRn' : ∀ t : ℝ, t < 0 → R.times ∈ 𝓝 t := fun t ht => by
    rw [hZ.2.1]
    exact Iic_mem_nhds ht
  have hRn : R.times ∈ 𝓝 (p.time : ℝ) := hRn' _ hp0
  rw [nhdsWithin_eq_nhds.2 hRn] at hct
  have ht₀ : (p.time : ℝ) ∈ interior c.times := mem_interior_iff_mem_nhds.2 hct
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.mp (interior_mem_nhds.2 hct)
  have hεpos : 0 < min ε₀ (ε₁ / 2) := lt_min hε₀ (half_pos hε₁)
  have hεle₁ : min ε₀ (ε₁ / 2) ≤ ε₁ / 2 := min_le_right _ _
  have hεle₀ : min ε₀ (ε₁ / 2) ≤ ε₀ := min_le_left _ _
  set ε := min ε₀ (ε₁ / 2) with hεdef
  set J : Set ℝ := Icc ((p.time : ℝ) - ε) ((p.time : ℝ) + ε) with hJ
  have hJint : ∀ τ ∈ J, τ ∈ interior c.times := fun τ hτ => hball (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hτ.1, hτ.2])
  have hJw : J ⊆ Ioo w 0 := fun τ hτ => hwin ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hJc : IsCompact ((↑) ⁻¹' J : Set c.times) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 fun τ hτ => interior_subset (hJint τ hτ)]
    exact isCompact_Icc
  have : LocallyCompactSpace c.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
  obtain ⟨K₀, hK₀c, hK₀n⟩ := exists_compact_mem_nhds q₀
  refine ⟨c, q₀, ht₀, ?_, K₀, hK₀n, ε, hεpos, hεle₀,
    c.toSpaceTime '' (K₀ ×ˢ ((↑) ⁻¹' J : Set c.times)),
    (hK₀c.prod hJc).image c.isOpenEmbedding_toSpaceTime.continuous, ?_, ?_, ?_⟩
  · conv_lhs => rw [← hq]
    congr 2
    exact Subtype.ext ht'
  · rintro _ ⟨⟨q', τ⟩, ⟨-, hτ⟩, rfl⟩
    exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hZ hS hI hIn hcompat
      (c.isRegularPoint (q', τ)
        (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hJint τ hτ))))
      (hJw hτ)
  · rintro _ ⟨⟨q', τ⟩, ⟨-, hτ⟩, rfl⟩
    exact hτ
  · intro q' hq' τ hτ hτε
    rw [abs_le] at hτε
    exact ⟨(q', ⟨τ, hτ⟩), ⟨hq', by linarith [hτε.1], by linarith [hτε.2]⟩, rfl⟩

variable (E) in
/-- **Curvature-radius floors along row points converging at varying times, with no
children** (`LimitRowConvergentRadiusFloorAlongStatement`; see the module docstring). -/
theorem limitRowConvergentRadiusFloorAlong :
    LimitRowConvergentRadiusFloorAlongStatement.{u} E := by
  intro _ Y Z htol φ R C hZ κ hκ s x p hp hpt hxp
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = -(p.time : ℝ) := ⟨_, rfl⟩
  have ha : 0 < a := by linarith
  have hs : Tendsto s atTop (𝓝 (p.time : ℝ)) := by
    obtain ⟨xs, hxs, hc⟩ := hxp
    have h := ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hc).1
    exact h.congr fun n => (hxs n).1
  by_contra hcon
  -- the window `(-a - 1, 0)`
  obtain ⟨N, hN⟩ := hZ.exists_setting_restrict htol (-a - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hpstar : p ∈ limitRowStar Z φ R C N (-a - 1) hI hIn hcompat :=
    mem_limitRowStar_of_regularStar (limitRowRegularStar.{u} E) htol hZ hS hI hIn hcompat hp
      ⟨by linarith, by linarith⟩
  -- a chart piece about `p`
  have hm0 : 0 < min (a / 2) (1 / 2) := lt_min (half_pos ha) (by norm_num)
  have hm1 : min (a / 2) (1 / 2) ≤ a / 2 := min_le_left _ _
  have hm2 : min (a / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  obtain ⟨c, q₀, ht₀, hpc, V, hV, ε, hε, hεle, Q, hQc, hQs, hQt, hVQ⟩ :=
    limitRow_regularChartPiece htol hZ hS hI hIn hcompat hp hm0
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  -- a subsequence along which the floors `1 / (m + 1)` fail
  have hfreq : ∀ m : ℕ, ∃ᶠ k in atTop, N ≤ k ∧
      ¬ (ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤
        curvatureRadius (Z (φ (κ k))).S (x k) ((Z (φ (κ k))).T + s k)) := by
    intro m
    have h : ¬ ∀ᶠ k in atTop, ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤
        curvatureRadius (Z (φ (κ k))).S (x k) ((Z (φ (κ k))).T + s k) :=
      fun hev => hcon ⟨1 / ((m : ℝ) + 1), by positivity, hev⟩
    rw [Filter.not_eventually] at h
    exact (h.and_eventually (eventually_ge_atTop N)).mono fun k hk => ⟨hk.2, hk.1⟩
  obtain ⟨j, hj, hjP⟩ := Filter.extraction_forall_of_frequently hfreq
  -- glued maps along `κ ∘ j ∘ ns`, tied to the convergence
  obtain ⟨ns, hns, G, hG⟩ := limitRowGlueMapsCoreTendsto'.{u} Y Z htol φ R C hZ (-a - 1) N
    hlt hS hI hIn hcompat (fun m => κ (j m)) (hκ.comp hj)
  have hκ₀ : StrictMono (fun k => κ (j (ns k))) := hκ.comp (hj.comp hns)
  let D := G.toSpacetimeMapsAlong' htol hZ hlt hS hκ₀
  -- floors of `D` on `Q`, at the ages `-t(θ) ∈ [a/2, 2a]`
  obtain ⟨r, hr, hrQ⟩ := D.radius_lower Q hQc hQs
  obtain ⟨η, hη, cc, hcc, hcQ⟩ := D.density_lower Q hQc hQs
  have hB : 0 < |Real.log cc| + (Module.finrank ℝ E : ℝ) / 2 *
      (|Real.log (2 * Real.pi * a)| + |Real.log (8 * Real.pi * a)|) + 1 := by positivity
  set ρ' := min r (|Real.log cc| + (Module.finrank ℝ E : ℝ) / 2 *
      (|Real.log (2 * Real.pi * a)| + |Real.log (8 * Real.pi * a)|) + 1)⁻¹ with hρ'def
  have hρ' : 0 < ρ' := lt_min hr (inv_pos.mpr hB)
  have hfloorQ : ∀ᶠ k in atTop, ∀ θ ∈ Q,
      (Z (φ (κ (j (ns k))))).RegularScaleFloor' (-(θ.time : ℝ)) ρ' (D.map k θ) := by
    filter_upwards [hrQ, hcQ] with k hk1 hk2 θ hθ
    have hθt := hQt θ hθ
    have hσ : -(θ.time : ℝ) ∈ Icc (a / 2) (2 * a) :=
      ⟨by linarith [hθt.2], by linarith [hθt.1]⟩
    have h1 : ENNReal.ofReal r ≤ curvatureRadius (Z (φ (κ (j (ns k))))).S (D.map k θ)
        ((Z (φ (κ (j (ns k))))).T + -(-(θ.time : ℝ))) := by
      rw [neg_neg]
      exact hk1 θ hθ
    have h2 : cc ≤ (Z (φ (κ (j (ns k))))).K (Z (φ (κ (j (ns k))))).p
        (Z (φ (κ (j (ns k))))).T (D.map k θ)
        ((Z (φ (κ (j (ns k))))).T + -(-(θ.time : ℝ)) + 0) := by
      rw [neg_neg]
      exact hk2 0 ⟨by linarith, hη.le⟩ θ hθ
    refine (limitRow_regularScaleFloor'_of_floors _ hr hcc _ h1 h2).mono hρ'
      (min_le_min le_rfl ?_)
    exact inv_anti₀ (by positivity) (regularScaleFloor_log_bound ha (Nat.cast_nonneg _) hσ)
  -- the clamped times
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℕ → ℝ, τ = fun k => max (min (s (j (ns k))) (-a / 2)) (-a - 1 / 2) :=
    ⟨_, rfl⟩
  have hs' : Tendsto (fun k => s (j (ns k))) atTop (𝓝 (p.time : ℝ)) :=
    hs.comp (hj.comp hns).tendsto_atTop
  have hτt : Tendsto τ atTop (𝓝 (p.time : ℝ)) := by
    have h := (hs'.min (tendsto_const_nhds (x := -a / 2))).max
      (tendsto_const_nhds (x := -a - 1 / 2))
    rw [min_eq_left (by linarith), max_eq_left (by linarith)] at h
    rw [hτdef]
    exact h
  have hτeq : ∀ᶠ k in atTop, τ k = s (j (ns k)) := by
    filter_upwards [hs'.eventually (Ioo_mem_nhds (show -a - 1 / 2 < (p.time : ℝ) by linarith)
      (show (p.time : ℝ) < -a / 2 by linarith))] with k hk
    rw [hτdef]
    exact (congrArg (max · _) (min_eq_left hk.2.le)).trans (max_eq_left hk.1.le)
  have hτε : ∀ᶠ k in atTop, |τ k - p.time| ≤ ε := by
    filter_upwards [hτt.eventually (Metric.closedBall_mem_nhds _ hε)] with k hk
    rwa [Real.dist_eq] at hk
  have hτmem : ∀ k, τ k ∈ Ico (Z (φ (((fun m => κ (j m)) ∘ ns) k))).shiftStart 0 := by
    intro k
    have hk : N ≤ κ (j (ns k)) := (hjP (ns k)).1.trans (hκ.id_le _)
    have h := hlt (κ (j (ns k)) - N)
    rw [Nat.sub_add_cancel hk] at h
    have hτ1 : -a - 1 / 2 ≤ τ k := by rw [hτdef]; exact le_max_right _ _
    have hτ2 : τ k ≤ -a / 2 := by
      rw [hτdef]
      exact max_le (min_le_right _ _) (by linarith)
    exact ⟨by simp only [Function.comp]; linarith, by linarith⟩
  have hy := hG p hpstar τ hτt hτmem
  have hP : c.toSpaceTime (q₀, ⟨p.time, interior_subset ht₀⟩) ∈
      limitRowStar Z φ R C N (-a - 1) hI hIn hcompat := by
    rw [← hpc]
    exact hpstar
  -- the glued points `D.map k p` are chart points at the times `τ k`, with floors
  have hA := limitRowSpacetimeMapsSliceCaptureVarying.{u} (E := E) Y Z φ R C N (-a - 1) hI hIn
    hcompat _ D c q₀ (p.time : ℝ) ht₀ hP id strictMono_id τ hτt (fun k => D.map k p)
    (fun r hr => Eventually.of_forall fun k => by
      simp only [id]
      rw [← hpc, riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 hr) V hV
  have hall : ∀ᶠ k in atTop,
      (Z (φ (κ (j (ns k))))).RegularScaleFloor' (-τ k) ρ' (D.map k p) ∧
      (∀ θ ∈ Q, (Z (φ (κ (j (ns k))))).RegularScaleFloor' (-(θ.time : ℝ)) ρ' (D.map k θ)) ∧
      τ k = s (j (ns k)) ∧ |τ k - p.time| ≤ ε := by
    filter_upwards [hA, hfloorQ, hτeq, hτε] with k hAk hQk hτk hεk
    obtain ⟨q', hq'V, hτc, hmap⟩ := hAk
    have hmap' : D.map k p = D.map k (c.toSpaceTime (q', ⟨τ k, hτc⟩)) := hmap
    refine ⟨?_, hQk, hτk, hεk⟩
    rw [hmap']
    exact hQk _ (hVQ q' hq'V (τ k) hτc hεk)
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp hall
  have hσ₀ : StrictMono (fun k : ℕ => k + K0) := fun _ _ h => Nat.add_lt_add_right h K0
  -- the row points are close to the glued points
  have hxp' : LimitRowAlongPointsConverge C κ s x p := hxp
  have hx' : LimitRowAlongPointsConverge C (fun k => κ (j (ns (k + K0))))
      (fun k => s (j (ns (k + K0)))) (fun k => x (j (ns (k + K0)))) p :=
    hxp'.comp' (hj.comp (hns.comp hσ₀))
  have hy' : LimitRowAlongPointsConverge C (fun k => κ (j (ns (k + K0))))
      (fun k => -(-τ (k + K0))) (fun k => D.map (k + K0) p) p := by
    have e : (fun k => -(-τ (k + K0))) = fun k => τ (k + K0) := funext fun k => neg_neg _
    rw [e]
    exact hy.comp' hσ₀
  have hage : Tendsto (fun k => -τ (k + K0)) atTop (𝓝 a) := by
    rw [hadef]
    exact (hτt.comp (tendsto_add_atTop_nat K0)).neg
  have hd := limitRowFloorPointsCloseVarying.{u} (E := E) Y Z htol φ R C hZ a ha ρ' hρ'
    (fun k => κ (j (ns (k + K0)))) (hκ₀.comp hσ₀) (fun k => -τ (k + K0)) hage
    (fun k => s (j (ns (k + K0)))) (fun k => x (j (ns (k + K0))))
    (fun k => D.map (k + K0) p) p
    (Eventually.of_forall fun k => by
      rw [neg_neg]
      exact ((hK0 (k + K0) (Nat.le_add_left _ _)).2.2.1).symm)
    (fun k => (hK0 (k + K0) (Nat.le_add_left _ _)).1) hx' hy'
  have hd' : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      riemannianEDistOf ((Z (φ (κ (j (ns (k + K0)))))).S.base.metric
          ((Z (φ (κ (j (ns (k + K0)))))).T + τ (k + K0)))
        (D.map (k + K0) (c.toSpaceTime (q₀, ⟨p.time, interior_subset ht₀⟩)))
        (x (j (ns (k + K0)))) < ENNReal.ofReal r := by
    intro r hr
    filter_upwards [hd r hr] with k hk
    rw [← hpc, riemannianEDistOf_comm, ← sub_neg_eq_add]
    exact hk
  have hcap := limitRowSpacetimeMapsSliceCaptureVarying.{u} (E := E) Y Z φ R C N (-a - 1) hI
    hIn hcompat _ D c q₀ (p.time : ℝ) ht₀ hP (fun k => k + K0) hσ₀ (fun k => τ (k + K0))
    (hτt.comp (tendsto_add_atTop_nat K0)) (fun k => x (j (ns (k + K0)))) hd' V hV
  -- the floor `ρ'` at the row points, against the failing floors `1 / (m + 1)`
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hρ'
  obtain ⟨k, hk, hkm⟩ := (hcap.and (eventually_ge_atTop m)).exists
  obtain ⟨q', hq'V, hτk, hxe⟩ := hk
  have hxe' : x (j (ns (k + K0))) =
      D.map (k + K0) (c.toSpaceTime (q', ⟨τ (k + K0), hτk⟩)) := hxe
  obtain ⟨-, hQk, hτs, hτε'⟩ := hK0 (k + K0) (Nat.le_add_left _ _)
  have hfl := (hQk _ (hVQ q' hq'V (τ (k + K0)) hτk hτε')).1
  have hfl' : ENNReal.ofReal ρ' ≤ curvatureRadius (Z (φ (κ (j (ns (k + K0)))))).S
      (x (j (ns (k + K0)))) ((Z (φ (κ (j (ns (k + K0)))))).T + s (j (ns (k + K0)))) := by
    rw [hxe', ← hτs, ← sub_neg_eq_add]
    exact hfl
  have hle : 1 / ((ns (k + K0) : ℝ) + 1) ≤ ρ' := by
    have h1 : (m : ℝ) ≤ ns (k + K0) := by
      exact_mod_cast hkm.trans ((Nat.le_add_right k K0).trans (hns.id_le _))
    have h2 : 1 / ((ns (k + K0) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  exact (hjP (ns (k + K0))).2 ((ENNReal.ofReal_le_ofReal hle).trans hfl')

end RicciFlow.Bamler.Structure
