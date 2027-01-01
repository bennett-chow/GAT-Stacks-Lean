/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusBackwardChartProof
import RicciFlow.Bamler.Spacetime.FlowBoxBasic
import RicciFlow.Bamler.Structure.Lem1516gRowGeometryProof

/-! # Theorem 15.69, child (r1c) of (r1): the curvature bound in every backward chart (J659)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 15.16 (`Lem_tdrrm` (a), (g),
TeX l.4741–4760; proof of (g) l.4830–4844 via Bamler II Theorem 9.24).

`Thm1569SlabChartCurvatureBoundStatement'` (`Thm1569SlabRadiusBackwardChartProof.lean`) is
proved here (`thm1569SlabChartCurvatureBound'`), by the glue
`thm1569SlabChartCurvatureBound'_of_children` over one step, also proved:

* (r1c-i) `Thm1569SlabRadiusFiniteRmBoundStatement'` (`thm1569SlabRadiusFiniteRmBound'`): at a
  regular `x` with `𝔱(x) < 0` and a radius `0 < r < r̃(x)`, `|Rm| ≤ r⁻²` on `P°(x; r, -r², T)`
  in `ℛ` for some `T > 0` (the curvature clause of Bamler II Theorem 9.24, which
  `Thm1560SlabRadiusFiniteUnscathedStatement` drops). It runs `thm924` on a far window with the
  row hypotheses at `C = r⁻²` (`lem1516gRowGeometryRm'`, from the proved `lem1516gRowGeometry`
  and `NashSupportRow'.rowWindowGeometry_of_eq`) and transfers the bound to `ℛ`.

The glue, with `Λ = (3r/4)⁻²` (independent of `z` and of the chart): for a chart `c` through
`z = c(p, 𝔱(z))` as in (r1c), `c` restricted to its open times is an atlas chart of `ℛ`
(`regularPartSpacetime_atlas`); for `q ∈ B_{g_{𝔱(z)}}(p, r/2)` the slice distance
`d_{𝔱(z)}(z, c(q, 𝔱(z)))` is at most the chart distance `< r/2 < 3r/4` (`sliceEDist_le`);
`c(q, 𝔱(z))` survives along its chart line to `c(q, s)` (`survivesTo_chart_of_mem_times`), and
`s ∈ (𝔱(z) - r²/2, 𝔱(z)] ⊆ (𝔱(z) - (3r/4)², 𝔱(z) + T)`. So `c(q, s) ∈ P°(z; 3r/4, -(3r/4)², T)`,
and the all-atlas bound of (r1c-i) at `3r/4 < r ≤ r̃(z)` reads `|Rm_{g_s}|(q) ≤ (3r/4)⁻²` in `c`.

No forward survival clause of `Lem_tdrrm` (g), `T*`, `Thm1560SlabRadiusUnscathedStatement`,
`Thm1569Statement`, `Thm1569TensorStatement`, box 2.18 hypothesis, `NashTransferCore`,
`NashRowStarCover`, `NashRowOriginalRadius*` or `hessTensorAt` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

variable (E) in
/-- **Child (r1c-i): the curvature bound of Theorem 9.24 at a finite radius below `r̃(x)`**
(Bamler III, proof of `Lem_tdrrm` (g), l.4830–4844, citing Bamler II Theorem 9.24,
`Thm_conv_parab_nbhd`), read in the regular part `ℛ` of `R.flow`. At a regular `x` with
`𝔱(x) < 0` and a radius `0 < r < r̃(x)` there is `T > 0` with `|Rm| ≤ r⁻²` on
`P°(x; r, -r², T)`, in every chart of the atlas of `ℛ`. The setting is that of
`Thm1560SlabRadiusFiniteUnscathedStatement`.

*Why true.* Exactly the proof of `thm1560SlabRadiusFiniteUnscathed_of_rowGeometry`
(`Thm1560SharpThm924Proof.lean`), keeping the curvature clause: on the window
`(𝔱(x) - r² - 1, 0)` of a far tail of `φ ∘ ψ`, a window family converging to `x` has slab radii
`→ r̃(x) > r`; the row-side hypotheses of Theorem 9.24 hold with `C = r⁻²` (the proof of
`lem1516gRowGeometry` supplies exactly `(r ^ 2)⁻¹`: `r_Rm(x_k) > r` bounds `|Rm|` by `r⁻²` on
`B(x_k, r) × [𝔱(x_k) - r², 𝔱(x_k) + r²]`), so the proved `thm924` gives
`RmBoundedOn (P°(x; r, -r², T*)) (r ^ 2)⁻¹` on the window limit at any height `Tp ≤ r²`
below `-𝔱(x)`, with `T* ∈ (0, Tp]`; the window contains the times `(𝔱(x) - r², 𝔱(x) + T*)`,
so the bound passes to `ℛ` by the proved `rmBoundedOn_restrictRegularPart_iff`
(`RegularParabolicTimeRestriction.lean`) and the window image of the open neighbourhood.
Proved below (`thm1569SlabRadiusFiniteRmBound'`). -/
def Thm1569SlabRadiusFiniteRmBoundStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ x : R.flow.regularPart, (thm1560Spacetime R.flow hI hIn hcompat).time x < 0 →
        ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Rad x.val →
        ∃ T : ℝ, 0 < T ∧
          (thm1560Spacetime R.flow hI hIn hcompat).RmBoundedOn
            ((thm1560Spacetime R.flow hI hIn hcompat).openParabolicNbhd x r (r ^ 2) T)
            (r ^ 2)⁻¹

/-! ## Glue -/

/-- **(r1c) over (r1c-i)**: `Λ = (3r/4)⁻²`. See the module docstring. -/
theorem thm1569SlabChartCurvatureBound'_of_children {n Δ : ℕ}
    (hA : Thm1569SlabRadiusFiniteRmBoundStatement'.{u} E) :
    Thm1569SlabChartCurvatureBoundStatement'.{u} E n Δ := by
  intro _ _ _ _ Y Z hlim φ R C hZ _ hI hIn hcompat ψ Rad hRad r hr
  refine ⟨((3 * r / 4) ^ 2)⁻¹, fun z hz hz0 hzr c p _ hint hp _ s hs q hq => ?_⟩
  set S := thm1560Spacetime R.flow hI hIn hcompat with hS_def
  set t : ℝ := (z.time : ℝ) with ht_def
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set x : R.flow.regularPart := ⟨z, hz⟩ with hx_def
  have hr' : 0 < 3 * r / 4 := by positivity
  have hr'L : ENNReal.ofReal (3 * r / 4) < Rad x.val :=
    ((ENNReal.ofReal_lt_ofReal_iff hr).2 (by linarith)).trans_le hzr
  obtain ⟨T, hT0, hRm⟩ := hA Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad x hz0 (3 * r / 4)
    hr' hr'L
  -- the chart, restricted to its open times, is an atlas chart of `ℛ`
  set c' := c.toRegularPartChart with hc'_def
  have hφ : c' ∈ S.atlas := ⟨c, rfl⟩
  have hopen : ∀ u ∈ Ioc (t - r ^ 2 / 2) t, u ∈ c'.times := fun u hu =>
    ⟨interior_subset (hint hu),
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hint hu))⟩
  have htc : t ∈ c'.times := hopen t ⟨by linarith, le_rfl⟩
  have hsc : s ∈ c'.times := hopen s hs
  have hpx : c' (p, ⟨t, htc⟩) = x := Subtype.ext (hp htc.1)
  have hxt : S.time x = t := rfl
  have hyt : S.time (c' (q, ⟨t, htc⟩)) = t := S.time_chart_apply _ _
  have hzt : S.time (c' (q, ⟨s, hsc⟩)) = s := S.time_chart_apply _ _
  refine hRm c' hφ (q, ⟨s, hsc⟩) ⟨?_, ?_⟩
  · rw [S.mem_parabolicNbhd]
    refine ⟨c' (q, ⟨t, htc⟩), ⟨hyt.trans hxt.symm, ?_⟩, s,
      ⟨by rw [hxt]; nlinarith [hs.1], by rw [hxt]; linarith [hs.2]⟩,
      RicciFlowSpacetime.survivesTo_chart_of_mem_times hφ q htc hsc⟩
    calc S.sliceEDist (S.time x) x (c' (q, ⟨t, htc⟩))
        = S.sliceEDist t (c' (p, ⟨t, htc⟩)) (c' (q, ⟨t, htc⟩)) := by rw [hpx, hxt]
      _ ≤ riemannianEDistOf (c'.metric t) p q := S.sliceEDist_le hφ p q ⟨t, htc⟩ rfl
      _ < ENNReal.ofReal (r / 2) := hq
      _ ≤ ENNReal.ofReal (3 * r / 4) := ENNReal.ofReal_le_ofReal (by linarith)
  · rw [mem_ofPred_eq, hzt, hxt]
    exact ⟨by nlinarith [hs.1], by linarith [hs.2]⟩

/-! ## Toward (r1c-i): the row-side hypotheses with the constant `r⁻²` (proved) -/

section RowRm

open Bamler.MetricFlow.SmoothConvergence

variable [NeZero (Module.finrank ℝ E)]

variable (E) in
/-- **The row-side hypotheses of Theorem 9.24 with `C = r⁻²`** (Bamler III, proof of
`Lem_tdrrm` (g), l.4830–4844): `Lem1516gRowGeometryStatement` with the curvature constant
stated, `|Rm| ≤ r⁻²` on the row neighbourhoods `P°(x_k; r, -r², T⁺)`. -/
def Lem1516gRowGeometryRmStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ X : ∀ o, (P o).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
      ∀ r Tp : ℝ, 0 < r → 0 < Tp → Tp ≤ r ^ 2 →
      (∃ s ∈ I none, ((X none).time : ℝ) + Tp < s) →
      (∀ᶠ k in atTop, ENNReal.ofReal r < (ρ k).radius (X (some k))) →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∃ h : X (some k) ∈ (P (some k)).flow.regularPart,
        (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
          ).IsOpenUnscathed ⟨X (some k), h⟩ r (r ^ 2) Tp ∧
        (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
          ).RmBoundedOn ((regularSpacetime hS.ordConnected_times hIn
            hS.regularPartsCompatible' (some k)).openParabolicNbhd ⟨X (some k), h⟩ r (r ^ 2)
              Tp) (r ^ 2)⁻¹ ∧
        ENNReal.ofReal c ≤ regularBallVolume hS.ordConnected_times hIn
          hS.regularPartsCompatible' (some k) (X (some k)) r

/-- **`Lem1516gRowGeometryRmStatement'` proved**: the unscathedness and volume clauses from the
proved `lem1516gRowGeometry`, the curvature clause with `C = r⁻²` from the row chart on the
open window `times ∩ (-∞, s)` (`NashSupportRow'.rowWindowGeometry_of_eq`), as in the proof of
`lem1516gRowGeometry`. -/
theorem lem1516gRowGeometryRm' : Lem1516gRowGeometryRmStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X hXc r Tp hr hTp hTpr hs hrad
  obtain ⟨_, c, hc, hP⟩ := lem1516gRowGeometry P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X hXc r Tp hr hTp
    hTpr hs hrad
  obtain ⟨s, hsI, hslt⟩ := hs
  have htI : ((X none).time : ℝ) ∈ I none := (P none).subset (X none).time.2
  obtain ⟨s₁, hs₁, hs₁t⟩ := hS.leftOpen none _ htI
  have hIcc : Icc s₁ s ⊆ I none := (hS.ordConnected none).out hs₁ hsI
  have hrows : ∀ᶠ k in atTop, Icc s₁ s ⊆ I (some k) :=
    (hS.converges s₁ s hIcc).2.1.mono fun _ hk => hk.1
  set t : ℝ := ((X none).time : ℝ) with ht
  have htime : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 t) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hXc).1
  refine ⟨c, hc, ?_⟩
  filter_upwards [hP, hrad, hrows,
    htime.eventually (eventually_lt_nhds (by linarith : t < s - Tp))]
    with k hPk hk hkI hk₃
  obtain ⟨h, hU, -, hvol⟩ := hPk
  have hkT : Icc s₁ s ⊆ (P (some k)).times := hkI.trans (hS.fullyDefined (some k))
  have hsT : s ∈ (P (some k)).times := hkT ⟨by linarith, le_rfl⟩
  have hTI : (P (some k)).times = I (some k) :=
    subset_antisymm (P (some k)).subset (hS.fullyDefined (some k))
  have hlo : ∀ x ∈ (P (some k)).times, ∃ y ∈ (P (some k)).times, y < x := by
    intro x hx
    rw [hTI] at hx ⊢
    exact hS.leftOpen (some k) x hx
  have hstop : s ≤ (ρ k).top :=
    (ρ k).isGreatest.2 ((ρ k).ambient_subset ((P (some k)).subset hsT))
  obtain ⟨_, -, hRm⟩ := (ρ k).rowWindowGeometry_of_eq (ρ k).realize.1
    (hS.ordConnected_times (some k)) (hIn (some k)) (hS.regularPartsCompatible' (some k))
    (X (some k)) ((ρ k).point (X (some k))) ((ρ k).realize.2 (X (some k)))
    (J' := (P (some k)).times ∩ Iio s)
    (isOpen_inter_Iio_of_leftOpen (hS.ordConnected_times (some k)) hlo hsT)
    ((hS.ordConnected_times (some k)).inter ordConnected_Iio)
    (fun x hx => by
      obtain ⟨y, hy, hyx⟩ := hlo x hx.1
      exact ⟨y, ⟨hy, hyx.trans hx.2⟩, hyx⟩)
    inter_subset_left (fun x hx => lt_of_lt_of_le hx.2 hstop)
    ⟨(X (some k)).time.2, mem_Iio.2 (by linarith)⟩ hr le_rfl hTpr
    (fun x hx => ⟨hx.2, mem_Iio.2 (by linarith [hx.1.2])⟩) hk
  exact ⟨h, hU, hRm, hvol⟩

end RowRm

/-! ## (r1c-i) proved over the row lemma -/

open Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry.RicciFlowSpacetime in
/-- **(r1c-i) proved**: the proof of `thm1560SlabRadiusFiniteUnscathed_of_rowGeometry`, keeping
the curvature clause of `thm924`. On the window `(𝔱(x) - r² - 1, 0)` of a far tail of `φ ∘ ψ`,
`lem1516gRowGeometryRm'` gives the row hypotheses with `C = r⁻²` at the height
`min(r², -𝔱(x))/2`; `thm924` gives `|Rm| ≤ r⁻²` on the window `P°(x; r, -r², T')`, which is
the image of `ℛ`'s (`extendedOpenParabolicNbhd_restrictRegularPart_image_of_window`), and the
bound transfers (`rmBoundedOn_restrictRegularPart_iff`). -/
theorem thm1569SlabRadiusFiniteRmBound' : Thm1569SlabRadiusFiniteRmBoundStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad x hx r hr hrL
  set S := thm1560Spacetime R.flow hI hIn hcompat with hS_def
  set t : ℝ := S.time x with ht_def
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set a : ℝ := t - r ^ 2 - 1 with ha_def
  have ha0 : a < 0 := by linarith
  have hZ' := isLimitRowSlabLimit_subseq hZ hRad.1
  obtain ⟨N, hNs⟩ := hZ'.exists_setting_restrict hlim a
  obtain ⟨hlt, hSw⟩ := hNs N le_rfl
  have hInw := limitRowWindow_nontrivial ha0 hlt hSw
  have hsw : t ∈ Ioo a 0 := ⟨by linarith, hx⟩
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hZ.2.1]; exact h
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter hI
  have hJmem : ∀ s : ℝ, a < s → s < 0 → s ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
    fun s h1 h2 => ⟨⟨h2.le, h1, h2⟩, hmem s h2.le⟩
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    exact isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(a + t) / 2, hJmem _ (by linarith) (by linarith)⟩,
        show (a + t) / 2 < (t : ℝ) by linarith⟩
  have hcJ := hSw.regularPartsCompatible' none
  let xw := limitRowWindowPoint Z (φ ∘ ψ) R N a (x : R.flow.SpaceTime).time.2 hsw
    (x : R.flow.SpaceTime).point
  have hxw : xw ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).flow.regularPart :=
    limitRowWindowPoint_mem_regularPart Z (φ ∘ ψ) R hZ'.2.1 N a _ hsw _ x.2
  obtain ⟨X, hX0, hXc, -⟩ := hSw.converges.exists_pointConvergesWithin_of_full_times
    (hSw.ordConnected none) (fun n => hSw.fullyDefined (some n))
    (fun n => (hInw (some n)).nonempty) hSw.hConcentrated xw
  have hxX : X none ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).flow.regularPart := hX0 ▸ hxw
  have hXt : ((X none).time : ℝ) = t := by rw [hX0]; rfl
  have hT := hRad.2 x.val a N hlt hSw X (by rw [hX0]; rfl) hXc
  have hev : ∀ᶠ k in atTop, ENNReal.ofReal r <
      (limitRowWindowNashSupportRow' Z (φ ∘ ψ) R N a k).radius (X (some k)) :=
    hT.eventually (eventually_gt_nhds hrL)
  let xr : (R.flow.restrict (inter_subset_right :
    (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times ⊆ R.times)).regularPart := ⟨X none, hxX⟩
  let e := restrictRegularPartHomeomorph (F := R.flow) inter_subset_right hJ hopen hleft
  have hex : (e xr).val = x := by
    apply Subtype.ext
    rw [restrictRegularPartHomeomorph_apply]
    change (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = x.val
    rw [hX0]
    rfl
  have hxrt : ((xr.1.time : ℝ)) = t := hXt
  -- the row hypotheses with `C = r⁻²` and Theorem 9.24 on the window
  set m : ℝ := min (r ^ 2) (-t) with hm_def
  have hm : 0 < m := lt_min hr2 (by linarith)
  have hmr : m ≤ r ^ 2 := min_le_left _ _
  have hmt : m ≤ -t := min_le_right _ _
  obtain ⟨c, hc, hP⟩ := lem1516gRowGeometryRm' _ _ _ hSw hInw _ _ one_pos
    (limitRowWindowNashSupportRow' Z (φ ∘ ψ) R N a) ⟨0, fun _ => le_rfl⟩ X hXc r (m / 2) hr
    (by linarith) (by linarith)
    ⟨t + 3 * m / 4, (hJmem _ (by linarith) (by linarith)).1, by rw [hXt]; linarith⟩ hev
  have hext : extend (P := limitRowWindow Z (φ ∘ ψ) R N a) (X none) (fun n => X (some n)) = X := by
    funext o
    cases o <;> rfl
  have hconv := hXc
  rw [← hext] at hconv
  obtain ⟨-, h', T', hT', -, -, hRmw, -⟩ := thm924 hSw hSw.ordConnected_times hInw
    hSw.regularPartsCompatible' (X none) (fun n => X (some n)) hconv
    ⟨t + 3 * m / 4, (hJmem _ (by linarith) (by linarith)).1, by rw [hXt]; linarith⟩
    r (r ^ 2) (m / 2) (r ^ 2)⁻¹ c hr hr2 (by linarith) hc hP
  -- the transfer to `ℛ`
  have hwin : ∀ s ∈ R.times, (xr.1.time : ℝ) - r ^ 2 < s →
      s < (xr.1.time : ℝ) + T' → s ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times := by
    intro s _ h1 h2
    rw [hxrt] at h1 h2
    exact hJmem s (by linarith) (by linarith [hT'.2])
  have hR := (rmBoundedOn_restrictRegularPart_iff inter_subset_right hJ hopen hleft hI hIn
    (hInw none) hcompat hcJ _ _).mp hRmw
  have himg := extendedOpenParabolicNbhd_restrictRegularPart_image_of_window inter_subset_right
    hJ hopen hleft hI hIn (hInw none) hcompat hcJ xr (ENNReal.ofReal r) T'
    (sharp924_window_ofReal inter_subset_right xr hr hwin)
  refine ⟨T', hT'.1, ?_⟩
  rw [← hex, ← S.extendedOpenParabolicNbhd_ofReal _ hr T', ← himg,
    extendedOpenParabolicNbhd_ofReal _ _ hr T']
  exact hR

/-- **(r1c) proved** (Bamler III, `Lem_tdrrm` (a), (g)): the chart curvature bound, from the
glue over the proved (r1c-i). -/
theorem thm1569SlabChartCurvatureBound' {n Δ : ℕ} :
    Thm1569SlabChartCurvatureBoundStatement'.{u} E n Δ :=
  thm1569SlabChartCurvatureBound'_of_children thm1569SlabRadiusFiniteRmBound'

end RicciFlow.Bamler.Structure
