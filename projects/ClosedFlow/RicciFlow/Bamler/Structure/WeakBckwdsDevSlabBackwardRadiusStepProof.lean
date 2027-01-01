/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabWorldlineBackwardProof
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusDeathProof

/-! # (B-1) the backward radius step, and the window `Setting` of a selected radius (J625)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_tdrrm` (a), (g), l.4741–4760, proof of
(g) l.4830–4844 via Bamler II Theorem 9.24.

## The prerequisite: the window `Setting`

`SelbrWindowConv` (the clause defining `r̃`) quantifies over windows `(a, 0)` and tails `M`
*with* their `Setting`. That `Setting` is derived from `IsLimitRowSlabLimit` by the proved
`IsLimitRowSlabLimit.exists_setting_restrict` (`RegularPartSliceEngineSetting.lean`) applied to
the subsequence limit `isLimitRowSlabLimit_subseq`; `selbrWindowSetting_of_isLimitRowSlabLimit`
records it in the exact form of the clause, and `weakBckwdsDevSlabRows_selbrWindowSetting` for
the slab rows of `WeakBckwdsDevSlabWorldlineBackwardStatement`. (The read-off of `r̃` along an
arbitrary converging family, without any window, is the proved
`thm1560SlabRadiusAlongSelection`.)

## (B-1), proved

* `thm1560SlabRadiusBackwardSurvival_of_lt` — **the backward half of `Lem_tdrrm` (g)**: for a
  selected radius `r̃`, `x ∈ ℛ` with `𝔱(x) < 0` and `0 < r` with `r < r̃(x)`, `x` survives until
  every time of `(𝔱(x) - r², 𝔱(x)]`. On the window `(𝔱(x) - r² - 1, 0)` of a far tail with its
  `Setting`, the proved `lem1516g_finite` (Bamler II Theorem 9.24 over the proved
  `lem1516gRowGeometry`) at radius `r` and a small height gives the unscathed neighbourhood
  `P°(x; r, -r², T')`, `T' > 0`; only its backward part is read, and it is transported to `ℛ` of
  the limit by `survivalTimes_restrictRegularPart` (the argument of `thm1560SlabRadiusDeath`).
  No `T*`, no forward survival.
* `weakBckwdsDevSlabBackwardRadiusStep` — **(B-1)**: at `x(σ)`, every radius `r < ρ ≤ r̃(x(σ))`
  gives `(σ - r², σ]`; their union is `(σ - ρ², σ]`, and survival times of `x(σ)` are survival
  times of `x` (`thm1560_survivalTimes_subset`).

No `Thm1560SlabRadiusUnscathedStatement` (the full (g) with `T*`), `hstar`,
`NashRowOriginalRadius*`, `hessTensorAt`, `SC`, `SC-a`, `FX`, `WC1`, `WC2`, `PW-*`, `K′`, `D`,
`D-K`, `K1`, `K1-a`, `LemWeakBckwdsPseudo` or `CurvBall` lemma, `Box216BridgeTransport`,
`hDevWA`, spine box or structure at `Δ ≥ 3` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The prerequisite: the window `Setting` of the clause `SelbrWindowConv` -/

/-- **The window `Setting` of `SelbrWindowConv` from `IsLimitRowSlabLimit`** (Bamler II,
Section 9.4, standing assumptions; Bamler III, `subsec_setup_limit`). For an `𝔽`-limit of limit
rows with tolerances tending to `0`, a strictly increasing `κ` and a window `(a, 0)`, every far
tail `M` of `φ ∘ κ` (with `C` reindexed along `κ`) starts below `a` and satisfies the window
`Setting` in exactly the form quantified in `SelbrWindowConv Z φ R C ρr κ`. -/
theorem selbrWindowSetting_of_isLimitRowSlabLimit [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    (a : ℝ) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      (∀ j, (Z (φ (κ (j + M)))).shiftStart < a) ∧
      Setting (limitRowWindow Z (φ ∘ κ) R M a)
        (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) :=
  (isLimitRowSlabLimit_subseq hZ hκ).exists_setting_restrict hlim a

/-- **The window `Setting` for the slab rows** of `WeakBckwdsDevSlabWorldlineBackwardStatement`:
`selbrWindowSetting_of_isLimitRowSlabLimit` with the tolerances of the slab rows tending to `0`
(`WeakBckwdsRowHyps.limitRow_tolerance_tendsto`). -/
theorem weakBckwdsDevSlabRows_selbrWindowSetting [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M} (h : WeakBckwdsRowHyps n Y X D ε y U ψ)
    {t : ℕ → ℝ} (L : SplitConeLimitGen n (n - 2) 1 X y t) {ξ : ℕ → ℕ} (hξ : StrictMono ξ)
    (hD : ∀ j, 1 < D (L.subsequence (ξ j))) {κ₀ : ℕ → ℕ}
    {Rl : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) (a : ℝ) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      (∀ j, (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ (j + M)))).shiftStart < a) ∧
      Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) (κ₀ ∘ κ) Rl M a)
        (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) (κ₀ ∘ κ) Rl
          (thm1528SubseqCorrespondence (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr κ) M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) :=
  selbrWindowSetting_of_isLimitRowSlabLimit
    ((h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD) hlim hκ a

/-! ## The backward half of `Lem_tdrrm` (g) at a strict radius -/

/-- **The backward half of `Lem_tdrrm` (g)** (Bamler III, l.4752–4755, proof l.4830–4844): for a
selected radius `r̃` (`Thm1560IsSlabWindowRadius`), a regular `x` with `𝔱(x) < 0` and
`0 < r < r̃(x)`, `x` survives until every time of `(𝔱(x) - r², 𝔱(x)]`.

On the window `(𝔱(x) - r² - 1, 0)` of a far tail with its `Setting`, the proved
`lem1516g_finite` (Bamler II Theorem 9.24) at radius `r` and height
`T⁺ = min (r², -𝔱(x)/2)` gives the unscathed `P°(x; r, -r², T')`, `0 < T' ≤ T⁺`; its backward
part is transported to `ℛ` of the limit (`survivalTimes_restrictRegularPart`). -/
theorem thm1560SlabRadiusBackwardSurvival_of_lt [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C)
    (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    {ψ : ℕ → ℕ} {Rad : R.flow.SpaceTime → ℝ≥0∞} (hRad : Thm1560IsSlabWindowRadius Z φ R C ψ Rad)
    (x : R.flow.regularPart) (hx0 : ((x : R.flow.SpaceTime).time : ℝ) < 0)
    {r : ℝ} (hr : 0 < r) (hrL : ENNReal.ofReal r < Rad x.val) :
    Ioc (((x : R.flow.SpaceTime).time : ℝ) - r ^ 2) ((x : R.flow.SpaceTime).time : ℝ) ⊆
      (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x := by
  intro τ hτ
  set S := thm1560Spacetime R.flow hI hIn hcompat with hS_def
  set t : ℝ := ((x : R.flow.SpaceTime).time : ℝ) with ht_def
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set a : ℝ := t - r ^ 2 - 1 with ha_def
  have ha0 : a < 0 := by linarith
  have hZ' := isLimitRowSlabLimit_subseq hZ hRad.1
  obtain ⟨N, hNs⟩ := hZ'.exists_setting_restrict hlim a
  obtain ⟨hlt, hSw⟩ := hNs N le_rfl
  have hInw := limitRowWindow_nontrivial ha0 hlt hSw
  have hsw : t ∈ Ioo a 0 := ⟨by linarith, hx0⟩
  -- the window as an open time restriction of `R.flow`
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
  -- the point `x` in the window, and a window family converging to it
  let xw := limitRowWindowPoint Z (φ ∘ ψ) R N a (x : R.flow.SpaceTime).time.2 hsw
    (x : R.flow.SpaceTime).point
  have hxw : xw ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).flow.regularPart :=
    limitRowWindowPoint_mem_regularPart Z (φ ∘ ψ) R hZ'.2.1 N a _ hsw _ x.2
  obtain ⟨X, hX0, hXc, -⟩ := hSw.converges.exists_pointConvergesWithin_of_full_times
    (hSw.ordConnected none) (fun n => hSw.fullyDefined (some n))
    (fun n => (hInw (some n)).nonempty) hSw.hConcentrated xw
  have hxX : X none ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).flow.regularPart := hX0 ▸ hxw
  have hXt : ((X none).time : ℝ) = t := by rw [hX0]; rfl
  -- `Lem_tdrrm` (a): the row radii along the family tend to `r̃(x) > r`
  have hTconv := hRad.2 x.val a N hlt hSw X (by rw [hX0]; rfl) hXc
  have hev : ∀ᶠ k in atTop, ENNReal.ofReal r <
      (limitRowWindowNashSupportRow' Z (φ ∘ ψ) R N a k).radius (X (some k)) :=
    hTconv.eventually (eventually_gt_nhds hrL)
  let SJ := (R.flow.restrict (inter_subset_right :
    (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times ⊆ R.times)).regularPartSpacetime hJ (hInw none) hcJ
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
  have hsurvJ :
      SJ.survivalTimes xr = S.survivalTimes x ∩ ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) := by
    have h : SJ.survivalTimes xr =
        S.survivalTimes (e xr).val ∩ ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :=
      survivalTimes_restrictRegularPart (F := R.flow) inter_subset_right hJ hopen hleft
        hI hIn (hInw none) hcompat hcJ xr
    rw [hex] at h
    exact h
  -- Theorem 9.24 at radius `r` and a small height; only the backward part is read
  set Tp : ℝ := min (r ^ 2) (-t / 2) with hTp_def
  have hTpt : Tp ≤ -t / 2 := min_le_right _ _
  have hTp : 0 < Tp := lt_min hr2 (by linarith)
  obtain ⟨T', hT', -, hU, -⟩ := lem1516g_finite lem1516gRowGeometry hSw hInw one_pos
    (limitRowWindowNashSupportRow' Z (φ ∘ ψ) R N a) ⟨0, fun _ => le_rfl⟩ X hXc hxX hr hTp
    (min_le_left _ _)
    ⟨t / 4, (hJmem _ (by linarith) (by linarith)).1, by rw [hXt]; linarith⟩ hev
  have hτJ : τ ∈ SJ.survivalTimes xr := hU.2 xr (SJ.mem_sliceBall_self hr)
    ⟨⟨by change (xr.1.time : ℝ) - r ^ 2 < τ; rw [hxrt]; exact hτ.1,
      by change τ < (xr.1.time : ℝ) + T'; rw [hxrt]; linarith [hτ.2, hT'.1]⟩,
      hJmem _ (by linarith [hτ.1]) (by linarith [hτ.2])⟩
  rw [hsurvJ] at hτJ
  exact hτJ.1

/-! ## (B-1) -/

/-- **(B-1) proved** (Bamler III, `Lem_tdrrm` (g), backward half, l.4752–4757): a radius floor
`ρ ≤ r̃(x(σ))` lets `x` survive on `(σ - ρ², σ]`. For `τ ∈ (σ - ρ², σ]` take
`r = (√(σ - τ) + ρ)/2 ∈ (√(σ - τ), ρ)`; `thm1560SlabRadiusBackwardSurvival_of_lt` at `x(σ)`
gives `τ` as a survival time of `x(σ)`, hence of `x`. -/
theorem weakBckwdsDevSlabBackwardRadiusStep :
    WeakBckwdsDevSlabBackwardRadiusStepStatement.{u} E := by
  intro _ n _ _ Y X D ε y U ψ h t _ L _ ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat κ Rad hRad x hx σ
    hσS hσ ρ hρ _ hρL τ hτ
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  set 𝓢 := Rl.flow.regularPartSpacetime hI hIn hcompat
  have htime : (((𝓢.survivalPoint x σ).val.time : ℝ)) = σ := by
    have h1 := 𝓢.time_survivalPoint hσS
    rwa [regularPartSpacetime_time] at h1
  refine thm1560_survivalTimes_subset hσS ?_
  set q : ℝ := Real.sqrt (σ - τ) with hq_def
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqρ : q < ρ := (Real.sqrt_lt' hρ).2 (by linarith [hτ.1])
  have hq2 : q ^ 2 = σ - τ := Real.sq_sqrt (by linarith [hτ.2])
  set r : ℝ := (q + ρ) / 2 with hr_def
  have hr : 0 < r := by positivity
  have hrρ : r < ρ := by linarith
  have hqr : q < r := by linarith
  have hrL : ENNReal.ofReal r < Rad (𝓢.survivalPoint x σ).val :=
    ((ENNReal.ofReal_lt_ofReal_iff hρ).2 hrρ).trans_le hρL
  refine thm1560SlabRadiusBackwardSurvival_of_lt htol hlim hI hIn hcompat hRad
    (𝓢.survivalPoint x σ) (by rw [htime]; linarith [hσ.2, hx.2]) hr hrL ?_
  rw [htime]
  refine ⟨?_, hτ.2⟩
  nlinarith

end RicciFlow.Bamler.Structure
