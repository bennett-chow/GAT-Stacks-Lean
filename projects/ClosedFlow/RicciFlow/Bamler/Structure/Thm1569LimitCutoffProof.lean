/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569PrimeNoAntecedents
import RicciFlow.Bamler.Structure.Thm1560LimitCutoffNoLem1527
import RicciFlow.Bamler.Structure.Thm1560RowBallChartTransferProof
import RicciFlow.Bamler.Structure.Thm1560RegularStarDischarged
import RicciFlow.Bamler.Structure.Thm1560RowGeometryClosed
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusClauses
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusContinuityClosed
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusFloorProof

/-! # Theorem 15.69, leaf `hcut`: Lemma 15.27 on the limit with clause (b6) for `∂_𝔱 - ∇f`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 15.16 (`Lem_tdrrm`, TeX l.4741),
Lemma 15.27 (`Lem_eta_r_on_RR`, TeX l.4952), used for Theorem 15.69 at TeX l.5722–5726.

`Thm1569LimitCutoffStatement'` (`Thm1569PrimeNoAntecedents.lean`) asks, in the setting of
Theorem 15.69, for the cutoff data of Lemma 15.27 on the limit (`Thm1560IsLimitCutoff` at `Δ`)
together with clause (b6) for maximal flow lines of `∂_𝔱 - ∇f` (`Thm1569FlowLineCutoff`).

* The cutoff data are built from the slab radius `r̃` of Lemma 15.16 exactly as in
  `thm1560LimitRadius'_of_children` / `thm1560LimitCutoff'_of_children`
  (`Thm1560LimitCutoffNoLem1527.lean`). Every child of those two assemblies is proved for all
  `n, Δ` (`thm1560SlabRadiusPos`, `…Continuous`, `…SliceLipschitz_of_continuous`,
  `…Time_of_continuous`, `…Unscathed`, `…Superlevel_of_volume` over the proved
  `thm1560RowBallChartTransfer`, `thm1560SlabRadiusSublevelCover`, the `P*` cell volume, the
  smoothing `thm1560CutoffSmoothing`, `thm1560RegularBeforePole_of_lowerBound`) except the
  large-`Δ` child `Thm1560SlabRadiusLargeDeltaStatement E n Δ`, which is proved here at `Δ = 4`
  for every `E` (`thm1569SlabRadiusLargeDelta_four`).
* Clause (b6) for `∂_𝔱 - ∇f` follows from (b1) (`η_r > 0 ⇒ Rad ≥ r`) and the entry property of
  the slab radius along maximal flow lines (`Thm1569FlowLineRadiusEntry`), the one open child
  `Thm1569SlabRadiusFlowLineEntryStatement'`.

Neither the unprimed Lemma 15.27, `NashTransferCore`, Theorem 15.69, nor any box 2.18 hypothesis
is used; (15.70) enters only through the hypotheses of the frozen statement, which the child
receives verbatim (no tensor statement is needed: the child uses the trace of (15.70) and the
second line of (15.70), both binders).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

section Entry

variable {I : Set ℝ}

/-- **Entry of a radius along maximal flow lines of `∂_𝔱 - ∇f`**: for every `r > 0`, along every
flow line `γ` of `∂_𝔱 - ∇f` on a nonempty open interval `J ⊆ (-∞, 0)` that is bounded below and
cannot be continued past its initial time `sInf J`, `Rad < r` at all times of `J` close to
`sInf J`. (Same hypotheses on `γ, J` as `Thm1569FlowLineCutoff`.) -/
def Thm1569FlowLineRadiusEntry (F : MetricFlow.{u} I) (f : F.SpaceTime → ℝ)
    (Rad : F.SpaceTime → ℝ≥0∞) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ (γ : ℝ → F.SpaceTime) (J : Set ℝ), Thm1569IsFlowLine F f γ J →
    IsOpen J → J.OrdConnected → J.Nonempty → J ⊆ Iio 0 → BddBelow J →
    (¬ ∃ (J' : Set ℝ) (γ' : ℝ → F.SpaceTime), IsOpen J' ∧ J'.OrdConnected ∧ J ⊆ J' ∧
        sInf J ∈ J' ∧ J' ⊆ Iio 0 ∧ EqOn γ' γ J ∧ Thm1569IsFlowLine F f γ' J') →
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ J, t < sInf J + δ → Rad (γ t) < ENNReal.ofReal r

end Entry

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The open child -/

variable (E) in
/-- **Child (FL): the slab radius `r̃` enters along maximal flow lines of `∂_𝔱 - ∇f`**
(Bamler III, TeX l.5722–5724 with Lemma 15.16(g), `Lem_tdrrm`, TeX l.4750). In the setting of
`Thm1569LimitCutoffStatement'`, every slab radius `r̃` selected along `φ ∘ ψ`
(`Thm1560IsSlabWindowRadius`) has `Thm1569FlowLineRadiusEntry` for the potential `f` of `ν_{x₀}`.

*Why true.* Let `γ` be a flow line of `∂_𝔱 - ∇f` on `J`, not continuable past `t* = sInf J < 0`,
and suppose `r̃(γ(t_k)) ≥ r` for some `t_k ↘ t*`. (1) `f ≡ F` along `γ` (CT-F, proved:
`thm1569FlowLinePotentialConst'`). (2) Trace of (15.70) plus the second line give
`τ(R + |∇f|²) = f - W`. (3) `r̃ ≤ r_Rm` (`r̃` is the limit of the row curvature radii,
`selbrSlabRadius`), so `|Rm| ≤ r⁻²` on `P°(γ(t_k); r, -r²)`, which is unscathed in `ℛ`
(Lemma 15.16(g), `thm1560SlabRadiusUnscathed`); hence `R ≥ -C r⁻²` there, the metrics `g_s`,
`s ∈ [t_k - r², t_k]`, are uniformly equivalent on it, and along flow lines with `f ≡ F`,
`|∇f|² ≤ (F - W)/τ + C r⁻²` with `τ ≥ -t* / 2 > 0`. So the backward flow line of `∂_𝔱 - ∇f` from
`γ(t_k)` stays in `P°` for a time `δ = δ(r, F, W, t*) > 0` independent of `k` (local ODE in
regular charts). By uniqueness of flow lines (`thm1569_flowLine_eqOn`) it agrees with `γ` on
`J ∩ (t_k - δ, t_k]`, so once `t_k - t* < δ` it continues `γ` past `t*`: contradiction.
(`R ≥ 0` on the ancient limit, Lem222ScalarNonneg, may replace the `R ≥ -C r⁻²` step.)
Estimated 300–500 lines; split first (curvature bound of `r̃` on the limit; uniform backward
existence in `P°`; continuation glue). -/
def Thm1569SlabRadiusFlowLineEntryStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (_hI : R.times.OrdConnected) (_hIn : R.times.Nontrivial)
          (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
          Thm1569FlowLineRadiusEntry R.flow (thm1569Potential R.flow n x₀) Rad

/-! ## Glue -/

/-- **Clause (b6) for `∂_𝔱 - ∇f` from (b1) and the entry of `Rad`.** -/
theorem thm1569FlowLineCutoff_of_radiusEntry {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {hI : R.times.OrdConnected} {hIn : R.times.Nontrivial}
    {hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart}
    {Δ : ℕ} {C₀ : ℝ} {Rad : R.flow.SpaceTime → ℝ≥0∞} {η : ℝ → R.flow.regularPart → ℝ}
    {f : R.flow.SpaceTime → ℝ} (hcut : Thm1560IsLimitCutoff R hI hIn hcompat Δ C₀ Rad η)
    (hent : Thm1569FlowLineRadiusEntry R.flow f Rad) :
    Thm1569FlowLineCutoff R.flow f η := by
  intro r hr γ J hfl hJo hJc hJn hJs hJb hmax
  obtain ⟨δ, hδ, hR⟩ := hent r hr γ J hfl hJo hJc hJn hJs hJb hmax
  refine ⟨δ, hδ, fun t ht hlt => ?_⟩
  obtain ⟨h01, hb1, -⟩ := hcut.2.2 r hr
  by_contra hne
  have hpos : 0 < η r ⟨γ t, (hfl t ht).2.1⟩ := lt_of_le_of_ne (h01 _).1 (Ne.symm hne)
  exact absurd (hb1 _ hpos).2 (not_le.mpr (hR t ht hlt))

/-- **Lemma 15.27(b) on the limit from a radius with `Thm1560IsLimitRadius`**: the body of
`thm1560LimitCutoff'_of_children` for a given radius, with its proved children. -/
theorem thm1569_exists_isLimitCutoff_of_isLimitRadius [NeZero (Module.finrank ℝ E)]
    (hstar : LimitRowRegularStarStatement.{u} E) {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) {Δ : ℕ}
    {Rad : R.flow.SpaceTime → ℝ≥0∞} (hrad : Thm1560IsLimitRadius Z φ R C hI hIn hcompat Δ Rad) :
    ∃ (C₀ : ℝ) (η : ℝ → R.flow.regularPart → ℝ), 0 < C₀ ∧
      Thm1560IsLimitCutoff R hI hIn hcompat Δ C₀ Rad η := by
  obtain ⟨hpos, hcont, hlip, ⟨Cn, hwl⟩, hunsc, hcpt, hvol⟩ := hrad
  obtain ⟨C₀, hC₀, hsm'⟩ := thm1560CutoffSmoothing Cn
  have hη := hsm' R.flow hI hIn hcompat 0
    (thm1560RegularBeforePole_of_lowerBound nashSmallScaleLowerBound'_all Y Z hlim φ R C hZ)
    Rad hcont hlip hwl
  choose! η hη using hη
  refine ⟨C₀, η, hC₀, thm1560LimitRadius_pos hstar hlim hZ hpos, hvol, fun r hr => ?_⟩
  obtain ⟨h01, hb1, hb2, hb3⟩ := hη r hr
  refine ⟨h01, hb1, hb2, hb3, ?_, ?_⟩
  · intro x₀ hx₀ A m hb t ht1 ht2
    let θ : ℝ≥0 := ⟨r / 2, by positivity⟩
    have hθ : 0 < θ := by
      change (0 : ℝ) < r / 2
      positivity
    have hK := hcpt x₀ hx₀ A m θ hθ hb t ht1 ht2
    have hRc : Continuous (fun z : (thm1560Spacetime R.flow hI hIn hcompat).slice t =>
        Rad z.val.val) := by
      refine hcont.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) ?_
      intro z
      have hz : ((z.val.val.time : ℝ)) = t := z.2
      change ((z.val.val.time : ℝ)) < 0
      rw [hz]
      exact ht2
    refine ⟨closure {w : (thm1560Spacetime R.flow hI hIn hcompat).slice t | 0 < η r w.val ∧
      w.val.val ∈ R.flow.parabolicNeighborhood x₀ A m 0 hb}, ?_, ?_, subset_closure⟩
    · refine hK.of_isClosed_subset isClosed_closure (closure_mono ?_)
      intro z hz
      refine ⟨?_, hz.2⟩
      have hlt : ENNReal.ofReal (θ : ℝ) < ENNReal.ofReal r :=
        (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by change r / 2 < r; linarith)
      exact hlt.trans_le (hb1 _ hz.1).2
    · intro z hz
      exact closure_minimal (fun w hw => (hb1 _ hw.1).2)
        (isClosed_le continuous_const hRc) hz
  · intro γ W hmax hbelow
    obtain ⟨δ, hδ, hR⟩ := lem1527_worldline_entry (thm1560Spacetime R.flow hI hIn hcompat) 0
      (fun x => Rad x.val) hunsc γ W hmax hbelow r hr
    refine ⟨δ, hδ, fun t ht hlt => ?_⟩
    by_contra hne
    have hpos' : 0 < η r (γ t) := lt_of_le_of_ne (h01 _).1 (Ne.symm hne)
    obtain ⟨hT', hRr⟩ := hb1 _ hpos'
    exact absurd (hR t ht hlt hT') (not_lt.mpr hRr)

/-- **`hcut` over the large-`Δ` slab-radius child and the flow-line entry child (FL)**:
`Thm1569LimitCutoffStatement' E n Δ`. The radius is the slab radius `r̃` of Lemma 15.16 with all
clauses of `Thm1560IsLimitRadius` from proved children (as in
`thm1560LimitRadius'_of_children`); the cutoffs are those of
`thm1569_exists_isLimitCutoff_of_isLimitRadius`; clause (b6) for `∂_𝔱 - ∇f` is
`thm1569FlowLineCutoff_of_radiusEntry` over (FL). -/
theorem thm1569LimitCutoff'_of_flowLineEntry {n Δ : ℕ}
    (hbig : Thm1560SlabRadiusLargeDeltaStatement.{u} E n Δ)
    (hent : Thm1569SlabRadiusFlowLineEntryStatement'.{u} E n Δ) :
    Thm1569LimitCutoffStatement'.{u} E n Δ := by
  intro hstar _ hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc hK hI hIn hcompat
  have : NeZero n := ⟨hn ▸ NeZero.ne (Module.finrank ℝ E)⟩
  obtain ⟨ψ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius hlim hZ
  have hrad : Thm1560IsLimitRadius Z φ R C hI hIn hcompat Δ Rad :=
    ⟨thm1560SlabRadiusPos Y Z hlim φ R C hZ ψ Rad hRad,
      thm1560SlabRadiusContinuous Y Z hlim φ R C hZ ψ Rad hRad,
      thm1560SlabRadiusSliceLipschitz_of_continuous thm1560SlabRadiusContinuous Y Z hlim φ R C hZ
        ψ Rad hRad,
      thm1560SlabRadiusTime_of_continuous thm1560SlabRadiusContinuous Y Z hlim φ R C hZ hI hIn
        hcompat ψ Rad hRad,
      thm1560SlabRadiusUnscathed Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad,
      thm1560SlabRadiusSuperlevel_of_volume
        (thm1560SlabRadiusSuperlevelVolume_closed thm1560RowBallChartTransfer) Y Z hlim φ R C hZ
        hI hIn hcompat ψ Rad hRad,
      thm1560SlabRadiusVolume'_of_children (thm1560SlabRadiusSublevelCover n Δ) hbig
        (thm1560PStarCellSliceVolume_of_lowerBound nashSmallScaleLowerBound'_all) hn hCS Y Z
        hlim φ R C hZ hI hIn hcompat ψ Rad hRad⟩
  obtain ⟨C₀, η, hC₀, hcut⟩ :=
    thm1569_exists_isLimitCutoff_of_isLimitRadius hstar hlim hZ hI hIn hcompat hrad
  exact ⟨C₀, Rad, η, hC₀, hcut, thm1569FlowLineCutoff_of_radiusEntry hcut
    (hent hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc hK hI hIn hcompat ψ Rad hRad)⟩

/-- **The large-`Δ` slab-radius child at `Δ = 4`, for every `E` and `n`**: dimension one by
`thm1560SlabRadiusLargeDelta_dimOne`; otherwise `n + 2 < 4` with `n = dim E ≠ 0` is impossible. -/
theorem thm1569SlabRadiusLargeDelta_four {n : ℕ} :
    Thm1560SlabRadiusLargeDeltaStatement.{u} E n 4 := by
  intro _ hn hCS hΔ
  by_cases h1 : n = 1
  · subst h1
    exact thm1560SlabRadiusLargeDelta_dimOne hn hCS hΔ
  · have h0 := NeZero.ne (Module.finrank ℝ E)
    omega

/-- **`hcut` at `Δ = 4` over (FL) alone**: `Thm1569LimitCutoffStatement' E n 4`. -/
theorem thm1569LimitCutoff'_four_of_flowLineEntry {n : ℕ}
    (hent : Thm1569SlabRadiusFlowLineEntryStatement'.{u} E n 4) :
    Thm1569LimitCutoffStatement'.{u} E n 4 :=
  thm1569LimitCutoff'_of_flowLineEntry thm1569SlabRadiusLargeDelta_four hent

/-- **The box 2.18 binder `hcut` over (FL)**, in the form bound by `bamStruct_thm_2_18_coneALE'`
(`Box218ConeALEAssembled.lean`). -/
theorem thm1569LimitCutoff'_euclidean_of_flowLineEntry
    (hent : ∀ (n : ℕ) [NeZero n],
      Thm1569SlabRadiusFlowLineEntryStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  fun n _ => thm1569LimitCutoff'_four_of_flowLineEntry (hent n)

end RicciFlow.Bamler.Structure
