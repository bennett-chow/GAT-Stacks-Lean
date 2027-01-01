/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560SurvivalLeavesProof
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlueProof

/-! # Local survival of Theorem 15.60 over leaves at `Δ ≥ 3`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.60
(`Thm_limit_from_static`, l.5453), the paragraph after Claim 15.65 (l.5515–5519), and
Theorem 15.28(b) (`Thm_SS_dimension_bound_limit`, l.4996).

`thm1560LocalSurvival_of_leaves` rests on `Thm1560RegularSliceStatement`, which carries no `Δ`;
its only discharge so far (`thm1560RegularSlice_of_singularSliceNull`) goes through
`Thm1560SingularSliceNullStatement`, whose justification is Theorem 2.4(b), i.e. `Δ = 4`
(`Cor_working_ass_holds`, Corollary 17.2). If Sections 16–17 use Theorem 15.60 this is
circular. This file removes that dependence.

## Results (add-only siblings)

* `thm1560RegularSliceDelta_of_windowNull`: `ℛ_s ≠ ∅` for `s < 0`, at `Δ ≥ 3`, **proved** from
  the window null condition `Thm1560WindowNullStatement` (Theorem 15.28(b) on windows). In the
  window `(s - 1, 0)` take a point `x` at time `s / 2` and `r² = -s / 2`; then
  `ν_{x; s}(𝒮*_s) = 0` and `ν_{x; s}` is a probability measure, so `ℛ*_s ≠ ∅`; and
  `ℛ* ⊆ ℛ` (`limitRowStar_subset_regularPart`).
* `thm1560NoEarlyDeathDelta_of_children`: `Thm1560NoEarlyDeathStatement` at `Δ ≥ 3` over the
  translation identity and the `Δ`-version of the regular-slice leaf.
* `thm1560LocalSurvival_of_children_delta`: the local-survival glue over the `Δ`-version.
* `thm1560LocalSurvival_of_leaves_delta`: **the headline**, local survival over the two leaves
  `Thm1560WindowRadiusStatement` and `Thm1560WindowNullStatement`, with the translation
  identity proved (`thm1560KernelTranslation`) and the regular slices derived from the window
  null condition. No input carries or needs `Δ = 4`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **`ℛ_s ≠ ∅` for `s < 0`, in the setting of Theorem 15.28 at `Δ ≥ 3`** (Bamler III,
Theorem 15.28(b), l.4996, with `ℛ* ⊆ ℛ`, Paper II Theorem 9.31). The statement of
`Thm1560RegularSliceStatement` under the hypotheses `dim = n`,
`CanonicalSplittingRegularity n Δ` and `3 ≤ Δ`; it is proved below
(`thm1560RegularSliceDelta_of_windowNull`) from the window null condition. -/
def Thm1560RegularSliceDeltaStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ s : ℝ, s < 0 → ∃ x ∈ R.flow.regularPart, (x.time : ℝ) = s

/-- **`ℛ_s ≠ ∅` from the window null condition.** In the window `(s - 1, 0)` of a far tail,
take a point `x` of the window limit at time `s / 2` (slices of the pair are nonempty) and
`r = √(-s/2)`, so `t(x) - r² = s`. Theorem 15.28(b) on the window gives
`ν_{x; s}(𝒮*_s) = 0`; `ν_{x; s}` is a probability measure, so some point of the slice lies in
`ℛ*`, and `ℛ* ⊆ ℛ` (`limitRowStar_subset_regularPart`). -/
theorem thm1560RegularSliceDelta_of_windowNull {n Δ : ℕ}
    (hnull : Thm1560WindowNullStatement.{u} E n Δ) :
    Thm1560RegularSliceDeltaStatement.{u} E n Δ := by
  intro _ hn hΔ h3 Y Z hlim φ R C hZ s hs
  set a : ℝ := s - 1 with ha
  have ha0 : a < 0 := by linarith
  obtain ⟨N, hNs⟩ := hZ.exists_setting_restrict hlim a
  obtain ⟨hlt, hS⟩ := hNs N le_rfl
  have hInw := limitRowWindow_nontrivial ha0 hlt hS
  have hmem : ∀ t : ℝ, t ≤ 0 → t ∈ R.times := fun t h => by rw [hZ.2.1]; exact h
  have hs2 : s / 2 ∈ Ioo a 0 := ⟨by linarith, by linarith⟩
  obtain ⟨y0⟩ := R.nonempty_slice ⟨s / 2, hmem _ hs2.2.le⟩
  let x := limitRowWindowPoint Z φ R N a (hmem _ hs2.2.le) hs2 y0
  have hxt : (x.time : ℝ) = s / 2 := rfl
  set r : ℝ := Real.sqrt (-s / 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = -s / 2 := Real.sq_sqrt (by linarith)
  have hxs : (x.time : ℝ) - r ^ 2 = s := by rw [hxt, hr2]; ring
  have hsw : s ∈ Ioo a 0 := ⟨by linarith, hs⟩
  have hbase : (x.time : ℝ) - r ^ 2 ∈ (limitRowWindow Z φ R N a none).times := by
    rw [hxs]
    exact ⟨⟨hs.le, hsw⟩, hmem s hs.le⟩
  have h0 := hnull hn hΔ h3 Y Z hlim φ R C hZ a N hlt hS hInw x r hr0 hbase
  -- a point of `ℛ*` in the slice at time `s`
  obtain ⟨y, hy⟩ : ∃ y : (limitRowWindow Z φ R N a none).flow.Slice ⟨_, hbase⟩,
      (⟨⟨_, hbase⟩, y⟩ : (limitRowWindow Z φ R N a none).flow.SpaceTime) ∈
        smoothSet (limitRowWindowCorrespondence Z φ R C N a) (∅ ∩ Ioo a 0)
          hS.ordConnected_times hInw hS.regularPartsCompatible' := by
    by_contra hcon
    push Not at hcon
    have h1 := measure_mono_null (fun y (_ : y ∈ univ) => hcon y) h0
    rw [measure_univ] at h1
    exact one_ne_zero h1
  refine ⟨⟨⟨(x.time : ℝ) - r ^ 2, hbase.2⟩, y⟩, ?_, hxs⟩
  exact limitRowStar_subset_regularPart hZ.2.1 hS hS.ordConnected_times hInw
    hS.regularPartsCompatible' ⟨hbase.1.2, hy⟩

/-- **`Thm1560NoEarlyDeathStatement` at `Δ ≥ 3`** over the translation identity and the
`Δ`-version of the regular-slice leaf: under `dim = n`, `CanonicalSplittingRegularity n Δ` and
`3 ≤ Δ`, the `Δ`-version yields `Thm1560RegularSliceStatement`, and
`thm1560NoEarlyDeath_of_children` applies. -/
theorem thm1560NoEarlyDeath_of_regularSliceDelta {n Δ : ℕ}
    (htr : Thm1560KernelTranslationStatement.{u} E)
    (hreg : Thm1560RegularSliceDeltaStatement.{u} E n Δ) (hn : Module.finrank ℝ E = n)
    (hΔ : CanonicalSplittingRegularity.{u} n Δ) (h3 : 3 ≤ Δ) :
    Thm1560NoEarlyDeathStatement.{u} E := by
  refine thm1560NoEarlyDeath_of_children htr ?_
  intro _ Y Z hlim φ R C hZ s hs
  exact hreg hn hΔ h3 Y Z hlim φ R C hZ s hs

/-- **Theorem 15.60, local survival, over its children at `Δ ≥ 3`**: the glue
`thm1560LocalSurvival_of_children` with the no-early-death input supplied, under the
`Δ`-hypotheses of `Thm1560LocalSurvivalStatement`, by
`thm1560NoEarlyDeath_of_regularSliceDelta`. -/
theorem thm1560LocalSurvival_of_children_delta {n Δ : ℕ}
    (hrad : Thm1560WindowRadiusStatement.{u} E)
    (hnull : Thm1560WindowNullStatement.{u} E n Δ)
    (htr : Thm1560KernelTranslationStatement.{u} E)
    (hreg : Thm1560RegularSliceDeltaStatement.{u} E n Δ) :
    Thm1560LocalSurvivalStatement.{u} E n Δ := by
  intro _ hn h45 hg hRic hK hΔ h3
  exact thm1560LocalSurvival_of_children hrad hnull
    (thm1560NoEarlyDeath_of_regularSliceDelta htr hreg hn hΔ h3) hn h45 hg hRic hK hΔ h3

/-- **Theorem 15.60, local survival, over two leaves at `Δ ≥ 3`** (headline). The leaves are
`Thm1560WindowRadiusStatement` (Lemma 15.16(a) along a subsequence) and
`Thm1560WindowNullStatement` (Theorem 15.28(b) on windows, `Δ ≥ 3`). The translation identity
is `thm1560KernelTranslation`, and `ℛ_s ≠ ∅` is derived from the window null condition
(`thm1560RegularSliceDelta_of_windowNull`); `Thm1560SingularSliceNullStatement` (Theorem
2.4(b), i.e. `Δ = 4` via Corollary 17.2) is not used. -/
theorem thm1560LocalSurvival_of_leaves_delta {n Δ : ℕ}
    (hrad : Thm1560WindowRadiusStatement.{u} E)
    (hnull : Thm1560WindowNullStatement.{u} E n Δ) :
    Thm1560LocalSurvivalStatement.{u} E n Δ :=
  thm1560LocalSurvival_of_children_delta hrad hnull thm1560KernelTranslation
    (thm1560RegularSliceDelta_of_windowNull hnull)

end RicciFlow.Bamler.Structure
