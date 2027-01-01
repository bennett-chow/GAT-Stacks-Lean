/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabBracketLeavesProof
import RicciFlow.Bamler.Structure.Thm1528NullSliceAETwo
import RicciFlow.Bamler.Structure.Thm1569PoleNashConvergenceAssembled

/-! # (PN-a): the pole Nash entropies converge at one good scale (J684)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Thm_NN_in_limit` (a) (l.5251, proof
l.5276–5302) at the pole, under `eq_dnu_SS_0_condition`, which holds "if `Δ ≥ 1` … for almost
every `r`" (l.5261; `Thm_SS_dimension_bound_limit` (b), l.4996). The node is
`Thm1569PoleNashSomeScaleStatement` (`WeakBckwdsDevSlabBracketLeavesProof.lean`).

## Route (non-circular, `Δ = 1`)

* `limitRowSlab_singularSlice_null_ae`: `𝒮_t` of the slab limit `R` has measure zero
  (Definition 3.19) for almost every `t` in a window `(a, 0)`. This is
  `box216_singularSlice_null_of_nullEvery` with Theorem 15.28(b) at every time and `Δ ≥ 3`
  replaced by the proved almost-every-time form at `Δ = 1` (`thm1528NullSliceAEOne`, with
  Assumption 15.6 at `Δ = 1` the proved `canonicalSplittingRegularity_one`), and the proved
  `thm1528RadiusSingular_of_chartRealization limitRowWindowChartRealization` (`𝒮 ⊆ 𝒮*`).
* `thm1569PoleNashSomeScale`: pick a good time `s ∈ (-1, 0)`, `τ = -s`; then the proof of
  `thm1569PoleNashConvergence_of_children` at this `τ`, with the proved setting
  (`thm1569PoleTopSetting`), restriction (`thm1569PoleTopRestrictNash`), `ℛ ⊆ ℛ*(C')`
  (`thm1569PoleTopRegularStar`, from the proved `nashTransferCore'`) and the proved core
  `nashTransferEntropyConvergence'`; the null condition at `r = √τ` comes from the good time.

No CSR`(n, Δ)` with `Δ ≥ 2`, spine box, `hDevWA`, `Thm1569PoleNashConvergenceStatement` or
`Thm1569PoleTopSingularNullStatement` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`𝒮_t` has measure zero for almost every window time, at `Δ = 1`.** Source: l.4996
(Theorem 15.28(b), almost every `t` if `Δ = 1, 2`) with Lemma 15.16(b) (`𝒮 ⊆ 𝒮*`, l.4782).
Pass to the subsequence `φ ∘ ψ` carrying a radius `r̃` (`thm1528RadiusSelection`); in the window
`(a, 0)` of a far tail, `{r̃ = 0}_t` is null for `t` in a conull set `G`
(`thm1528NullSliceAEOne`, `canonicalSplittingRegularity_one`) and contains `𝒮_t`
(`thm1528RadiusSingular_of_chartRealization`). -/
theorem limitRowSlab_singularSlice_null_ae [NeZero (Module.finrank ℝ E)]
    {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) (a : ℝ) :
    ∃ G : Set ℝ, volume Gᶜ = 0 ∧ ∀ t : R.times, (t : ℝ) ∈ Ioo a 0 → (t : ℝ) ∈ G →
      R.flow.IsMeasureZeroSubset t {x | (⟨t, x⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart} := by
  obtain ⟨ψ, hψ, rad, hrad⟩ := thm1528RadiusSelection Y Z hlim φ R C hZ
  have hZ' := isLimitRowSlabLimit_subseq hZ hψ
  obtain ⟨N, hN⟩ := hZ'.exists_setting_restrict hlim a
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hradN := hrad _ N hlt hS
  obtain ⟨G, -, hGc, hG⟩ := thm1528NullSliceAEOne (E := E) (n := Module.finrank ℝ E) rfl
    (canonicalSplittingRegularity_one _) le_rfl Y Z hlim (φ ∘ ψ) R _ hZ' a N hlt hS rad hradN
  refine ⟨G, hGc, fun t htw htG => (hG t htw htG).mono ?_⟩
  intro x hx
  exact ⟨htw, thm1528RadiusSingular_of_chartRealization limitRowWindowChartRealization Y Z hlim
    (φ ∘ ψ) R _ hZ' _ N hlt hS rad hradN _ hx htw⟩

/-- A conull set of reals meets `(-1, 0)`. -/
theorem exists_mem_Ioo_neg_one_zero_of_conull {G : Set ℝ} (hGc : volume Gᶜ = 0) :
    ∃ s ∈ Ioo (-1 : ℝ) 0, s ∈ G := by
  by_contra hne
  have hsub : Ioo (-1 : ℝ) 0 ⊆ Gᶜ := fun s hs hsG => hne ⟨s, hs, hsG⟩
  have h0 := measure_mono_null hsub hGc
  rw [Real.volume_Ioo] at h0
  norm_num at h0

variable (E) in
/-- **(PN-a) `Thm1569PoleNashSomeScaleStatement`, proved.** Take a good time `s ∈ (-1, 0)` of
`limitRowSlab_singularSlice_null_ae` and `τ = -s`. With `a = -τ - 1`, the proved setting child
gives the closed-top window, its correspondence `C'` and the convergence of the poles to `x₀`;
`ν_{x₀;-τ}(𝒮_{-τ}) = 0` at the good time, and `ℛ_{-τ} ⊆ ℛ*(C')` (`thm1569PoleTopRegularStar`),
give the null condition at `r = √τ`; the proved core `nashTransferEntropyConvergence'` and the
proved restriction child conclude as in `thm1569PoleNashConvergence_of_children`. -/
theorem thm1569PoleNashSomeScale : Thm1569PoleNashSomeScaleStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀
  obtain ⟨G, hGc, hG⟩ := limitRowSlab_singularSlice_null_ae hlim hZ (-1)
  obtain ⟨s, hs, hsG⟩ := exists_mem_Ioo_neg_one_zero_of_conull hGc
  have hτ : 0 < -s := neg_pos.2 hs.2
  refine ⟨-s, hτ, ?_⟩
  set τ : ℝ := -s with hτ_def
  set a : ℝ := -τ - 1 with ha_def
  have ha : a < 0 := by linarith
  obtain ⟨M, hM, C', hS, hconvX⟩ := thm1569PoleTopSetting Y Z hlim φ R C hZ hW a ha
  have hx₀mem : (x₀.time : ℝ) ∈ (Iic (0 : ℝ) ∩ Ioc a 0) ∩ R.times :=
    ⟨⟨hx₀.le, by rw [hx₀]; exact ha, hx₀.le⟩, x₀.time.2⟩
  let X : ∀ o, (limitRowTopWindow Z φ R M a o).flow.SpaceTime := fun o =>
    match o with
    | none => ⟨⟨x₀.time, hx₀mem⟩, x₀.point⟩
    | some k => ⟨⟨0, ⟨⟨(Z (φ (k + M))).isGreatest_slab.1, ha, le_rfl⟩,
        (Z (φ (k + M))).isGreatest_slab.1⟩⟩,
        ⟨(Z (φ (k + M))).p, (Z (φ (k + M))).pole_mem_support_slabConjugate⟩⟩
  have hXt : ∀ o, ((X o).time : ℝ) = 0 := by
    intro o
    cases o with
    | none => exact hx₀
    | some k => rfl
  have hIn : ∀ o, (limitRowTopWindow Z φ R M a o).times.Nontrivial := fun o =>
    hS.nontrivial_times o ⟨_, (X o).time.2⟩
  have hr : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hbase : ((X none).time : ℝ) - Real.sqrt τ ^ 2 ∈
      (limitRowTopWindow Z φ R M a none).times := by
    rw [hsq, hXt none]
    have h1 : (0 : ℝ) - τ ≤ 0 := by linarith
    have h2 : a < (0 : ℝ) - τ := by rw [ha_def]; linarith
    refine ⟨⟨h1, h2, h1⟩, ?_⟩
    change (0 : ℝ) - τ ∈ R.times
    rw [hZ.2.1]
    exact h1
  have hval : ((X none).time : ℝ) - Real.sqrt τ ^ 2 = s := by
    rw [hsq, hXt none]
    linarith
  have hsing : (limitRowTopWindow Z φ R M a none).flow.kernel ⟨_, hbase⟩ (X none).time
      (show ((X none).time : ℝ) - Real.sqrt τ ^ 2 ≤ (X none).time from
        sub_le_self _ (sq_nonneg _)) (X none).point
      {y | (⟨⟨_, hbase⟩, y⟩ : (limitRowTopWindow Z φ R M a none).flow.SpaceTime) ∉
        (limitRowTopWindow Z φ R M a none).flow.regularPart} = 0 := by
    have hts : (⟨((X none).time : ℝ) - Real.sqrt τ ^ 2, hbase.2⟩ : R.times) <
        ⟨(X none).time, (X none).time.2.2⟩ := by
      change ((X none).time : ℝ) - Real.sqrt τ ^ 2 < (X none).time
      linarith [pow_pos hr 2]
    have htw : (((⟨((X none).time : ℝ) - Real.sqrt τ ^ 2, hbase.2⟩ : R.times)) : ℝ) ∈
        Ioo (-1 : ℝ) 0 := by
      change ((X none).time : ℝ) - Real.sqrt τ ^ 2 ∈ Ioo (-1 : ℝ) 0
      rw [hval]
      exact hs
    have htG : (((⟨((X none).time : ℝ) - Real.sqrt τ ^ 2, hbase.2⟩ : R.times)) : ℝ) ∈ G := by
      change ((X none).time : ℝ) - Real.sqrt τ ^ 2 ∈ G
      rw [hval]
      exact hsG
    have h0 := hG _ htw htG ⟨(X none).time, (X none).time.2.2⟩ hts (X none).point
    refine measure_mono_null ?_ h0
    intro y hy hreg
    exact hy (limitRowTopWindowPoint_mem_regularPart Z φ R hZ.2.1 M ha _ hreg)
  have hneg : ((X none).time : ℝ) - Real.sqrt τ ^ 2 < 0 := by
    rw [hval]
    exact hs.2
  have hnull : (limitRowTopWindow Z φ R M a none).flow.kernel ⟨_, hbase⟩ (X none).time
      (show ((X none).time : ℝ) - Real.sqrt τ ^ 2 ≤ (X none).time from
        sub_le_self _ (sq_nonneg _)) (X none).point
      {y | (⟨⟨_, hbase⟩, y⟩ : (limitRowTopWindow Z φ R M a none).flow.SpaceTime) ∉
        smoothSet C' {0} hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 := by
    refine measure_mono_null (fun y hy => ?_) hsing
    exact fun hreg => hy (thm1569PoleTopRegularStar E Y Z hlim φ R C hZ hW a ha M hM C' hS hIn
      _ hneg hreg)
  have hcore := nashTransferEntropyConvergence' (E := E) (limitRowTopWindow Z φ R M a) C' {0}
    hS hIn 1 Y one_pos (limitRowTopWindowNashSupportRow' Z φ R M a) ⟨0, fun _ => le_rfl⟩ X
    (Real.sqrt τ) hr hbase (hconvX X hXt) hnull
  have hlimit : limitPointedNash (limitRowTopWindow Z φ R M a none).flow
      (Module.finrank ℝ E) (X none) (Real.sqrt τ ^ 2) =
      limitPointedNash R.flow (Module.finrank ℝ E) x₀ τ := by
    rw [hsq]
    exact thm1569PoleTopRestrictNash (Module.finrank ℝ E) R hZ.2.1 a ha x₀ hx₀mem τ hτ
      (by rw [hx₀, ha_def]; linarith)
  rw [hlimit] at hcore
  rw [← tendsto_add_atTop_iff_nat M]
  refine hcore.congr fun k => ?_
  change pointedNashEntropy (Z (φ (k + M))).shiftMetric (Z (φ (k + M))).shiftKernel
    ((0 : ℝ) - Real.sqrt τ ^ 2) 0 (Z (φ (k + M))).p = _
  have hst : (0 : ℝ) - τ < 0 := by linarith
  have hs' : (Z (φ (k + M))).shiftStart ≤ 0 - τ := by
    have := hM k
    rw [ha_def] at this
    linarith
  rw [hsq, (Z (φ (k + M))).pointedNashEntropy_shift hst
    ((Z (φ (k + M))).Icc_add_subset hs' le_rfl), add_zero, zero_sub, ← sub_eq_add_neg]

end RicciFlow.Bamler.Structure
