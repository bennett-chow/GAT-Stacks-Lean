/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550CompletenessTwoChildren
import RicciFlow.Bamler.Structure.Lem1527EtaCutoff
import RicciFlow.Bamler.Structure.Thm1560BackwardNonSurvivorProof
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityTwoProved
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Bamler.Spacetime.SliceTransition
import RicciFlow.Analysis.Heat.InitialRegularityDischarge

/-! # Theorem 15.50 (v): constancy of the integrated entropy along `y∞_l`-lines, over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof of (v), TeX lines 5398–5430, with
Lemma 15.27 (`Lem_eta_r_on_RR`, l.4952) and Lemma 15.16 (`Lem_tdrrm`, l.4741).
This file proves the frozen node `Thm1550EntropyLineConstancyStatement n Δ k`
(`Thm1550CompletenessTwoChildren.lean`, line 114) over named children
(`thm1550EntropyLineConstancy_of_children`).

## The route (the source's, in `ν`-form)

Fix the line `γ` on `[α, β]` in `ℛ_t`, `τ > 0` with `t - τ > a`, and write `x_s = (t, γ s)`,
`K_s = K(x_s; ·)`, `h_s = -log K_s - (n/2) log(4πσ)` on `ℛ_{t-σ}`, so that
`𝒩_{x_s}(σ) = ∫_{ℛ_{t-σ}} h_s dν_{x_s;t-σ} - n/2` (`limitPointedNash`). Truncate:

* in the level of the kernel, by `ψ_δ((4πσ)^{n/2} K_s)` with `ψ_δ = 0` on `[0, δ]`, `= 1` on
  `[2δ, ∞)` (`elc1550LevelCut`; the source's `η̄_δ(e^{-f_s}) = ψ_δ(e^{-f_s}) e^{-f_s}`);
* in space-time, by the cutoffs `η_r` of Lemma 15.27(b) on the limit (`Thm1560IsLimitCutoff`).

`elc1550TruncInt w δ x τ = ∫_{τ/2}^{τ} ∫_{ℛ_{t-σ}} h ψ_δ w dν dσ` (`w = η_r` or `w = 1`).

1. *Slope* (`Thm1550LineTruncSlopeStatement`, over `Thm1550LineKernelDerivStatement`): on each
   slice, `d/ds ∫ h_s ψ_δ η_r dν_s = ∫ h_s ψ_δ ∇y∞_l · ∇η_r dν_s` (from (iv),
   `∂_s K_s = -∇K_s · ∇y∞_l`, and Green's identity with `Δy∞_l = 0`), so the slice difference
   between `s = α, β` is `≤ (L/r) |{0 < Rad ≤ 2r} ∩ P*|_{g_{t-σ}}`.
2. *Volume* (Lemma 15.27(a) at `Δ = 2`, `ε = 1/2`, proved glue here): integrating in `σ`,
   `|T_r(α) - T_r(β)| ≤ (L/r) Cv (2r)^{3/2} → 0`. This is the only place `Δ ≥ 2` is used,
   through `CanonicalSplittingRegularity n 2` (proved: `canonicalSplittingRegularity_two_proved`).
3. *`r → 0`* (`Thm1550LineTruncCutoffLimitStatement`) and *`δ → 0`*
   (`Thm1550LineTruncDeltaLimitStatement`), both dominated convergence; the latter yields
   `thm1550IntNash + nτ/4`.

`Thm1550LineTruncIntegrableStatement` supplies the interval integrability in `σ` used in 2.

## Bindings

* Lemma 15.27 on the limit is the existing frozen node `Thm1560LimitCutoffStatement E n 2`,
  fed with `Lem1527Statement n 2`, which is `CanonicalSplittingRegularity.lem1527_eta_r_on_RR`
  over the proved `canonicalSplittingRegularity_two_proved n` and Lemma 15.27's two open
  children `Lem159bSmallSliceVolumeStatement n` and `Lem1527CutoffSmoothingStatement n`, bound
  here as named binders (not restated).
* The hypothesis `CanonicalSplittingRegularity n Δ` of the target is not used: `Δ = 2` suffices.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The truncated integrated entropy -/

/-- The level cutoff `ψ_δ(a) = smoothTransition((a - δ)/δ)`: smooth, in `[0, 1]`, `0` for
`a ≤ δ` and `1` for `a ≥ 2δ` (when `δ > 0`). -/
def elc1550LevelCut (δ a : ℝ) : ℝ := Real.smoothTransition ((a - δ) / δ)

/-- A weight on the regular part, extended by `0` to space-time. -/
def elc1550CutWeight {I : Set ℝ} (F : MetricFlow.{u} I) (w : F.regularPart → ℝ) :
    F.SpaceTime → ℝ :=
  open scoped Classical in fun y => if hy : y ∈ F.regularPart then w ⟨y, hy⟩ else 0

/-- **The truncated slice entropy integral** at lag `σ`:
`∫_{ℛ_{t-σ}} h ψ_δ((4πσ)^{n/2} K) w dν_{z;t-σ}` with `h = -log K - (n/2) log(4πσ)`,
`K = K(z; ·)`, as in `limitPointedNash` (junk `0` if `σ ≤ 0` or `𝔱(z) - σ ∉ I`). -/
def elc1550TruncSlice {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ) (w : F.SpaceTime → ℝ)
    (δ : ℝ) (z : F.SpaceTime) (σ : ℝ) : ℝ :=
  open scoped Classical in
  if h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I then
    ∫ y in regularSlice F ⟨_, h.2⟩,
        (-Real.log (F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) -
            (n : ℝ) / 2 * Real.log (4 * Real.pi * σ)) *
          elc1550LevelCut δ
            ((4 * Real.pi * σ) ^ ((n : ℝ) / 2) * F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) *
          w ⟨⟨_, h.2⟩, y⟩
      ∂F.kernel ⟨_, h.2⟩ z.time (show (z.time : ℝ) - σ ≤ z.time from sub_le_self _ h.1.le)
        z.point
  else 0

/-- **The truncated integrated entropy** `∫_{τ/2}^{τ} elc1550TruncSlice w δ z σ dσ`. -/
def elc1550TruncInt {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ) (w : F.SpaceTime → ℝ)
    (δ : ℝ) (z : F.SpaceTime) (τ : ℝ) : ℝ :=
  ∫ σ in τ / 2..τ, elc1550TruncSlice F n w δ z σ

/-- **`∂_s K(x_s; y) = -∇_y K(x_s; y) · ∇y∞_l(y)` along a `y∞_l`-line** `s ↦ x_s = (t, γ s)`,
read in every regular chart at an earlier time `s₀ < t` whose slice lies in `ℛ_{(a,0)}`, for
`s ∈ (α, β)`. -/
def Elc1550KernelLineDeriv {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ) {k : ℕ}
    (yinf : Fin k → F.SpaceTime → ℝ) (t : I) (l : Fin k) (α β : ℝ) (γ : ℝ → F.Slice t) :
    Prop :=
  ∀ (c₀ : F.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ c₀.times), s₀ < (t : ℝ) →
    (∀ p, c₀.toSpaceTime (p, ⟨s₀, h₀⟩) ∈ thm1550Reg F a) →
    ∀ (p₀ : c₀.Carrier) (s : ℝ), s ∈ Ioo α β →
      HasDerivAt (fun s' => F.regularPartHeatKernel ⟨t, γ s'⟩ (c₀.toSpaceTime (p₀, ⟨s₀, h₀⟩)))
        (-(c₀.metric s₀).inner p₀
          (gradientFun (c₀.metric s₀) (fun q => F.regularPartHeatKernel ⟨t, γ s⟩
            (c₀.toSpaceTime (q, ⟨s₀, h₀⟩))) p₀)
          (gradientFun (c₀.metric s₀) (fun q => yinf l (c₀.toSpaceTime (q, ⟨s₀, h₀⟩))) p₀)) s

/-! ## A generic step (proved) -/

/-- **Integrating a slice-wise slope bound.** If `|f σ - g σ| ≤ L V(t - σ)` on `[c, d]` and
`∫_S V ≤ B` with `[t - d, t - c] ⊆ S`, then `|∫_c^d f - ∫_c^d g| ≤ L B`. -/
theorem elc1550_abs_sub_intervalIntegral_le {f g : ℝ → ℝ} {V : ℝ → ℝ≥0∞} {S : Set ℝ}
    {c d t L B : ℝ} (hcd : c ≤ d) (hf : IntervalIntegrable f volume c d)
    (hg : IntervalIntegrable g volume c d) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hS : Icc (t - d) (t - c) ⊆ S)
    (hfg : ∀ σ ∈ Icc c d, ENNReal.ofReal |f σ - g σ| ≤ ENNReal.ofReal L * V (t - σ))
    (hV : ∫⁻ u in S, V u ≤ ENNReal.ofReal B) :
    |(∫ σ in c..d, f σ) - ∫ σ in c..d, g σ| ≤ L * B := by
  have hfg' : IntervalIntegrable (fun σ => f σ - g σ) volume c d := hf.sub hg
  have hcov : ∫⁻ σ in Icc c d, V (t - σ) ≤ ∫⁻ u in S, V u := by
    calc ∫⁻ σ in Icc c d, V (t - σ)
        = ∫⁻ σ, (Icc (t - d) (t - c)).indicator V (t - σ) := by
          rw [← lintegral_indicator measurableSet_Icc]
          congr 1
          funext σ
          by_cases h : σ ∈ Icc c d
          · have h' : t - σ ∈ Icc (t - d) (t - c) := ⟨by linarith [h.2], by linarith [h.1]⟩
            rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
          · have h' : t - σ ∉ Icc (t - d) (t - c) := fun h'' =>
              h ⟨by linarith [h''.2], by linarith [h''.1]⟩
            rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
      _ = ∫⁻ u, (Icc (t - d) (t - c)).indicator V u := lintegral_sub_left_eq_self _ t
      _ = ∫⁻ u in Icc (t - d) (t - c), V u := lintegral_indicator measurableSet_Icc _
      _ ≤ ∫⁻ u in S, V u := lintegral_mono_set hS
  rw [← intervalIntegral.integral_sub hf hg]
  refine (intervalIntegral.abs_integral_le_integral_abs hcd).trans ?_
  rw [intervalIntegral.integral_of_le hcd,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun σ => abs_nonneg _)
      (Integrable.abs hfg'.1).aestronglyMeasurable]
  have hle : ∫⁻ σ in Ioc c d, ENNReal.ofReal |f σ - g σ| ≤ ENNReal.ofReal (L * B) := by
    calc ∫⁻ σ in Ioc c d, ENNReal.ofReal |f σ - g σ|
        ≤ ∫⁻ σ in Icc c d, ENNReal.ofReal |f σ - g σ| := lintegral_mono_set Ioc_subset_Icc_self
      _ ≤ ∫⁻ σ in Icc c d, ENNReal.ofReal L * V (t - σ) :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hfg))
      _ = ENNReal.ofReal L * ∫⁻ σ in Icc c d, V (t - σ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal L * ENNReal.ofReal B := by gcongr; exact hcov.trans hV
      _ = ENNReal.ofReal (L * B) := (ENNReal.ofReal_mul hL).symm
  calc _ ≤ (ENNReal.ofReal (L * B)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = L * B := ENNReal.toReal_ofReal (mul_nonneg hL hB)

/-! ## The children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (interval integrability in `σ`).** With the hypotheses of the target, cutoff data
`Thm1560IsLimitCutoff … 2 C₀ Rad η` on `R`, `z ∈ ℛ_t`, `t ∈ (a, 0)`, `t - τ > a`, `δ, r > 0`:
`σ ↦ elc1550TruncSlice (η_r) δ z σ` is interval integrable on `[τ/2, τ]`.

*Why true.* On `{ψ_δ > 0}`, `(4πσ)^{n/2} K ≥ δ`, so `h ≤ -log δ`; the heat kernel upper bound
`K(z; ·) ≤ C σ^{-n/2}` on the limit (Lemma 15.9(a); on `R`: `Thm1560LimitGaussianUpperStatement`,
closed) gives `h ≥ -C`. So the integrand is bounded by `C_δ` against a sub-probability measure,
and `|elc1550TruncSlice| ≤ C_δ`. Measurability in `σ`: cover `ℛ` by countably many regular
charts (second countable) with a partition of unity; in a chart `M' × I'` the slice integral
is `∫_{M'} χ G(K) w K dg'_{s}` (`comap_kernel_eq_withDensity_regularPartHeatKernel`), measurable
in `s` by Tonelli; sum the countable family. Size: 250–350 lines.

*Refute verdict.* No counterexample: bounded and measurable. Junk: `σ ∈ [τ/2, τ]` keeps
`t - σ ∈ (a, 0) ⊆ I`, so the junk branch is not hit; `log 0` only off `ℛ` (`K > 0` on `ℛ`).
Not vacuous: rows `ℝ^k × N`. -/
def Thm1550LineTruncIntegrableStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (hI' : R.times.OrdConnected) (hIn' : R.times.Nontrivial)
        (hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
        Thm1560IsLimitCutoff R hI' hIn' hcompat' 2 C₀ Rad η →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ τ : ℝ, 0 < τ → a < (t : ℝ) - τ →
      ∀ z : R.flow.Slice t, (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
      ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, 0 < r →
        IntervalIntegrable (fun σ => elc1550TruncSlice R.flow (Module.finrank ℝ E)
          (elc1550CutWeight R.flow (η r)) δ ⟨t, z⟩ σ) volume (τ / 2) τ

variable (E) in
/-- **Child (`δ → 0`; source: "letting `δ → 0` and using (eq_general_fs_bounds)").** With the
hypotheses of the target, for `z ∈ ℛ_t`, `t ∈ (a, 0)`, `τ > 0`, `t - τ > a`:
`elc1550TruncInt 1 δ z τ → thm1550IntNash z τ + nτ/4` as `δ → 0⁺`.

*Why true.* `∫_{τ/2}^{τ} 𝒩_z = ∫_{τ/2}^{τ} ∫ h dν - (n/2)(τ/2)`, once `σ ↦ ∫ h dν` is
integrable. Lemma 15.16 / 15.9 on the limit: `-h ≤ C` (kernel upper bound) and
`∫_{τ/2}^{τ} ∫ |h| dν dσ ≤ C` (the source's `∫∫ |f e^{-f}| ≤ C`, from the Gaussian upper bound
and the `P*`-volume bounds `Thm1560PStarCellSliceVolumeStatement`, closed). Since `K > 0` on `ℛ`
(`regularPartHeatKernel_pos_of_isHConcentrated`), `ψ_δ((4πσ)^{n/2} K) → 1` pointwise; with
`|h ψ_δ| ≤ |h|`, dominated convergence in `y` and then in `σ` (measurability as in
`Thm1550LineTruncIntegrableStatement`). Size: 300–400 lines.

*Refute verdict.* Arithmetic checked: `∫_{τ/2}^{τ} (n/2) dσ = nτ/4`. If `σ ↦ ∫ h dν` failed to be
integrable the right side would carry the Bochner junk; it is integrable by the bound above, so
no junk enters. Not vacuous (rows `ℝ^k × N`). -/
def Thm1550LineTruncDeltaLimitStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ τ : ℝ, 0 < τ → a < (t : ℝ) - τ →
      ∀ z : R.flow.Slice t, (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
        Tendsto (fun δ => elc1550TruncInt R.flow (Module.finrank ℝ E) (fun _ => 1) δ ⟨t, z⟩ τ)
          (𝓝[>] 0)
          (𝓝 (thm1550IntNash R.flow (Module.finrank ℝ E) ⟨t, z⟩ τ +
            (Module.finrank ℝ E : ℝ) * τ / 4))

variable (E) in
/-- **Child (`r → 0` at fixed `δ`; source: "the right-hand side goes to zero as `r → 0`").**
With the hypotheses of the target and cutoff data `Thm1560IsLimitCutoff … 2 C₀ Rad η`, for
`z ∈ ℛ_t`, `t ∈ (a, 0)`, `t - τ > a`, `δ > 0`:
`elc1550TruncInt (η_r) δ z τ → elc1550TruncInt 1 δ z τ` as `r → 0⁺`.

*Why true.* For `y ∈ ℛ` with `𝔱(y) < 0`, `Rad(y) > 0` (first clause of `Thm1560IsLimitCutoff`),
so `η_r(y) = 1` once `2r ≤ Rad(y)` ((b2)); the integrals see only `y ∈ ℛ_{t-σ}`, `t - σ < 0`.
With `0 ≤ η_r ≤ 1` ((b1)) the integrand is bounded by `C_δ` (as in
`Thm1550LineTruncIntegrableStatement`): dominated convergence in `y`, then in `σ` along any
sequence `r_j → 0`. Size: 200–300 lines.

*Refute verdict.* No counterexample: pointwise convergence on the whole domain of integration,
uniform bound. The weight `1` and `elc1550CutWeight (η r)` agree off nothing that is integrated
(both are evaluated on `ℛ` only). Not vacuous. -/
def Thm1550LineTruncCutoffLimitStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (hI' : R.times.OrdConnected) (hIn' : R.times.Nontrivial)
        (hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
        Thm1560IsLimitCutoff R hI' hIn' hcompat' 2 C₀ Rad η →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ τ : ℝ, 0 < τ → a < (t : ℝ) - τ →
      ∀ z : R.flow.Slice t, (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun r => elc1550TruncInt R.flow (Module.finrank ℝ E)
            (elc1550CutWeight R.flow (η r)) δ ⟨t, z⟩ τ) (𝓝[>] 0)
          (𝓝 (elc1550TruncInt R.flow (Module.finrank ℝ E) (fun _ => 1) δ ⟨t, z⟩ τ))

variable (E) in
/-- **Child (the kernel along a line; source: "By (eq_K_infty_spatial_symm) we have
`∂_s f_s = ∇y∞_l · ∇f_s`").** With the hypotheses of the target, along a `y∞_l`-line `γ` on
`[α, β]` in `ℛ_t`, `t ∈ (a, 0)`: `Elc1550KernelLineDeriv R.flow a yinf t l α β γ`.

*Why true.* (1) *The line is the integral curve of `∇y∞_l`* (150–250 lines): near `γ s` take a
regular chart at time `t` with slice in `ℛ_{(a,0)}` (`RegularChart.restrictOpen`), where the slice
map is a local isometry (`RegularChart.localIsometry`); `∇y∞_l` is unit (Gram) and parallel
(Hessian), so locally `g_t = dy² + g_N` with `y = y∞_l`; then `d_t(γ s', γ s) ≤ |s' - s| =
|y(γ s') - y(γ s)|` forces the `N`-component to be constant, i.e. `γ` is the flow line of
`∇y∞_l`, smooth with velocity `∇y∞_l`. (2) *Chain rule* (100–150 lines): `K(·; y)` is smooth in
the later variable on `ℛ` (heat equation, Bamler II Thm 9.12(f)), so
`∂_s K(x_s; y) = ∇_{x₁} K · ∇y∞_l(x_s)`, which is `-∇_{x₀} K · ∇y∞_l(y)` by
`Thm1550KernelIdentity`. Size: 250–400 lines.

*Refute verdict.* Sign checked against (iv) (`Thm1550KernelIdentity`: the two terms sum to `0`).
Only interior `s ∈ (α, β)` (no one-sided derivatives). `k = 0` or `α = β` is vacuous. Not vacuous
on rows `ℝ^k × N`, where `K(x + s e_l; y) = K(x; y - s e_l)`. -/
def Thm1550LineKernelDerivStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ (l : Fin k) (α β : ℝ), α ≤ β →
      ∀ γ : ℝ → R.flow.Slice t,
        (∀ σ ∈ Icc α β, (⟨t, γ σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) →
        LipschitzOnWith 1 γ (Icc α β) →
        (∀ σ ∈ Icc α β, yinf l ⟨t, γ σ⟩ = yinf l ⟨t, γ α⟩ + (σ - α)) →
        Elc1550KernelLineDeriv R.flow a yinf t l α β γ

variable (E) in
/-- **Child (the slice slope; source: eq_fsetaefs and "the right-hand side goes to zero").** With
the hypotheses of the target, cutoff data `Thm1560IsLimitCutoff … 2 C₀ Rad η`, a `y∞_l`-line
`γ` on `[α, β]` in `ℛ_t` along which the kernel obeys `Elc1550KernelLineDeriv`, `t - τ > a` and
`δ > 0`: there are `x₀` at time `0`, `A, Tm ≥ 0` and `L ≥ 0` such that for every `r > 0` and
`σ ∈ [τ/2, τ]` the slice difference of `elc1550TruncSlice (η_r) δ` between `x_α` and `x_β` is
`≤ (L/r) |{0 < Rad ≤ 2r} ∩ P*(x₀; A, -Tm) ∩ ℛ_{<0}|_{g_{t-σ}}` (the set of Lemma 15.27(a)).

*Why true.* Write `u = t - σ`, `G(k) = (-log k - c) ψ_δ(c' k)`, `H(k) = G(k) k` (smooth on
`[0, ∞)`, `0` near `0`). With `dν_s = K_s dg_u` (`comap_kernel_eq_withDensity…`),
`S(s) = ∫_{ℛ_u} H(K_s) η_r dg_u`. (1) *Support*: `{ψ_δ(c' K_s) > 0} ⊆ int P*(x₀; A, -Tm)` for
all `s ∈ [α, β]` (Gaussian upper bound and `H_n`-concentration; `γ` is `1`-Lipschitz), so with
(b5) the integrands are supported in one compact subset of `ℛ_u`. (2) *Derivative* (200–250
lines): differentiate under the integral (`Elc1550KernelLineDeriv`):
`S'(s) = -∫ H'(K_s) ∇K_s · ∇y∞_l η_r dg_u = ∫ H(K_s) ∇y∞_l · ∇η_r dg_u`, by Green's first
identity (`green_first_integral_inner_grad_eq_neg_integral_smul_laplacian`) in charts with a
partition of unity, and `Δy∞_l = 0` (Hessian). (3) *Bound* (100–150 lines): `∇η_r ≠ 0` forces
`0 < η_r < 1`, so `r ≤ Rad < 2r` ((b1), (b2)), on an open set `O ⊆` the set above; `sliceVolume`
of an open set is its volume; `|G| ≤ C_δ`, `K ≤ Kmax`, `|∇η_r| ≤ C₀/r` ((b3)), `|∇y∞_l| = 1`.
Integrate `S'` over `[α, β]`: `L = C_δ Kmax C₀ (β - α)`. Size: 400–550 lines; planned split at
(2)/(3) once a slice measure on `ℛ_u` is available (the repository's `dg_u` is chart-wise).

*Refute verdict.* `sliceVolume` is an inner (packing) volume, which can undercount non-open sets;
the bound survives because the integrand lives on the open set `O ⊆` the set (step 3). The
cutoff weight is evaluated only on `ℛ`. If the set has volume `0`, both slices agree, which is
correct: then `∇η_r = 0` wherever `ψ_δ > 0`. Not vacuous. -/
def Thm1550LineTruncSlopeStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (hI' : R.times.OrdConnected) (hIn' : R.times.Nontrivial)
        (hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
        Thm1560IsLimitCutoff R hI' hIn' hcompat' 2 C₀ Rad η →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ (l : Fin k) (α β : ℝ), α ≤ β →
      ∀ γ : ℝ → R.flow.Slice t,
        (∀ σ ∈ Icc α β, (⟨t, γ σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) →
        LipschitzOnWith 1 γ (Icc α β) →
        (∀ σ ∈ Icc α β, yinf l ⟨t, γ σ⟩ = yinf l ⟨t, γ α⟩ + (σ - α)) →
        Elc1550KernelLineDeriv R.flow a yinf t l α β γ →
        ∀ τ : ℝ, 0 < τ → a < (t : ℝ) - τ → ∀ δ : ℝ, 0 < δ →
        ∃ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 ∧ ∃ (A Tm : ℝ≥0)
          (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times) (L : ℝ), 0 ≤ L ∧
          ∀ r : ℝ≥0, 0 < r → ∀ σ ∈ Icc (τ / 2) τ,
            ENNReal.ofReal
                |elc1550TruncSlice R.flow (Module.finrank ℝ E)
                    (elc1550CutWeight R.flow (η (r : ℝ))) δ ⟨t, γ α⟩ σ -
                  elc1550TruncSlice R.flow (Module.finrank ℝ E)
                    (elc1550CutWeight R.flow (η (r : ℝ))) δ ⟨t, γ β⟩ σ| ≤
              ENNReal.ofReal (L / r) *
                (thm1560Spacetime R.flow hI' hIn' hcompat').sliceVolume ((t : ℝ) - σ)
                  {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧
                    0 < Rad x ∧ Rad x ≤ ((2 * r : ℝ≥0) : ℝ≥0∞) ∧
                    (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase}

/-! ## The closing theorem -/

/-- **Theorem 15.50 (v), constancy of the integrated entropy along `y∞_l`-lines, over its
children.** Lemma 15.27 on the limit at `Δ = 2` (`Thm1560LimitCutoffStatement E n 2`, fed by
`lem1527_eta_r_on_RR` over `canonicalSplittingRegularity_two_proved` and Lemma 15.27's open
children `hvol`, `hcut`) gives `C₀, Rad, η`. For `δ > 0`, the slope child and Lemma 15.27(a)
at `ε = 1/2` give `|T_r(α) - T_r(β)| ≤ 2 L Cv √(2r)`; with the `r → 0` child the
`δ`-truncations agree; the `δ → 0` child concludes. -/
theorem thm1550EntropyLineConstancy_of_children {n Δ k : ℕ}
    (hvol : ∀ [NeZero n], Lem159bSmallSliceVolumeStatement.{u, u} n)
    (hcut : ∀ [NeZero n], Lem1527CutoffSmoothingStatement.{u, u} n)
    (hLim : Thm1560LimitCutoffStatement.{u} E n 2)
    (hInt : Thm1550LineTruncIntegrableStatement.{u} E k)
    (hDel : Thm1550LineTruncDeltaLimitStatement.{u} E k)
    (hRlim : Thm1550LineTruncCutoffLimitStatement.{u} E k)
    (hDer : Thm1550LineKernelDerivStatement.{u} E k)
    (hSlope : Thm1550LineTruncSlopeStatement.{u} E k) :
    Thm1550EntropyLineConstancyStatement.{u} E n Δ k := by
  intro _ hn _ _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
    hhess htime htie hker t hat ht0 l α β hαβ γ hreg hLip hlin τ hτ hτa
  have : NeZero n := ⟨by rw [← hn]; exact NeZero.ne _⟩
  have hL : Lem1527Statement.{u, u} n 2 :=
    (canonicalSplittingRegularity_two_proved.{u} n).lem1527_eta_r_on_RR
      ⟨by norm_num, by norm_num⟩ hvol hcut
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hI' : R.times.OrdConnected := by rw [hI0]; exact ordConnected_Iic
  have hIn' : R.times.Nontrivial := by
    rw [hI0]; exact ⟨-1, mem_Iic.2 (by norm_num), 0, mem_Iic.2 le_rfl, by norm_num⟩
  have hH : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated
  have hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart :=
    MetricFlow.RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (MetricFlow.transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity hH)
  obtain ⟨C₀, Rad, η, -, hcd⟩ :=
    hLim hn hL (canonicalSplittingRegularity_two_proved n) Y Z hlim φ R C hZ hI' hIn' hcompat'
  have hαm : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
  have hβm : β ∈ Icc α β := ⟨hαβ, le_rfl⟩
  have hder := hDer Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
    hhess htime htie hker t hat ht0 l α β hαβ γ hreg hLip hlin
  -- the `δ`-truncations agree
  have hδeq : ∀ δ : ℝ, 0 < δ →
      elc1550TruncInt R.flow (Module.finrank ℝ E) (fun _ => 1) δ ⟨t, γ α⟩ τ =
        elc1550TruncInt R.flow (Module.finrank ℝ E) (fun _ => 1) δ ⟨t, γ β⟩ τ := by
    intro δ hδ
    have hA := hRlim Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
      hhess htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 τ hτ hτa (γ α)
      (hreg α hαm) δ hδ
    have hB := hRlim Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
      hhess htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 τ hτ hτa (γ β)
      (hreg β hβm) δ hδ
    obtain ⟨x₀, hx₀, A, Tm, hbase, L, hL0, hsl⟩ := hSlope Y Z y hlim hy φ R C hZ a M hlt hS hI
      hIn hcompat D ξ hξ yinf hconv hgram hhess htime htie hker hI' hIn' hcompat' C₀ Rad η hcd
      t hat ht0 l α β hαβ γ hreg hLip hlin hder τ hτ hτa δ hδ
    obtain ⟨rbar, Cv, hrbar, hCv, hvb⟩ := hcd.2.1 x₀ hx₀ A Tm (1 / 2) (by norm_num) hbase
    have hsub : Icc ((t : ℝ) - τ) ((t : ℝ) - τ / 2) ⊆ R.times := by
      intro u hu; rw [hI0]; exact mem_Iic.2 (by linarith [hu.2])
    have hbound : ∀ r ∈ Ioo (0 : ℝ) (rbar / 2),
        ‖elc1550TruncInt R.flow (Module.finrank ℝ E) (elc1550CutWeight R.flow (η r)) δ
              ⟨t, γ α⟩ τ -
            elc1550TruncInt R.flow (Module.finrank ℝ E) (elc1550CutWeight R.flow (η r)) δ
              ⟨t, γ β⟩ τ‖ ≤
          2 * L * Cv * (2 * r) ^ (1 / 2 : ℝ) := by
      intro r hr
      set q : ℝ≥0 := r.toNNReal
      have hq : (q : ℝ) = r := Real.coe_toNNReal r hr.1.le
      have hq0 : 0 < q := Real.toNNReal_pos.2 hr.1
      have h2q : ((2 * q : ℝ≥0) : ℝ) = 2 * r := by push_cast; rw [hq]
      have hsl' := hsl q hq0
      rw [hq] at hsl'
      have hv := (hvb (2 * q) (mul_pos two_pos hq0) (by rw [h2q]; linarith [hr.2])).1
      have hmain := elc1550_abs_sub_intervalIntegral_le (by linarith)
        (hInt Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess
          htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 τ hτ hτa (γ α)
          (hreg α hαm) δ hδ r hr.1)
        (hInt Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess
          htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 τ hτ hτa (γ β)
          (hreg β hβm) δ hδ r hr.1)
        (div_nonneg hL0 hr.1.le)
        (mul_nonneg hCv (Real.rpow_nonneg (NNReal.coe_nonneg _) _))
        hsub hsl' hv
      rw [Real.norm_eq_abs]
      refine hmain.trans (le_of_eq ?_)
      have he : ((2 : ℕ) : ℝ) - 1 / 2 = 1 + 1 / 2 := by norm_num
      have hr0 : r ≠ 0 := hr.1.ne'
      rw [h2q, he, Real.rpow_add (by linarith [hr.1]), Real.rpow_one]
      field_simp
    have hzero : Tendsto (fun r : ℝ =>
        elc1550TruncInt R.flow (Module.finrank ℝ E) (elc1550CutWeight R.flow (η r)) δ
            ⟨t, γ α⟩ τ -
          elc1550TruncInt R.flow (Module.finrank ℝ E) (elc1550CutWeight R.flow (η r)) δ
            ⟨t, γ β⟩ τ) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => 2 * L * Cv * (2 * r) ^ (1 / 2 : ℝ)) :=
        continuous_const.mul ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp
          (continuous_const.mul continuous_id))
      have h0 := hc.tendsto 0
      rw [mul_zero, Real.zero_rpow (by norm_num), mul_zero] at h0
      refine squeeze_zero_norm' ?_ (h0.mono_left nhdsWithin_le_nhds)
      filter_upwards [Ioo_mem_nhdsGT (half_pos hrbar)] with r hr
      exact hbound r hr
    have := tendsto_nhds_unique (hA.sub hB) hzero
    linarith
  have hA0 := hDel Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
    hhess htime htie hker t hat ht0 τ hτ hτa (γ α) (hreg α hαm)
  have hB0 := hDel Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
    hhess htime htie hker t hat ht0 τ hτ hτa (γ β) (hreg β hβm)
  have hB1 : Tendsto (fun δ => elc1550TruncInt R.flow (Module.finrank ℝ E) (fun _ => 1) δ
      ⟨t, γ α⟩ τ) (𝓝[>] 0)
      (𝓝 (thm1550IntNash R.flow (Module.finrank ℝ E) ⟨t, γ β⟩ τ +
        (Module.finrank ℝ E : ℝ) * τ / 4)) := by
    refine hB0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hδeq δ hδ).symm
  have := tendsto_nhds_unique hA0 hB1
  linarith

end RicciFlow.Bamler.Structure
