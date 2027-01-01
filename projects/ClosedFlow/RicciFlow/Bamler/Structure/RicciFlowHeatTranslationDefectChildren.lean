/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTranslationAsymptoticChildren
import RicciFlow.Bamler.Structure.RicciFlowHeatHessianDefectProof

/-! # The time-translation defect of a heat flow under Ricci flow, over four children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.60, TeX lines
5487–5496 (`□ ∂_h u'' = 0`, `□ ∂_t u'' = 2 Ric · ∇²u''` and the displayed three-line
estimate). The frozen generic leaf `RicciFlowHeatTranslationDefectStatement E`
(`Thm1560RowTranslationAsymptoticChildren.lean`) is proved here
(`ricciFlowHeatTranslationDefect_of_children`) over four named children.

Write `u_σ = P_{σ, ·} f` (`kernelEvolution g K σ f`), `Q(σ) = ∫ e u_σ(σ + τ) dg_{σ + τ}`
(`rfhtdPair`), `W_σ(t) = Δ_t u_σ(t) - P_{σ, t}(Δ_σ f)` (`rfhtdLaplacianDefect`, the
`∂_σ + ∂_t` derivative of `u_σ`), `V = volumeRateWithin g a T` (`= -R` for a Ricci flow) and
`ν_t = K(p, T; ·, t) dg_t`.

* `HeatTranslationDerivativeStatement` (generic heat kernel, no Ricci flow): the integrated
  derivative formula `Q(s') - Q(s) = ∫_s^{s'} (∫ e W_σ(σ + τ) dg + ∫ e V u_σ dg) dσ`.
* `RicciFlowLaplacianEvolutionStatement` (Ricci flow): `□ Δy = 2 ⟨Ric, ∇²y⟩` for a smooth
  heat solution `y` (the contracted Bianchi identity removes the gradient term).
* `RicciFlowHeatLaplacianDefectBoundStatement` (Ricci flow):
  `|∫ e W_σ(t₁) dg_{t₁}| ≤ Λ G₁ √(2 E_{[σ, t₁]})`, by Duhamel (`heatKernelDuhamelL1`), the
  evolution child, Cauchy–Schwarz and the Hessian energy (`ricciFlowHeatHessianEnergy`).
* `RicciFlowHeatVolumeRatePairStatement` (Ricci flow): `(∫ e V u_σ dg_t)² ≤ Λ² F₀² n ∫ |Ric|² dν_t`
  (`V = -R`, `R² ≤ n |Ric|²`, `|u_σ| ≤ F₀`, Jensen for the probability measure `ν_t`).

The parent: the first term contributes at most `(s' - s) Λ G₁ √(2E)`; the second, after
`|X| ≤ ½ (μ X² + μ⁻¹)` and integration in `σ` (translation of Lebesgue measure), at most
`μ Λ² F₀² n E / 2 + μ⁻¹ (s' - s) / 2` for every `μ > 0`, hence
`Λ F₀ √(n E) √(s' - s)` (`thm1550HHD_le_of_forall_pos`). No measurability in `σ` is needed:
the time integral is bounded through `norm_integral_le_lintegral_norm`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The quantities -/

section Quantities

variable [NeZero (Module.finrank ℝ E)] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]

/-- The translated pairing `Q(σ) = ∫ e · P_{σ, σ + τ} f dg_{σ + τ}`. -/
def rfhtdPair (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M)
    (e f : M → ℝ) (τ σ : ℝ) : ℝ :=
  ∫ x, e x * kernelEvolution g K σ f (σ + τ) x ∂sliceVolume g (σ + τ)

/-- The Laplacian defect `W_σ(t) = Δ_t (P_{σ, t} f) - P_{σ, t}(Δ_σ f)`; `W_σ(σ) = 0`. -/
def rfhtdLaplacianDefect (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M)
    (f : M → ℝ) (σ t : ℝ) (x : M) : ℝ :=
  sliceLaplacian g t (kernelEvolution g K σ f t) x -
    kernelEvolution g K σ (sliceLaplacian g σ f) t x

/-- The Laplacian part `∫ e W_σ(σ + τ) dg_{σ + τ}` of `Q'(σ)`. -/
def rfhtdLaplacianPair (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M)
    (e f : M → ℝ) (τ σ : ℝ) : ℝ :=
  ∫ x, e x * rfhtdLaplacianDefect g K f σ (σ + τ) x ∂sliceVolume g (σ + τ)

/-- The volume part `∫ e V u_σ dg_{σ + τ}` of `Q'(σ)`, `V = volumeRateWithin g a T`. -/
def rfhtdVolumePair (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M)
    (a T : ℝ) (e f : M → ℝ) (τ σ : ℝ) : ℝ :=
  ∫ x, e x * (volumeRateWithin g a T (σ + τ) x * kernelEvolution g K σ f (σ + τ) x)
    ∂sliceVolume g (σ + τ)

/-- The Ricci density `ρ(t) = ∫ |Ric|² dν_t`, `ν_t = K(p, T; ·, t) dg_t`. -/
def rfhtdRicciDensity (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M)
    (T : ℝ) (p : M) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (normSq0S (g t) x 2 (metricRicciAt (g t) x))
    ∂conjugateKernelMeasure g K T p t

/-- The Ricci energy `∫_{t₀}^{t₁} ∫ |Ric|² dν_t dt`. -/
def rfhtdRicciEnergy (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M)
    (T : ℝ) (p : M) (t₀ t₁ : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc t₀ t₁, rfhtdRicciDensity g K T p t

end Quantities

/-! ## The children -/

variable (E) in
/-- **Child (generic heat kernel): the integrated translation derivative.** For an evolving heat
kernel `K` on `[a, T]` of a locally smooth family `g` (no Ricci flow), continuous `e`, smooth
`f`, `a ≤ s ≤ s'`, `τ > 0`, `s' + τ < T`:
`Q(s') - Q(s) = ∫_s^{s'} (∫ e W_σ(σ + τ) dg_{σ + τ} + ∫ e V u_σ(σ + τ) dg_{σ + τ}) dσ`.

*Why true / route (300–400 lines).* For `σ ∈ [s, s']`, `t = σ + τ ∈ (a, T)`. In the start
slot, `∂_σ P_{σ, t} f = -P_{σ, t}(Δ_σ f)` (`kernelEvolution_moving_hasDerivAt` with the constant
family `f`; the `adjoint` field cancels the volume rate of `dg_σ`); in the end slot
`∂_t P_{σ, t} f = Δ_t P_{σ, t} f` (`solvesContinuousData`), and `∂_t dg_t = V dg_t` at interior
times (`volumeRateWithin_eq_half_traceTimeDerivMetric`). Both partials of
`Φ(q, t) = ∫ e P_{q, t} f dg_t` are continuous near the diagonal `t - q = τ > 0`
(`KernelSmoothOn`), so `Q = Φ(σ, σ + τ)` is `C¹` on `[s, s']` with `Q' = L + V`
(one-sided at `σ = a`), and FTC applies (`integral_eq_sub_of_hasDerivAt`).

*Refute note.* Vacuity: none (`e = 0`). Junk: `kernelEvolution` is the kernel integral since
`σ + τ ≠ σ`; `volumeRateWithin` is the genuine `½ tr ∂_t g` at the interior time `σ + τ`; the
Bochner integrals are of continuous functions on a compact manifold, and `L + V` is continuous
in `σ`, so neither side is a junk `0`. Signs: `∂_t dg = +V dg`, matching the `adjoint` field
`-ΔK - V K`. Check: `f ≡ 1` gives `u ≡ 1`, `W = 0`, and `Q(σ) = ∫ e dg_{σ + τ}` with
`Q' = ∫ e V dg`. Verdict: true; generic. -/
def HeatTranslationDerivativeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M) (a T : ℝ),
    MetricFamilyLocallySmoothOn g a T → IsEvolvingHeatKernel g a T K →
    ∀ (e f : M → ℝ) (s s' τ : ℝ), Continuous e → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    a ≤ s → s ≤ s' → 0 < τ → s' + τ < T →
    rfhtdPair g K e f τ s' - rfhtdPair g K e f τ s =
      ∫ σ in s..s', (rfhtdLaplacianPair g K e f τ σ + rfhtdVolumePair g K a T e f τ σ)

variable (E) in
/-- **Child (Ricci flow): the evolution of the Laplacian.** For a Ricci flow on `J ⊇ [t₀, t₁]`
and `y` smooth on the closed slab solving the heat equation inside, at interior times
`□ Δy = ∂_r (Δ_{g_r} y_r) - Δ_r Δ_r y_r = 2 ⟨Ric, ∇²y⟩`.

*Why true / route (80–150 lines).* `laplacian_leviCivita_hasDerivAt_of_ricci_deriv` with
`c = -2` (the Ricci-flow equation `IsRicciFlowOn`, through `metricDerivAt`) gives
`∂_r (Δ_r y_r) = Δ_r (∂_r y) + 2 ⟨Ric, ∇²y⟩`; the contracted Bianchi identity is already inside
that lemma. With `∂_r y = Δ_r y_r` (interior heat equation) this is the claim. The lemma needs
every slice smooth: extend `y` by `y ∘ projIcc`, which agrees with `y` near the interior time.

*Refute note.* Vacuity: none (`y` constant). Junk: `deriv` is a genuine derivative since
`r ↦ Δ_r y_r(x)` is smooth near the interior `r`. Sign: `∂_t g^{ij} = 2 R^{ij}`, so
`∂_t Δ = +2 Ric · ∇²` (Hamilton). Check: on a static flat torus both sides vanish.
Verdict: true. -/
def RicciFlowLaplacianEvolutionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (J : Set ℝ),
    RicciFlow.Geometry.Flow.IsRicciFlowOn g J →
    ∀ (y : ℝ → M → ℝ) (t₀ t₁ : ℝ), Icc t₀ t₁ ⊆ J → t₀ < t₁ →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry y) (Icc t₀ t₁ ×ˢ univ) →
    (∀ t ∈ Ioo t₀ t₁, ∀ x, HasDerivAt (fun s => y s x) (sliceLaplacian g t (y t) x) t) →
    ∀ r ∈ Ioo t₀ t₁, ∀ x,
      deriv (fun q => sliceLaplacian g q (y q) x) r -
          sliceLaplacian g r (sliceLaplacian g r (y r)) x =
        2 * inner0S (g r) x 2 (metricRicciAt (g r) x) (hessTensorAt (g r) (y r) x)

variable (E) in
/-- **Child (Ricci flow): the Laplacian defect is controlled by the Ricci energy.** For a Ricci
flow, smooth `f` with `|∇f|_{g_σ} ≤ G₁`, continuous `e` with `|e| ≤ Λ K(p, T; ·, t₁)`,
`a ≤ σ < t₁ < T`: `|∫ e W_σ(t₁) dg_{t₁}| ≤ Λ G₁ √(2 E_{[σ, t₁]})`.

*Why true / route (200–300 lines, as `ricciFlowHeatHessianDefect_of_children`).* `W_σ` is
smooth on `[σ, t₁] × M` (`smoothInitial` for `f` and `Δ_σ f`), `W_σ(σ) = 0`, and
`□ W_σ = 2 ⟨Ric, ∇²u_σ⟩` (the evolution child; `□ P(Δ_σ f) = 0`), so
`|□ W_σ| ≤ μ |Ric|² + μ⁻¹ |∇²u_σ|²`. Duhamel (`heatKernelDuhamelL1`) and the Hessian energy
(`ricciFlowHeatHessianEnergy`, `≤ ½ G₁²`) give `∫ |W_σ(t₁)| dν_{t₁} ≤ μ E + μ⁻¹ G₁² / 2`, hence
`≤ G₁ √(2E)` (`thm1550HHD_le_of_forall_pos`); then `|e| ≤ Λ K`.

*Refute note.* Vacuity: none. Junk: `E ≠ ⊤` is assumed, so `toReal` is faithful (and `E` is
finite anyway on a compact smooth flow). Signs: `0 ≤ Λ`, `0 ≤ G₁` assumed. Check: a static
Ricci-flat flow has `E = 0` and `W ≡ 0` (`Δ` commutes with the static heat semigroup).
Verdict: true. -/
def RicciFlowHeatLaplacianDefectBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (J : Set ℝ) (K : KernelFunction M) (a T : ℝ)
    (p : M), RicciFlow.Geometry.Flow.IsRicciFlowOn g J → Icc a T ⊆ J →
    IsEvolvingHeatKernel g a T K →
    ∀ (e f : M → ℝ) (Λ G₁ σ t₁ : ℝ), Continuous e → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    0 ≤ Λ → 0 ≤ G₁ → a ≤ σ → σ < t₁ → t₁ < T →
    (∀ x, |e x| ≤ Λ * K p T x t₁) →
    (∀ z, (g σ).inner z (gradientFun (g σ) f z) (gradientFun (g σ) f z) ≤ G₁ ^ 2) →
    rfhtdRicciEnergy g K T p σ t₁ ≠ ⊤ →
    |∫ x, e x * rfhtdLaplacianDefect g K f σ t₁ x ∂sliceVolume g t₁| ≤
      Λ * G₁ * Real.sqrt (2 * (rfhtdRicciEnergy g K T p σ t₁).toReal)

variable (E) in
/-- **Child (Ricci flow): the volume-rate pairing.** For a Ricci flow, continuous `f` with
`|f| ≤ F₀`, continuous `e` with `|e| ≤ Λ K(p, T; ·, t)`, `a ≤ σ < t < T`:
`(∫ e V u_σ(t) dg_t)² ≤ Λ² F₀² n ∫ |Ric|² dν_t`, `V = volumeRateWithin g a T`.

*Why true / route (120–200 lines).* At the interior time `t`, `V = ½ tr ∂_t g = -R`
(`volumeRateWithin_eq_half_traceTimeDerivMetric`, `traceTimeDerivMetric_eq_neg_two_scalar_of_
ricciFlow`), and `R² ≤ n |Ric|²` (`metricTracePair0SAt_sq_le_card_mul_normSq0S`).
`|u_σ| ≤ F₀` (`positive`, `mass`), so `|∫ e V u dg_t| ≤ Λ F₀ ∫ |R| dν_t` and, `ν_t` being a
probability measure (`isProbabilityMeasure_conjugate`), `(∫ |R| dν_t)² ≤ ∫ R² dν_t`.

*Refute note.* Vacuity: none. Junk: the left side is a Bochner integral of a continuous
function; the right side is in `ℝ≥0∞`, so no `toReal` junk; `σ < t` makes `kernelEvolution`
the kernel integral. Signs: squares on both sides; `F₀` enters squared. Check: a static
Ricci-flat flow gives `0 ≤ 0`; a shrinking round sphere has `R² = n |Ric|²`, equality in the
pointwise step. Verdict: true. -/
def RicciFlowHeatVolumeRatePairStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (J : Set ℝ) (K : KernelFunction M) (a T : ℝ)
    (p : M), RicciFlow.Geometry.Flow.IsRicciFlowOn g J → Icc a T ⊆ J →
    IsEvolvingHeatKernel g a T K →
    ∀ (e f : M → ℝ) (Λ F₀ σ t : ℝ), Continuous e → Continuous f → 0 ≤ Λ →
    a ≤ σ → σ < t → t < T →
    (∀ x, |e x| ≤ Λ * K p T x t) → (∀ z, |f z| ≤ F₀) →
    ENNReal.ofReal ((∫ x, e x * (volumeRateWithin g a T t x * kernelEvolution g K σ f t x)
        ∂sliceVolume g t) ^ 2) ≤
      ENNReal.ofReal (Λ ^ 2 * F₀ ^ 2 * (Module.finrank ℝ E : ℝ)) * rfhtdRicciDensity g K T p t

/-! ## Elementary facts -/

/-- `|X| ≤ ½ (μ X² + μ⁻¹)` for `μ > 0`. -/
theorem rfhtd_abs_le_half {X μ : ℝ} (hμ : 0 < μ) : |X| ≤ μ / 2 * X ^ 2 + μ⁻¹ / 2 := by
  have hμi : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ.ne'
  have h1 := sq_nonneg (μ * |X| - 1)
  have hX : X ^ 2 = |X| ^ 2 := (sq_abs X).symm
  have h2 : 0 ≤ μ * (μ / 2 * X ^ 2 + μ⁻¹ / 2 - |X|) := by
    have : μ * (μ / 2 * X ^ 2 + μ⁻¹ / 2 - |X|) = (μ * |X| - 1) ^ 2 / 2 := by
      rw [hX]
      linear_combination (1 / 2 : ℝ) * hμi
    rw [this]
    positivity
  have h3 := (mul_nonneg_iff_of_pos_left hμ).1 h2
  linarith

/-- The `σ`-translate of the Ricci density integrates to at most the Ricci energy. -/
theorem rfhtd_lintegral_translate_le (ρ : ℝ → ℝ≥0∞) {s s' τ : ℝ} (hτ : 0 ≤ τ) :
    ∫⁻ σ in Ioc s s', ρ (σ + τ) ≤ ∫⁻ t in Icc s (s' + τ), ρ t := by
  have h1 : ∫⁻ σ in Ioc s s', ρ (σ + τ) =
      ∫⁻ σ, (Ioc (s + τ) (s' + τ)).indicator ρ (σ + τ) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun σ => ?_
    by_cases hσ : σ ∈ Ioc s s'
    · have hσ' : σ + τ ∈ Ioc (s + τ) (s' + τ) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      rw [indicator_of_mem hσ, indicator_of_mem hσ']
    · have hσ' : σ + τ ∉ Ioc (s + τ) (s' + τ) := fun h =>
        hσ ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [indicator_of_notMem hσ, indicator_of_notMem hσ']
  rw [h1, lintegral_add_right_eq_self (μ := volume)
    (fun t => (Ioc (s + τ) (s' + τ)).indicator ρ t) τ, lintegral_indicator measurableSet_Ioc]
  exact lintegral_mono_set fun t ht => ⟨by linarith [ht.1], ht.2⟩

/-! ## The parent -/

/-- **`RicciFlowHeatTranslationDefectStatement` over its children.** -/
theorem ricciFlowHeatTranslationDefect_of_children
    (hA : HeatTranslationDerivativeStatement.{u} E)
    (hC : RicciFlowHeatLaplacianDefectBoundStatement.{u} E)
    (hD : RicciFlowHeatVolumeRatePairStatement.{u} E) :
    RicciFlowHeatTranslationDefectStatement.{u} E := by
  intro _ M _ _ _ _ _ g J K a T p hRF hJ hK e f Λ G₁ F₀ s s' τ he hf hΛ hG₁ has hss' hτ hs'T
    hdom hgrad hF0 hfin
  have hg : MetricFamilyLocallySmoothOn g a T := thm1550HHD_metricSmooth hRF hJ
  have hF₀ : 0 ≤ F₀ := (abs_nonneg _).trans (hF0 p)
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hEeq : (∫⁻ t in Icc s (s' + τ), ∫⁻ x,
      ENNReal.ofReal (normSq0S (g t) x 2 (metricRicciAt (g t) x))
      ∂conjugateKernelMeasure g K T p t) = rfhtdRicciEnergy g K T p s (s' + τ) := rfl
  rw [hEeq] at hfin ⊢
  set Ee := rfhtdRicciEnergy g K T p s (s' + τ) with hEe
  set Er := Ee.toReal with hEr
  have hEr0 : 0 ≤ Er := ENNReal.toReal_nonneg
  set c : ℝ := Λ ^ 2 * F₀ ^ 2 * n with hc
  have hc0 : 0 ≤ c := by positivity
  set A₁ : ℝ := Λ * G₁ * Real.sqrt (2 * Er) with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  -- step 1: the integrated derivative formula
  have hQ := hA M g K a T hg hK e f s s' τ he hf has hss' hτ hs'T
  change |rfhtdPair g K e f τ s' - rfhtdPair g K e f τ s| ≤ _
  rw [hQ, intervalIntegral.integral_of_le hss']
  -- step 2: the pointwise bound on the derivative
  have hpt : ∀ μ : ℝ, 0 < μ → ∀ σ ∈ Ioc s s',
      ENNReal.ofReal ‖rfhtdLaplacianPair g K e f τ σ + rfhtdVolumePair g K a T e f τ σ‖ ≤
        ENNReal.ofReal (A₁ + μ⁻¹ / 2) +
          ENNReal.ofReal (μ / 2) * (ENNReal.ofReal c * rfhtdRicciDensity g K T p (σ + τ)) := by
    intro μ hμ σ hσ
    have hσs : a ≤ σ := has.trans hσ.1.le
    have hσT : σ + τ < T := by linarith [hσ.2]
    have hσc : σ ∈ Icc s s' := Ioc_subset_Icc_self hσ
    -- the Laplacian part
    have hsub : rfhtdRicciEnergy g K T p σ (σ + τ) ≤ Ee := by
      change ∫⁻ t in Icc σ (σ + τ), rfhtdRicciDensity g K T p t ≤
        ∫⁻ t in Icc s (s' + τ), rfhtdRicciDensity g K T p t
      exact lintegral_mono_set (Icc_subset_Icc hσc.1 (by linarith [hσc.2]))
    have hfinσ : rfhtdRicciEnergy g K T p σ (σ + τ) ≠ ⊤ := ne_top_of_le_ne_top hfin hsub
    have hL : |rfhtdLaplacianPair g K e f τ σ| ≤ A₁ := by
      refine (hC M g J K a T p hRF hJ hK e f Λ G₁ σ (σ + τ) he hf hΛ hG₁ hσs
        (by linarith) hσT (hdom σ hσc) (hgrad σ hσc) hfinσ).trans ?_
      have hle : (rfhtdRicciEnergy g K T p σ (σ + τ)).toReal ≤ Er :=
        ENNReal.toReal_mono hfin hsub
      have := Real.sqrt_le_sqrt (by linarith : 2 * (rfhtdRicciEnergy g K T p σ (σ + τ)).toReal ≤
        2 * Er)
      exact mul_le_mul_of_nonneg_left this (mul_nonneg hΛ hG₁)
    -- the volume part
    have hV := hD M g J K a T p hRF hJ hK e f Λ F₀ σ (σ + τ) he hf.continuous hΛ hσs
      (by linarith) hσT (hdom σ hσc) hF0
    change ENNReal.ofReal (rfhtdVolumePair g K a T e f τ σ ^ 2) ≤
      ENNReal.ofReal c * rfhtdRicciDensity g K T p (σ + τ) at hV
    by_cases htop : ENNReal.ofReal c * rfhtdRicciDensity g K T p (σ + τ) = ⊤
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      simp only [add_top, le_top]
    · set r := (ENNReal.ofReal c * rfhtdRicciDensity g K T p (σ + τ)).toReal with hr
      have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
      have hofr : ENNReal.ofReal r = ENNReal.ofReal c * rfhtdRicciDensity g K T p (σ + τ) :=
        ENNReal.ofReal_toReal htop
      rw [← hofr] at hV ⊢
      have hV2 : rfhtdVolumePair g K a T e f τ σ ^ 2 ≤ r :=
        (ENNReal.ofReal_le_ofReal_iff hr0).1 hV
      have hVabs := rfhtd_abs_le_half (X := rfhtdVolumePair g K a T e f τ σ) hμ
      have hreal : ‖rfhtdLaplacianPair g K e f τ σ + rfhtdVolumePair g K a T e f τ σ‖ ≤
          A₁ + μ⁻¹ / 2 + μ / 2 * r := by
        rw [Real.norm_eq_abs]
        have := abs_add_le (rfhtdLaplacianPair g K e f τ σ) (rfhtdVolumePair g K a T e f τ σ)
        have : μ / 2 * rfhtdVolumePair g K a T e f τ σ ^ 2 ≤ μ / 2 * r :=
          mul_le_mul_of_nonneg_left hV2 (by positivity)
        linarith
      rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ μ / 2 by positivity),
        ← ENNReal.ofReal_add (show 0 ≤ A₁ + μ⁻¹ / 2 by positivity)
          (show 0 ≤ μ / 2 * r by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  -- step 3: integrate in `σ`
  have hds : 0 ≤ s' - s := sub_nonneg.2 hss'
  have hint : ∀ μ : ℝ, 0 < μ →
      ‖∫ σ in Ioc s s', (rfhtdLaplacianPair g K e f τ σ + rfhtdVolumePair g K a T e f τ σ)‖ ≤
        (A₁ + μ⁻¹ / 2) * (s' - s) + μ / 2 * (c * Er) := by
    intro μ hμ
    have hA0 : 0 ≤ A₁ + μ⁻¹ / 2 := by positivity
    have hμ2 : 0 ≤ μ / 2 := by positivity
    refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (mul_nonneg hA0 hds) (mul_nonneg hμ2 (mul_nonneg hc0 hEr0))) ?_)
    calc ∫⁻ σ in Ioc s s', ENNReal.ofReal
            ‖rfhtdLaplacianPair g K e f τ σ + rfhtdVolumePair g K a T e f τ σ‖
        ≤ ∫⁻ σ in Ioc s s', (ENNReal.ofReal (A₁ + μ⁻¹ / 2) +
            ENNReal.ofReal (μ / 2) * (ENNReal.ofReal c *
              rfhtdRicciDensity g K T p (σ + τ))) :=
          setLIntegral_mono' measurableSet_Ioc (hpt μ hμ)
      _ = ENNReal.ofReal (A₁ + μ⁻¹ / 2) * ENNReal.ofReal (s' - s) +
            ENNReal.ofReal (μ / 2) * (ENNReal.ofReal c *
              ∫⁻ σ in Ioc s s', rfhtdRicciDensity g K T p (σ + τ)) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (A₁ + μ⁻¹ / 2) * ENNReal.ofReal (s' - s) +
            ENNReal.ofReal (μ / 2) * (ENNReal.ofReal c * Ee) := by
          gcongr
          exact rfhtd_lintegral_translate_le _ hτ.le
      _ = ENNReal.ofReal ((A₁ + μ⁻¹ / 2) * (s' - s) + μ / 2 * (c * Er)) := by
          rw [ENNReal.ofReal_add (mul_nonneg hA0 hds) (mul_nonneg hμ2 (mul_nonneg hc0 hEr0)),
            ENNReal.ofReal_mul hA0, ENNReal.ofReal_mul hμ2, ENNReal.ofReal_mul hc0, hEr,
            ENNReal.ofReal_toReal hfin]
  -- step 4: optimize `μ`
  set X := ‖∫ σ in Ioc s s', (rfhtdLaplacianPair g K e f τ σ +
    rfhtdVolumePair g K a T e f τ σ)‖ with hX
  have hXμ : ∀ μ : ℝ, 0 < μ → X - A₁ * (s' - s) ≤ μ * (c * Er / 2) + μ⁻¹ * ((s' - s) / 2) := by
    intro μ hμ
    have h := hint μ hμ
    have e1 : (A₁ + μ⁻¹ / 2) * (s' - s) + μ / 2 * (c * Er) =
        A₁ * (s' - s) + (μ * (c * Er / 2) + μ⁻¹ * ((s' - s) / 2)) := by ring
    rw [e1] at h
    linarith
  have hopt := thm1550HHD_le_of_forall_pos (by positivity) (by positivity) hXμ
  set S := Real.sqrt (2 * n * Er) with hS
  have hS1 : Real.sqrt (2 * Er) ≤ S := Real.sqrt_le_sqrt (by nlinarith)
  have hS2 : 2 * Real.sqrt (c * Er / 2) * Real.sqrt ((s' - s) / 2) ≤
      Λ * F₀ * Real.sqrt (s' - s) * S := by
    have hl : 2 * Real.sqrt (c * Er / 2) * Real.sqrt ((s' - s) / 2) =
        Real.sqrt (c * Er * (s' - s)) := by
      rw [mul_assoc, ← Real.sqrt_mul (show 0 ≤ c * Er / 2 by positivity) ((s' - s) / 2)]
      have h4 : c * Er * (s' - s) = 2 ^ 2 * (c * Er / 2 * ((s' - s) / 2)) := by ring
      rw [h4, Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num),
        Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    have hr : Λ * F₀ * Real.sqrt (s' - s) * S =
        Real.sqrt ((Λ * F₀) ^ 2 * (s' - s) * (2 * n * Er)) := by
      rw [hS, Real.sqrt_mul' _ (show 0 ≤ 2 * n * Er by positivity), Real.sqrt_mul' _ hds,
        Real.sqrt_sq (mul_nonneg hΛ hF₀)]
    rw [hl, hr]
    refine Real.sqrt_le_sqrt ?_
    have : 0 ≤ Λ ^ 2 * F₀ ^ 2 * n * Er * (s' - s) := by positivity
    rw [hc]
    nlinarith
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hsq0 : 0 ≤ Real.sqrt (s' - s) := Real.sqrt_nonneg _
  have h1 : A₁ * (s' - s) ≤ Λ * G₁ * (s' - s) * S := by
    rw [hA₁]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS1 (mul_nonneg hΛ hG₁)) hds
    have e2 : Λ * G₁ * (s' - s) * S = Λ * G₁ * S * (s' - s) := by ring
    rw [e2]
    exact h
  have h2 : 0 ≤ Λ * G₁ * Real.sqrt (s' - s) * S := by positivity
  have h3 : 0 ≤ Λ * F₀ * (s' - s) * S := by positivity
  have hgoal : X ≤ Λ * (G₁ + F₀) * ((s' - s) + Real.sqrt (s' - s)) * S := by
    have e3 : Λ * (G₁ + F₀) * ((s' - s) + Real.sqrt (s' - s)) * S =
        Λ * G₁ * (s' - s) * S + Λ * G₁ * Real.sqrt (s' - s) * S + Λ * F₀ * (s' - s) * S +
          Λ * F₀ * Real.sqrt (s' - s) * S := by ring
    rw [e3]
    linarith
  rw [Real.norm_eq_abs] at hX
  rw [← hX]
  exact hgoal

end RicciFlow.Bamler.Structure
