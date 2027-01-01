/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560KernelTranslationChartProof
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-! # Theorem 15.60, the row translation asymptotics over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`,
TeX line 5453), proof, TeX lines 5470–5498.

The node `Thm1560RowTranslationAsymptoticStatement E` (`Thm1560KernelTranslationChartProof`)
asks, for `h` near `s₀`, that the row quantities
`Fₖ(h, p₁) = ∫ v(p) Kₖ(ψ^α_k c₁(p₁, h + τ), Tₖ + h + τ; ψ^β_k c₀(p, h), Tₖ + h) dg_{s₀}(p)`
(`τ = s₁ - s₀`, written `thm1560RowChartPair`) satisfy `Fₖ(h, p₁) - Fₖ(s₀, p₁) → 0`.

The paper's argument (TeX 5487–5498) bounds `∂_h u'' + ∂_t u''` only in `L¹(ν)`; it reaches a
point through the local smooth convergence of the heat flows. Here a point is reached instead by
testing also in the endpoint `q` (a test function `w` near `p₁`) and using the continuity of the
limit kernel. A frozen row heat flow then carries the Ricci-energy estimate. The split:

* `Thm1560RowPointwiseOfDoubleWeakStatement` (limit transfer): if the doubly tested row
  differences `∫ w(q) (Fₖ(h, q) - Fₖ(s₀, q)) dg_{s₁}(q)` tend to `0` for all `w` supported in a
  fixed open `O ∋ p₁` (with `h` near `s₀` uniformly in `w`), then `Fₖ(h, p₁) - Fₖ(s₀, p₁) → 0`;
* `RicciFlowHeatTranslationDefectStatement` (generic, TeX 5487–5496): on a compact Ricci flow,
  `Q(σ) = ∫ e · P_{σ, σ + τ} f dg_{σ + τ}`, with `|e| ≤ Λ K(p, T; ·, σ + τ)`, moves by at most a
  constant times the square root of the Ricci energy `∫∫ |Ric|² dν_{p,T}`;
* `Thm1560RowDoubleWeakTransplantStatement` (rows, `eq_uhpp_uh_K`, TeX 5476–5479): the doubly
  tested row differences are, up to `o(1)`, `Qₖ(h) - Qₖ(s₀)` for frozen transplants `eₖ` of
  `w dg_{s₁}` and `fₖ` of `v dg_{s₀}`, with `k`-uniform domination and `C¹` bounds.

Proved here, with no new hypothesis:

* `thm1560RowDoubleWeakTranslation_of_children`: the doubly tested statement
  `Thm1560RowDoubleWeakTranslationStatement E` from the generic estimate and the transplant
  (hypothesis (B) `Thm1560RicciEnergyVanishes` makes the Ricci energy tend to `0`);
* `thm1560RowTranslationAsymptotic_of_children`: the node from the transfer and the doubly
  tested statement;
* `thm1560RowTranslationAsymptotic_of_leaves`: the node from the three leaves.

Existence scan (2026-11-30): the repository has no row heat-flow transplant, no evolution
`□ Δu = 2 Ric · ∇²u` of the Laplacian of a heat flow under Ricci flow, and no Ricci-energy
Cauchy–Schwarz estimate for heat flows (`grep` for `transplant`, `Duhamel` under Ricci flow,
Laplacian time derivatives). The weighted Hessian (Bochner) identity exists generically
(`kernelHeatHessianEnergy`, `kernelHeatEnergy_sub_eq_integral_dissipation`).

Δ = 1 route: no level-2 premise, no fixed-time nullity, nothing downstream of Prop 16.1.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The row quantities -/

/-- The row chart-pair integral
`∫ v(p) K_X(mα c₁(q, h + τ), T + h + τ; mβ c₀(p, h), T + h) dμ(p)`, read in two regular
charts (the integrand of `Thm1560RowTranslationAsymptoticStatement` with endpoint `q`). -/
def thm1560RowChartPair {Y : ℝ} (X : LimitRow.{u} E Y) {I : Set ℝ} {F : MetricFlow.{u} I}
    (mα mβ : F.SpaceTime → X.M) (c₁ c₀ : F.RegularChart) (v : c₀.Carrier → ℝ)
    (μ : Measure c₀.Carrier) (h τ : ℝ) (q : c₁.Carrier) : ℝ :=
  ∫ p, v p * c₁.chartValue (fun x => c₀.chartValue (fun y =>
    X.K (mα x) (X.T + (x.time : ℝ)) (mβ y) (X.T + (y.time : ℝ))) h p) (h + τ) q ∂μ

/-- The frozen row quantity `Q_X(h) = ∫ e(x) (P_{T + h, T + h + τ} f)(x) dg_{T + h + τ}(x)`:
the heat flow of the fixed function `f` started at time `T + h`, tested at time `T + h + τ`
against the fixed function `e`. -/
def thm1560RowFrozenPair {Y : ℝ} (X : LimitRow.{u} E Y) (e f : X.M → ℝ) (h τ : ℝ) : ℝ :=
  ∫ x, e x * kernelEvolution X.S.base.metric X.K (X.T + h) f (X.T + h + τ) x
    ∂sliceVolume X.S.base.metric (X.T + h + τ)

/-! ## The generic leaf -/

variable (E) in
/-- **Leaf (generic): the time-translation defect of a heat flow is controlled by the Ricci
energy.** Source: proof of Theorem 15.60, TeX lines 5481–5496 (`□ ∂_h u'' = 0`,
`□ ∂_t u'' = 2 Ric · ∇²u''`, and the displayed three-line estimate).

Let `g` be a Ricci flow on a compact manifold `M` over `J ⊇ [a, T]`, `K` its heat kernel on
`[a, T]`, `p ∈ M`, `ν_t = K(p, T; ·, t) dg_t`. For a smooth `f`, a continuous `e` with
`|e| ≤ Λ K(p, T; ·, σ + τ)` for `σ ∈ [s, s']`, `|∇f|_{g_σ} ≤ G₁` there, `|f| ≤ F₀`,
`a ≤ s ≤ s'`, `τ > 0`, `s' + τ < T`, the quantity `Q(σ) = ∫ e · P_{σ, σ + τ} f dg_{σ + τ}`
satisfies `|Q(s') - Q(s)| ≤ Λ (G₁ + F₀) ((s' - s) + √(s' - s)) √(2 n E)`, where
`E = ∫_s^{s' + τ} ∫ |Ric|² dν_t dt` and `n = dim M`.

*Route (≈ 3 × 300 lines, split as below).* With `u_σ = P_{σ, ·} f`:
`∂_σ u_σ = -P_{σ, ·}(Δ f)` (the `adjoint` field: `∂_σ K = -Δ K + R K` cancels the volume rate)
and `∂_t u_σ = Δ u_σ`, so `Q'(σ) = ∫ e w_σ dg_t - ∫ e u_σ R dg_t` at `t = σ + τ`, with
`w_σ = Δ u_σ - P_{σ, ·}(Δ f)`, `w_σ(·, σ) = 0`.
(i) Generic differential geometry: `□ (Δ u) = 2 ⟨Ric, ∇² u⟩` for a heat flow under Ricci flow
(`∂_t Δ_{g(t)} = 2 Ric · ∇²` by `laplacian_parameter_mvfderiv` and the contracted Bianchi
identity). (ii) Duhamel and reproduction (`composition`):
`∫ |w_σ(·, t)| dν_t ≤ ∫_σ^t ∫ 2 |Ric| |∇²u| dν dr`; Cauchy–Schwarz and the Bochner identity
`∫_σ^t ∫ |∇²u|² dν = ½ (∫ |∇f|² dν_σ - ∫ |∇u_t|² dν_t)`
(`kernelHeatEnergy_sub_eq_integral_dissipation`, `kernelHeatDissipation_weighted_components`)
give `≤ √(2E) G₁`. (iii) `|∫ e u R dg_t| ≤ Λ F₀ ∫ |R| dν_t ≤ Λ F₀ √n (∫ |Ric|² dν_t)^{1/2}`
(`mass`, `R² ≤ n |Ric|²`), and integration in `σ` (Cauchy–Schwarz in `σ` for the second term).

*Refute pass.* Vacuity: none (all data exist, e.g. `e = 0`). Junk: `kernelEvolution` is the
kernel integral since `σ + τ ≠ σ`; the composition law needs `t < T`, hence `s' + τ < T`
strict. If `E = ∞` the hypothesis `≠ ⊤` excludes the junk `toReal = 0`. Signs: `0 ≤ Λ`,
`0 ≤ G₁` are assumed and `F₀ ≥ 0` is forced when `M ≠ ∅` (`M = ∅` gives `Q = 0`). The constant
uses `√(2n)` with `n ≥ 1`, which dominates both `√2` and `√n`. Verdict: true; generic. -/
def RicciFlowHeatTranslationDefectStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (J : Set ℝ) (K : KernelFunction M) (a T : ℝ)
    (p : M), RicciFlow.Geometry.Flow.IsRicciFlowOn g J → Icc a T ⊆ J →
    IsEvolvingHeatKernel g a T K →
    ∀ (e f : M → ℝ) (Λ G₁ F₀ s s' τ : ℝ), Continuous e → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    0 ≤ Λ → 0 ≤ G₁ → a ≤ s → s ≤ s' → 0 < τ → s' + τ < T →
    (∀ σ ∈ Icc s s', ∀ x, |e x| ≤ Λ * K p T x (σ + τ)) →
    (∀ σ ∈ Icc s s', ∀ z, (g σ).inner z (gradientFun (g σ) f z) (gradientFun (g σ) f z) ≤
      G₁ ^ 2) →
    (∀ z, |f z| ≤ F₀) →
    (∫⁻ t in Icc s (s' + τ), ∫⁻ x, ENNReal.ofReal (normSq0S (g t) x 2 (metricRicciAt (g t) x))
      ∂conjugateKernelMeasure g K T p t) ≠ ⊤ →
    |(∫ x, e x * kernelEvolution g K s' f (s' + τ) x ∂sliceVolume g (s' + τ)) -
        ∫ x, e x * kernelEvolution g K s f (s + τ) x ∂sliceVolume g (s + τ)| ≤
      Λ * (G₁ + F₀) * ((s' - s) + Real.sqrt (s' - s)) *
        Real.sqrt (2 * (Module.finrank ℝ E : ℝ) *
          (∫⁻ t in Icc s (s' + τ), ∫⁻ x,
            ENNReal.ofReal (normSq0S (g t) x 2 (metricRicciAt (g t) x))
            ∂conjugateKernelMeasure g K T p t).toReal)

/-! ## The row leaves -/

variable (E) in
/-- **Leaf (rows): the doubly tested row quantities are frozen heat flows up to `o(1)`.**
Source: proof of Theorem 15.60, TeX lines 5470–5479 (`u''ⁱ_h` with
`∂_t u'' (·, h) + ∂_h u'' (·, h) = 0`, i.e. fixed initial data, and `eq_uhpp_uh_K`). Same binders
as `Thm1560RowTranslationAsymptoticStatement`.

There are an open `O ∋ p₁` and `δ > 0` with `s₁ + δ < 0` such that for every smooth `w`
compactly supported in `O` there are constants `Λ, G₁, F₀ ≥ 0` and functions `eₖ, fₖ` on the
rows with, for large `k`: `eₖ` continuous, `fₖ` smooth, `[Tₖ + s₀ - δ, ·]` inside the kernel
window, `|eₖ| ≤ Λ Kₖ(pₖ, Tₖ; ·, Tₖ + σ + τ)` and `|∇fₖ|_{g_k(Tₖ + σ)} ≤ G₁` for
`σ ∈ [s₀ - δ, s₀ + δ]`, `|fₖ| ≤ F₀`; and for every `h ∈ (s₀ - δ, s₀ + δ)`,
`∫ w(q)(Fₖ(h, q) - Fₖ(s₀, q)) dg_{s₁}(q) - (Qₖ(h) - Qₖ(s₀)) → 0`, `Qₖ = thm1560RowFrozenPair`.

*Why true.* Take `O` relatively compact with `c₁(cl O, s₁) ⊆ W_α`, and `δ` so small that
`c₁(cl O, σ + τ) ⊆ W_α`, `c₀(supp v, σ) ⊆ W_β` for `|σ - s₀| ≤ δ` (tube lemma) and `δ ≤ η`
from `density_lower` on `c₁(cl O, s₁)`. For large `k` the slices `ψ^α_k c₁(·, s₁)`,
`ψ^β_k c₀(·, s₀)` are smooth (`eventually_slice_smooth`), injective (`eventually_injOn`) and
immersions (`slice_metric`), so open embeddings; `eₖ`, `fₖ` are the densities of the
pushforwards of `w dg_{s₁}`, `v dg_{s₀}` against `g_k(Tₖ + s₁)`, `g_k(Tₖ + s₀)`, extended by `0`.
Domination: `|eₖ| ≤ 2 sup |w|` and `Kₖ(pₖ, Tₖ; ψx, Tₖ + s₁ + σ') ≥ c` for `|σ'| ≤ η`
(`density_lower`); `G₁`, `F₀` from the `C¹` convergence of the pulled-back metrics. The
approximation: by Fubini, `∫ w Fₖ(h, ·)` pairs `Kₖ(·, Tₖ + h + τ; ·, Tₖ + h)` with the moving
pushforward densities `eₖ,ₕ`, `fₖ,ₕ` (of `w dg_{s₁}`, `v dg_{s₀}` through `ψ c(·, h + τ)`,
`ψ c(·, h)`, against `g_k` at the current times). Since `Ric = 0` on `ℛ_{(a,0)}` (hypothesis
`Thm1560RicciFlatOn`), the chart metrics are constant near `s₀`, `s₁`, and by `joint_metric`,
`time_vector` (`ψ_* ∂_t - ∂_t → 0`) the moving densities converge uniformly to the frozen ones;
then `mass` (`∫ K dg = 1`) and positivity give
`|∫∫ K (eₖ,ₕ fₖ,ₕ - eₖ fₖ)| ≤ sup |eₖ,ₕ - eₖ| sup |fₖ,ₕ| vol + ‖eₖ‖₁ sup |fₖ,ₕ - fₖ| → 0`.
No kernel regularity is needed.

*Size and split (≈ 900 lines, three jobs).* (a) Generic transplant: for an open embedding of an
`n`-manifold with a smooth density into an `n`-manifold, the pushforward of `w dμ` has a
continuous (smooth if `w` is) density against `dg`, supported in the image, with the Jacobian
formula (≈ 300). (b) Row convergence of the transplant densities and Jacobians, uniformly in
`σ` near `s₀`, `s₁`, from `slice_metric`, `joint_metric`, `time_vector`, `hflat` (≈ 350).
(c) Domination by `density_lower`, the kernel-window inclusion from `hlt`, and the
Fubini/`mass` assembly (≈ 250).

*Refute pass.* Vacuity: none (all hypotheses are satisfied by the slab limits of the
Theorem 15.60 setting). Junk off `ℛ`: every chart point used lies in `W_α`, `W_β ⊆ ℛ*`; chart
values are read at times in `c.times` for `h` near `s₀`; integrals are of compactly supported
continuous functions for large `k`. Quantifier order: `O`, `δ` before `w` (so the `h`-window is
uniform in `w`); `Λ, G₁, F₀` before `k` (the floors `density_lower` are chosen before `k`);
`h` fixed before `k → ∞` (no uniformity in `h` is claimed). The domination is at the frozen
point `ψ^α_k c₁(q, s₁)` and shifted time, exactly the shape of `density_lower`. Uses the
binder `Thm1560RicciFlatOn` of the node (no new premise). Verdict: true; not generic (part (a)
is). -/
def Thm1560RowDoubleWeakTransplantStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ),
      StrictMono κ → ∀ A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hZ.2.1 κ,
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) → ∀ α β : A.ι,
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
        (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → ∀ p₁ : c₁.Carrier,
        c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩) ∈ A.dom α →
        ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          tsupport v ⊆ {p | c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩) ∈ A.dom β} →
          ∃ O : Set c₁.Carrier, IsOpen O ∧ p₁ ∈ O ∧ ∃ δ : ℝ, 0 < δ ∧ s₁ + δ < 0 ∧
          ∀ w : c₁.Carrier → ℝ, ContMDiff (𝓡 c₁.dim) 𝓘(ℝ, ℝ) ∞ w → HasCompactSupport w →
            tsupport w ⊆ O → ∃ Λ G₁ F₀ : ℝ, 0 ≤ Λ ∧ 0 ≤ G₁ ∧ 0 ≤ F₀ ∧
            ∃ e f : ∀ k, (Z (φ (κ k))).M → ℝ,
              (∀ᶠ k in atTop, Continuous (e k) ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f k) ∧
                splittingStart (Z (φ (κ k))).T (Z (φ (κ k))).tolerance 1 ≤
                  (Z (φ (κ k))).T + (s₀ - δ) ∧
                (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ x, |e k x| ≤
                  Λ * (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T x
                    ((Z (φ (κ k))).T + σ + (s₁ - s₀))) ∧
                (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ z,
                  ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ)).inner z
                    (gradientFun ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ)) (f k) z)
                    (gradientFun ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ)) (f k) z)
                    ≤ G₁ ^ 2) ∧
                ∀ z, |f k z| ≤ F₀) ∧
              ∀ h ∈ Ioo (s₀ - δ) (s₀ + δ), Tendsto (fun k =>
                (∫ q, w q * (thm1560RowChartPair (Z (φ (κ k))) (A.map α k) (A.map β k) c₁ c₀
                    v (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) h
                    (s₁ - s₀) q -
                  thm1560RowChartPair (Z (φ (κ k))) (A.map α k) (A.map β k) c₁ c₀
                    v (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) s₀
                    (s₁ - s₀) q)
                  ∂riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)) -
                (thm1560RowFrozenPair (Z (φ (κ k))) (e k) (f k) h (s₁ - s₀) -
                  thm1560RowFrozenPair (Z (φ (κ k))) (e k) (f k) s₀ (s₁ - s₀))) atTop (𝓝 0)

variable (E) in
/-- **Intermediate (proved below from the two leaves above): the doubly tested row translation
asymptotics.** Same binders as `Thm1560RowTranslationAsymptoticStatement`. There is an open
`O ∋ p₁` such that for `h` near `s₀`, uniformly in the test function `w` (smooth, compactly
supported in `O`), `∫ w(q) (Fₖ(h, q) - Fₖ(s₀, q)) dg_{s₁}(q) → 0`.

*Refute pass.* The `h`-window is chosen before `w`; this is what the pointwise transfer needs
(a window shrinking with `w` would give nothing at a fixed `h ≠ s₀`). True by the leaves. -/
def Thm1560RowDoubleWeakTranslationStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ),
      StrictMono κ → ∀ A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hZ.2.1 κ,
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) → ∀ α β : A.ι,
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
        (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → ∀ p₁ : c₁.Carrier,
        c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩) ∈ A.dom α →
        ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          tsupport v ⊆ {p | c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩) ∈ A.dom β} →
          ∃ O : Set c₁.Carrier, IsOpen O ∧ p₁ ∈ O ∧ ∀ᶠ h in 𝓝 s₀,
          ∀ w : c₁.Carrier → ℝ, ContMDiff (𝓡 c₁.dim) 𝓘(ℝ, ℝ) ∞ w → HasCompactSupport w →
            tsupport w ⊆ O → Tendsto (fun k =>
              ∫ q, w q * (thm1560RowChartPair (Z (φ (κ k))) (A.map α k) (A.map β k) c₁ c₀
                  v (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) h
                  (s₁ - s₀) q -
                thm1560RowChartPair (Z (φ (κ k))) (A.map α k) (A.map β k) c₁ c₀
                  v (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) s₀
                  (s₁ - s₀) q)
                ∂riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)) atTop (𝓝 0)

variable (E) in
/-- **Leaf (limit transfer): from doubly tested to pointwise.** Same binders as
`Thm1560RowTranslationAsymptoticStatement`. If for some open `O ∋ p₁`, for `h` near `s₀`
uniformly in `w`, the doubly tested row differences tend to `0`, then
`Fₖ(h, p₁) - Fₖ(s₀, p₁) → 0` for `h` near `s₀`.

*Route (≈ 300 lines).* Fix an admissible `h` near `s₀` in the hypothesis window, and let
`O' = O ∩ {q | c₁(q, h + τ) ∈ W_α} ∩ {q | c₁(q, s₁) ∈ W_α}` (open, `p₁ ∈ O'` for `h` near `s₀`
by `regularChart_eventually_forall_toSpaceTime_mem`). (1) As in `tendsto_rowChartPairIntegral`,
`kernel_pairs` on the compact `{(c₁(q, h + τ), c₀(p, h)) : q ∈ supp w, p ∈ supp v}` gives
`Fₖ(h, ·) → F(h, ·)` uniformly on `supp w`, so `∫ w (F(h, ·) - F(s₀, ·)) dg_{s₁} = 0` for all
`w` supported in `O'`. (2) `q ↦ F(h, q) - F(s₀, q)` is continuous on `O'`
(`contMDiffOn_regularPartHeatKernel_chartProd`, compact `supp v`). (3) Mathlib's
`IsOpen.ae_eq_zero_of_integral_contMDiff_smul_eq_zero` and the open-positivity of the Riemannian
volume make it vanish on `O'`, in particular `F(h, p₁) = F(s₀, p₁)`. (4)
`tendsto_rowChartPairIntegral` at `h` and `s₀` gives the conclusion.

*Refute pass.* Vacuity: the hypothesis is the conclusion of the proved intermediate, so the
leaf is used non-vacuously. Junk: the hypothesis is only used for `w` supported in `O'`, where
all chart points lie in `W_α`, `W_β` and chart times are interior; off `O'` nothing is claimed.
Quantifier order: the hypothesis window in `h` is uniform in `w`, which step (3) needs, since `w`
ranges over bumps concentrating at `p₁`. Uniformity in `k` is not needed (each `w` separately).
Verdict: true; not generic (steps (2)–(3) are a generic fundamental lemma). -/
def Thm1560RowPointwiseOfDoubleWeakStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ),
      StrictMono κ → ∀ A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hZ.2.1 κ,
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) → ∀ α β : A.ι,
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
        (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → ∀ p₁ : c₁.Carrier,
        c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩) ∈ A.dom α →
        ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          tsupport v ⊆ {p | c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩) ∈ A.dom β} →
          (∃ O : Set c₁.Carrier, IsOpen O ∧ p₁ ∈ O ∧ ∀ᶠ h in 𝓝 s₀,
            ∀ w : c₁.Carrier → ℝ, ContMDiff (𝓡 c₁.dim) 𝓘(ℝ, ℝ) ∞ w → HasCompactSupport w →
              tsupport w ⊆ O → Tendsto (fun k =>
                ∫ q, w q * (thm1560RowChartPair (Z (φ (κ k))) (A.map α k) (A.map β k) c₁ c₀
                    v (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) h
                    (s₁ - s₀) q -
                  thm1560RowChartPair (Z (φ (κ k))) (A.map α k) (A.map β k) c₁ c₀
                    v (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) s₀
                    (s₁ - s₀) q)
                  ∂riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)) atTop
                (𝓝 0)) →
          ∀ᶠ h in 𝓝 s₀, Tendsto (fun k =>
            thm1560RowChartPair (Z (φ (κ k))) (A.map α k) (A.map β k) c₁ c₀ v
                (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) h (s₁ - s₀) p₁ -
              thm1560RowChartPair (Z (φ (κ k))) (A.map α k) (A.map β k) c₁ c₀ v
                (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) s₀ (s₁ - s₀)
                p₁) atTop (𝓝 0)

/-! ## The assemblies -/

/-- **The doubly tested translation asymptotics from the generic estimate and the transplant.**
For `h` in the transplant window, the doubly tested difference is `o(1)` plus
`Qₖ(h) - Qₖ(s₀)`, and the generic estimate bounds the latter by a constant (independent of `k`)
times the square root of the Ricci energy of row `φ(κ k)` on `[s₀ - δ, s₁ + δ]`, which tends to
`0` by hypothesis (B). -/
theorem thm1560RowDoubleWeakTranslation_of_children
    (hG : RicciFlowHeatTranslationDefectStatement.{u} E)
    (hRt : Thm1560RowDoubleWeakTransplantStatement.{u} E) :
    Thm1560RowDoubleWeakTranslationStatement.{u} E := by
  intro _ Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h₁ h₀
    h01 p₁ hx₁ v hv hvc hvU
  obtain ⟨O, hO, hpO, δ, hδ, hδ1, hw⟩ := hRt Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ
    hκ A hflat α β c₁ c₀ s₁ s₀ h₁ h₀ h01 p₁ hx₁ v hv hvc hvU
  refine ⟨O, hO, hpO, ?_⟩
  filter_upwards [Ioo_mem_nhds (by linarith : s₀ - δ < s₀) (by linarith : s₀ < s₀ + δ)]
    with h hh
  intro w hws hwc hwO
  obtain ⟨Λ, G₁, F₀, hΛ, hG₁, hF₀, e, f, hev, htend⟩ := hw w hws hwc hwO
  -- the Ricci energy of the rows on `[s₀ - δ, s₁ + δ]`
  set En : ℕ → ℝ≥0∞ := fun k => thm1560RicciEnergyOn (Z (φ (κ k))) (s₀ - δ) (s₁ + δ)
  have hE : Tendsto En atTop (𝓝 0) :=
    (hB (s₀ - δ) (s₁ + δ) hδ1).comp (hZ.1.comp hκ).tendsto_atTop
  have hEr : Tendsto (fun k => (En k).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE
    rw [ENNReal.toReal_zero] at h
    exact h
  have hEfin : ∀ᶠ k in atTop, En k < ⊤ := hE.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  set c : ℝ := Λ * (G₁ + F₀) * (2 * δ + Real.sqrt (2 * δ)) *
    Real.sqrt (2 * (Module.finrank ℝ E : ℝ)) with hc
  have hA : 0 ≤ Λ * (G₁ + F₀) := mul_nonneg hΛ (add_nonneg hG₁ hF₀)
  have h2n : (0 : ℝ) ≤ 2 * (Module.finrank ℝ E : ℝ) := by positivity
  -- the frozen quantities move by at most `c √(E_k)`
  have hbound : ∀ᶠ k in atTop,
      |thm1560RowFrozenPair (Z (φ (κ k))) (e k) (f k) h (s₁ - s₀) -
        thm1560RowFrozenPair (Z (φ (κ k))) (e k) (f k) s₀ (s₁ - s₀)| ≤
        c * Real.sqrt (En k).toReal := by
    filter_upwards [hev, hEfin] with k ⟨hec, hfs, hstart, hdom, hgrad, hfb⟩ hfin
    set X := Z (φ (κ k))
    -- the generic estimate between `s = X.T + min` and `s' = X.T + max`
    have key : ∀ x y : ℝ, x ≤ y → x ∈ Ioo (s₀ - δ) (s₀ + δ) → y ∈ Ioo (s₀ - δ) (s₀ + δ) →
        |thm1560RowFrozenPair X (e k) (f k) y (s₁ - s₀) -
          thm1560RowFrozenPair X (e k) (f k) x (s₁ - s₀)| ≤
          c * Real.sqrt (En k).toReal := by
      intro x y hxy hx hy
      set EG : ℝ≥0∞ := ∫⁻ t in Icc (X.T + x) (X.T + y + (s₁ - s₀)), ∫⁻ z,
        ENNReal.ofReal (normSq0S (X.S.base.metric t) z 2 (metricRicciAt (X.S.base.metric t) z))
          ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p t
      have hEGle : EG ≤ En k := by
        change EG ≤ thm1560RicciEnergyOn X (s₀ - δ) (s₁ + δ)
        unfold thm1560RicciEnergyOn
        exact lintegral_mono_set (Icc_subset_Icc (by linarith [hx.1]) (by linarith [hy.2]))
      have hEGfin : EG ≠ ⊤ := (lt_of_le_of_lt hEGle hfin).ne
      have hstep := hG X.M X.S.base.metric X.D.carrier X.K
        (splittingStart X.T X.tolerance 1) X.T X.p X.flow X.window X.heatKernel (e k) (f k)
        Λ G₁ F₀ (X.T + x) (X.T + y) (s₁ - s₀) hec hfs hΛ hG₁ (by linarith [hx.1])
        (by linarith) (by linarith) (by linarith [hy.2])
        (fun σ hσ z => by
          have := hdom (σ - X.T) ⟨by linarith [hσ.1, hx.1], by linarith [hσ.2, hy.2]⟩ z
          rwa [show X.T + (σ - X.T) + (s₁ - s₀) = σ + (s₁ - s₀) by ring] at this)
        (fun σ hσ z => by
          have := hgrad (σ - X.T) ⟨by linarith [hσ.1, hx.1], by linarith [hσ.2, hy.2]⟩ z
          rwa [show X.T + (σ - X.T) = σ by ring] at this)
        hfb hEGfin
      have hyx : X.T + y - (X.T + x) ≤ 2 * δ := by linarith [hx.1, hy.2]
      have h1 : (X.T + y - (X.T + x)) + Real.sqrt (X.T + y - (X.T + x)) ≤
          2 * δ + Real.sqrt (2 * δ) :=
        add_le_add hyx (Real.sqrt_le_sqrt hyx)
      have h2 : Real.sqrt (2 * (Module.finrank ℝ E : ℝ) * EG.toReal) ≤
          Real.sqrt (2 * (Module.finrank ℝ E : ℝ) * (En k).toReal) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
          (ENNReal.toReal_mono hfin.ne hEGle) h2n)
      refine hstep.trans ?_
      calc Λ * (G₁ + F₀) * ((X.T + y - (X.T + x)) + Real.sqrt (X.T + y - (X.T + x))) *
            Real.sqrt (2 * (Module.finrank ℝ E : ℝ) * EG.toReal)
          ≤ Λ * (G₁ + F₀) * (2 * δ + Real.sqrt (2 * δ)) *
              Real.sqrt (2 * (Module.finrank ℝ E : ℝ) * (En k).toReal) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hA) h2 (Real.sqrt_nonneg _)
              (mul_nonneg hA (by positivity))
        _ = c * Real.sqrt (En k).toReal := by
            rw [hc, Real.sqrt_mul h2n]
            ring
    have hs₀ : s₀ ∈ Ioo (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
    rcases le_total h s₀ with hle | hle
    · rw [abs_sub_comm]
      exact key h s₀ hle hh hs₀
    · exact key s₀ h hle hs₀ hh
  have hlim0 : Tendsto (fun k => c * Real.sqrt (En k).toReal) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hEr
    simpa using this.const_mul c
  have hQ : Tendsto (fun k =>
      thm1560RowFrozenPair (Z (φ (κ k))) (e k) (f k) h (s₁ - s₀) -
        thm1560RowFrozenPair (Z (φ (κ k))) (e k) (f k) s₀ (s₁ - s₀)) atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hbound) hlim0
  have hsum := (htend h hh).add hQ
  simp only [sub_add_cancel, add_zero] at hsum
  exact hsum

/-- **`Thm1560RowTranslationAsymptoticStatement` from the pointwise transfer and the doubly
tested statement.** -/
theorem thm1560RowTranslationAsymptotic_of_children
    (hpt : Thm1560RowPointwiseOfDoubleWeakStatement.{u} E)
    (hdw : Thm1560RowDoubleWeakTranslationStatement.{u} E) :
    Thm1560RowTranslationAsymptoticStatement.{u} E := by
  intro _ Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h₁ h₀
    h01 p₁ hx₁ v hv hvc hvU
  exact hpt Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h₁ h₀
    h01 p₁ hx₁ v hv hvc hvU (hdw Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α
      β c₁ c₀ s₁ s₀ h₁ h₀ h01 p₁ hx₁ v hv hvc hvU)

/-- **`Thm1560RowTranslationAsymptoticStatement` over its three leaves**: the pointwise transfer,
the generic Ricci-energy estimate and the row transplant. -/
theorem thm1560RowTranslationAsymptotic_of_leaves
    (hpt : Thm1560RowPointwiseOfDoubleWeakStatement.{u} E)
    (hG : RicciFlowHeatTranslationDefectStatement.{u} E)
    (hRt : Thm1560RowDoubleWeakTransplantStatement.{u} E) :
    Thm1560RowTranslationAsymptoticStatement.{u} E :=
  thm1560RowTranslationAsymptotic_of_children hpt
    (thm1560RowDoubleWeakTranslation_of_children hG hRt)

end RicciFlow.Bamler.Structure
