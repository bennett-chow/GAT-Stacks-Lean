/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528HeatDifferenceSplit
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimates
import RicciFlow.Bamler.MetricFlow.SmoothConvergence

/-! # Theorem 15.28(c) at `Δ ≥ 4`: the Claim (A-claim), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.28(c), l.5019–5078.
The node is `Thm1528HeatDifferenceClaimStatement` (`Thm1528HeatDifferenceSplit.lean`).

## Interface: test functions with small gradient excess

`IsThm1528TestFunction R … t v L ε` says that `v : X_t → ℝ` vanishes off `ℛ_t`, is on `ℛ_t` a
function `w` that is smooth on the slice `ℛ_t` with support in a compact subset of `ℛ_t`, and
`|∇w| ≤ L` off a slice-open set `E`, `|∇w| ≤ max L G` on `E`, with `G |E|_{g_t} ≤ L ε`. Hence
`∫_{ℛ_t} (|∇(w / L)| - 1)₊ dg_t ≤ ε`: this is the class of `u_r = u η_r` in (l.5031).

## Route (source)

* **Approximation** `Thm1528SmoothLipschitzApproxStatement` (l.5023–5027): smooth
  `L_k`-Lipschitz `u_k → f` on `ℛ_t` with `d_t`-bounded support, `L_k → 1`, `|u_k| ≤ K + 1`.
* **(i) Cutoffs** `Thm1528CutoffFamilyStatement` (Lemma 15.27(b) and l.5029–5031): one family
  `η_m` (`η_{r_m}`, `r_m → 0`), `η_m → 1` kernel-a.e. on `ℛ_t`, and for every such `u` and
  `ε > 0`, eventually `u η_m` is an `(L, ε)`-test function
  (`G = L + B C₀ / r`, `|{0 < r̃ < 3r} ∩ P*|_{g_t} ≤ C r^{Δ-2-1/2}`, so `G |E| ≤ C r^{1/2}`).
* **(ii)–(iv) Transfer** `Thm1528ClaimTestTransferStatement` (l.5034–5078): for almost every
  `σ ∈ (t, 0)` (time-wise convergence) and `y', y'' ∈ X_σ` there is `D` with
  `∫ w dν_{y';t} - ∫ w dν_{y'';t} ≤ L (1 + D ε) d_σ(y', y'')` for every `(L, ε)`-test function.
* **Glue (proved here):** `v_k := u_k η_{m_k}` with `ε_k = 1/(k+1)`, `m_k ≥ k`;
  `c_k := L_k (1 + D ε_k) → 1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving DifferentialGeometry.PDE.RicciFlow
open MeasureTheory.ProbabilityMeasure ProbabilityTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Smooth on the time-`t` slice with `|∇w|_{g_t} ≤ G`.** In every atlas chart `φ` defined at
time `t`, `y ↦ w(φ(y, t))` is smooth and its gradient norm (`funDerivNorm … 1`) at `y` is at most
`G(φ(y, t))`. -/
def IsSliceSmoothWithGradientBound {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlowSpacetime I 𝓜) (t : ℝ) (w : 𝓜 → ℝ) (G : 𝓜 → ℝ) : Prop :=
  ∀ φ ∈ 𝓢.atlas, ∀ ht : t ∈ φ.times,
    ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ (fun y => w (φ (y, ⟨t, ht⟩))) ∧
    ∀ y, _root_.Bamler.StdParabolic.funDerivNorm (φ.metric t) 1
      (fun y => w (φ (y, ⟨t, ht⟩))) y ≤ G (φ (y, ⟨t, ht⟩))

/-- **`(L, ε)`-test function on `X_t`** (the class of `u_r = u η_r`, l.5029–5031): `v` is
measurable on `X_t`, vanishes off `ℛ_t`, equals `w` on `ℛ_t`; `w` is supported (on the slice) in
a compact `Kc ⊆ ℛ_t`, smooth on the slice with `|∇w| ≤ max L (G 1_E)`, where `E` is open in the
slice, has finite volume, and `G |E|_{g_t} ≤ L ε`. Then `∫_{ℛ_t} (|∇(w/L)| - 1)₊ dg_t ≤ ε`
(for `0 < L`). -/
def IsThm1528TestFunction (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hI : R.times.OrdConnected)
    (hIn : R.times.Nontrivial)
    (hc : ∀ ψ χ : R.flow.RegularChart, ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
    (t : R.times) (v : R.flow.Slice t → ℝ) (L ε : ℝ) : Prop :=
  Measurable v ∧ ∃ (w : R.flow.regularPart → ℝ) (Eb : Set R.flow.regularPart) (G : ℝ)
    (Kc : Set ((R.flow.regularPartSpacetime hI hIn hc).slice (t : ℝ))),
    (∀ (z : R.flow.Slice t) (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
      v z = w ⟨⟨t, z⟩, hz⟩) ∧
    (∀ z : R.flow.Slice t, (⟨t, z⟩ : R.flow.SpaceTime) ∉ R.flow.regularPart → v z = 0) ∧
    IsCompact Kc ∧
    (∀ z : (R.flow.regularPartSpacetime hI hIn hc).slice (t : ℝ), w z.val ≠ 0 → z ∈ Kc) ∧
    IsSliceSmoothWithGradientBound (R.flow.regularPartSpacetime hI hIn hc) t w
      (fun z => max L (Eb.indicator (fun _ => G) z)) ∧
    IsOpen (((↑) : (R.flow.regularPartSpacetime hI hIn hc).slice (t : ℝ) →
      R.flow.regularPart) ⁻¹' Eb) ∧
    0 ≤ G ∧ (R.flow.regularPartSpacetime hI hIn hc).sliceVolume t Eb ≠ ⊤ ∧
    G * ((R.flow.regularPartSpacetime hI hIn hc).sliceVolume t Eb).toReal ≤ L * ε

open Classical in
/-- `u η` on `ℛ_t`, `0` off `ℛ_t`. -/
def thm1528CutoffProduct (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (t : R.times)
    (u η : R.flow.regularPart → ℝ) : R.flow.Slice t → ℝ :=
  fun z => if hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart then
    u ⟨⟨t, z⟩, hz⟩ * η ⟨⟨t, z⟩, hz⟩ else 0

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (approximation)** (l.5023–5027; about 150–250 lines). In the setting of the Claim,
`f` bounded by `K` and `d_{g_t}`-`1`-Lipschitz on `ℛ_t` is the pointwise limit on `ℛ_t` of
functions `u_k` of the regular part that are smooth on the slice `ℛ_t` with `|∇u_k| ≤ L_k`,
`L_k → 1`, `|u_k| ≤ K + 1` on `ℛ_t`, and whose support in `ℛ_t` is `d_t`-bounded.
*Why true:* multiply `f` by `h_k(d_t(x', ·))` (`h_k` slowly decreasing to `1`; `d_t ≤ d_{g_t}`),
then smooth on the Riemannian manifold `(ℛ_t, g_t)` (Greene–Wu: `C⁰`-close, gradient
`≤ 1 + 1/k`). The support is taken `d_t`-bounded (not `d_{g_t}`-bounded as printed): `ℛ_t` may
have several components at infinite `d_{g_t}`-distance. -/
def Thm1528SmoothLipschitzApproxStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hc : ∀ ψ χ : R.flow.RegularChart, ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
        (t : R.times), (t : ℝ) < 0 → ∀ (f : R.flow.Slice t → ℝ) (K : ℝ),
        (∀ p : R.flow.Slice t, (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart → |f p| ≤ K) →
        (∀ (p q : R.flow.Slice t) (hp : (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
          (hq : (⟨t, q⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
          ENNReal.ofReal (f p - f q) ≤
            (R.flow.regularPartSpacetime hI hIn hc).sliceEDist (t : ℝ) ⟨⟨t, p⟩, hp⟩ ⟨⟨t, q⟩, hq⟩) →
        ∃ (u : ℕ → R.flow.regularPart → ℝ) (L : ℕ → ℝ), Tendsto L atTop (𝓝 1) ∧
          (∀ k, 0 < L k) ∧
          (∀ k, IsSliceSmoothWithGradientBound (R.flow.regularPartSpacetime hI hIn hc) t (u k)
            (fun _ => L k)) ∧
          (∀ k (z : R.flow.Slice t) (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
            |u k ⟨⟨t, z⟩, hz⟩| ≤ K + 1) ∧
          (∀ k, ∃ ρ : ℝ, ∀ (z z' : R.flow.Slice t)
            (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
            (hz' : (⟨t, z'⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
            u k ⟨⟨t, z⟩, hz⟩ ≠ 0 → u k ⟨⟨t, z'⟩, hz'⟩ ≠ 0 → dist z z' ≤ ρ) ∧
          ∀ (z : R.flow.Slice t) (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
            Tendsto (fun k => u k ⟨⟨t, z⟩, hz⟩) atTop (𝓝 (f z))

variable (E) in
/-- **Child (i): the cutoff family and its gradient excess** (Lemma 15.27(b), l.4952; proof
l.5029–5031; about 200–300 lines over `CanonicalSplittingRegularity.lem1527_eta_r_on_RR` and the
per-time volume bound of Lemma 15.27(a)). There are `η_m : ℛ → [0, 1]` (`η_{r_m}`, `r_m → 0`)
with `η_m → 1` at `ν_{y;t}`-almost every point of `ℛ_t` (`η_r = 1` on `{r̃ ≥ 2r}`, `r̃ > 0` on
`ℛ*_t`, and `ν_{y;t}(ℛ_t \ ℛ*_t) = 0`), such that for every `u` smooth on the slice with
`|∇u| ≤ L`, `|u| ≤ B` and `d_t`-bounded support, and every `ε > 0`, eventually in `m` the
product `u η_m` is an `(L, ε)`-test function. *Why true:* `E = {r/2 < r̃ < 3r}`
near the support (open, `r̃` continuous), `|∇(u η_r)| ≤ L + B C₀ / r` there and `≤ L` elsewhere,
`|E|_{g_t} ≤ C r^{Δ-2-1/2}` (Lemma 15.27(a), support inside some `P*(x_∞; A, -T)`), so
`G |E| ≤ C r^{Δ-3-1/2} ≤ C r^{1/2} → 0` as `Δ ≥ 4`; compact support by (b5). -/
def Thm1528CutoffFamilyStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hc : ∀ ψ χ : R.flow.RegularChart, ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
        (t : R.times), (t : ℝ) < 0 →
        ∃ η : ℕ → R.flow.regularPart → ℝ, (∀ m z, η m z ∈ Icc (0 : ℝ) 1) ∧
          (∀ (σ : R.times) (htσ : t < σ), (σ : ℝ) < 0 → ∀ y : R.flow.Slice σ,
            ∀ᵐ z ∂(R.flow.kernel t σ htσ.le y),
              ∀ hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart,
                Tendsto (fun m => η m ⟨⟨t, z⟩, hz⟩) atTop (𝓝 1)) ∧
          ∀ (u : R.flow.regularPart → ℝ) (L B : ℝ), 0 < L →
            IsSliceSmoothWithGradientBound (R.flow.regularPartSpacetime hI hIn hc) t u
              (fun _ => L) →
            (∀ (z : R.flow.Slice t) (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
              |u ⟨⟨t, z⟩, hz⟩| ≤ B) →
            (∃ ρ : ℝ, ∀ (z z' : R.flow.Slice t)
              (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
              (hz' : (⟨t, z'⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
              u ⟨⟨t, z⟩, hz⟩ ≠ 0 → u ⟨⟨t, z'⟩, hz'⟩ ≠ 0 → dist z z' ≤ ρ) →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
              IsThm1528TestFunction R hI hIn hc t (thm1528CutoffProduct R t u (η m)) L ε

variable (E) in
/-- **Child (ii)–(iv): transfer of the gradient excess to kernel differences** (l.5034–5078;
about 400–600 lines, to be split along (ii) row transplant `w_i = w ∘ ψ_i⁻¹` with
`∫ (|∇(w_i/L)| - 1)₊ ≤ ε + o(1)`, (iii) `|∇w*_i| - L ≤ L ε sup K(x''', σ; ·, t)
≤ L ε C(σ, y', y'')` along a minimizing time-`σ` geodesic (`□|∇w*| ≤ 0`, Bamler I Gaussian
kernel / Nash entropy bounds), (iv) `∫ w_i dν_{x'_i;t} → ∫ w dν_{y';t}` at a time `σ` of
time-wise convergence). For almost every `σ ∈ (t, 0)` and all `y', y'' ∈ X_σ` there is `D`
(independent of the test function) with
`∫ w dν_{y';t} - ∫ w dν_{y'';t} ≤ L (1 + D ε) d_σ(y', y'')` for every `(L, ε)`-test function `w`,
`0 < L`. -/
def Thm1528ClaimTestTransferStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hc : ∀ ψ χ : R.flow.RegularChart, ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
        (t : R.times), (t : ℝ) < 0 →
        ∀ᵐ σ : ℝ ∂(volume.restrict (Ioo (t : ℝ) 0)), ∀ (hσ : σ ∈ R.times)
          (htσ : t < (⟨σ, hσ⟩ : R.times)) (y' y'' : R.flow.Slice ⟨σ, hσ⟩), ∃ D : ℝ,
          ∀ (w : R.flow.Slice t → ℝ) (L ε : ℝ), 0 < L →
            IsThm1528TestFunction R hI hIn hc t w L ε →
            (∫ z, w z ∂(R.flow.kernel t ⟨σ, hσ⟩ htσ.le y')) -
              ∫ z, w z ∂(R.flow.kernel t ⟨σ, hσ⟩ htσ.le y'') ≤ L * (1 + D * ε) * dist y' y''

/-- **The Claim over its three children:** `v_k := u_k η_{m_k}` with `m_k ≥ k` chosen so that
`v_k` is an `(L_k, 1/(k+1))`-test function, and `c_k := L_k (1 + D/(k+1)) → 1`. -/
theorem thm1528HeatDifferenceClaim_of_children {n Δ : ℕ}
    (happ : Thm1528SmoothLipschitzApproxStatement.{u} E n Δ)
    (hcut : Thm1528CutoffFamilyStatement.{u} E n Δ)
    (htr : Thm1528ClaimTestTransferStatement.{u} E n Δ) :
    Thm1528HeatDifferenceClaimStatement.{u} E n Δ := by
  intro hnull _ hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht f K hfK hf
  obtain ⟨u, L, hL, hL0, hus, huB, husupp, hconvu⟩ :=
    happ hnull hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht f K hfK hf
  obtain ⟨η, hη01, hηconv, hgood⟩ :=
    hcut hnull hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht
  have hev : ∀ k : ℕ, ∃ m, k ≤ m ∧
      IsThm1528TestFunction R hI hIn hc t (thm1528CutoffProduct R t (u k) (η m)) (L k)
        (1 / ((k : ℝ) + 1)) := by
    intro k
    obtain ⟨m, hm1, hm2⟩ := ((hgood (u k) (L k) (K + 1) (hL0 k) (hus k) (huB k) (husupp k)
      (1 / ((k : ℝ) + 1)) (by positivity)).and (eventually_ge_atTop k)).exists
    exact ⟨m, hm2, hm1⟩
  choose m hkm hadm using hev
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono hkm tendsto_id
  refine ⟨fun k => thm1528CutoffProduct R t (u k) (η (m k)), fun k => (hadm k).1,
    ⟨max (K + 1) 0, ?_⟩, ?_, ?_⟩
  · intro k z
    by_cases hreg : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart
    · simp only [thm1528CutoffProduct, hreg, ↓reduceDIte, abs_mul]
      have h1 := huB k z hreg
      have h2 := hη01 (m k) ⟨⟨t, z⟩, hreg⟩
      rw [abs_of_nonneg h2.1]
      calc |u k ⟨⟨t, z⟩, hreg⟩| * η (m k) ⟨⟨t, z⟩, hreg⟩ ≤ |u k ⟨⟨t, z⟩, hreg⟩| * 1 :=
            mul_le_mul_of_nonneg_left h2.2 (abs_nonneg _)
        _ ≤ max (K + 1) 0 := by rw [mul_one]; exact h1.trans (le_max_left _ _)
    · simp [thm1528CutoffProduct, hreg]
  · intro σ htσ hσ0 y
    filter_upwards [hηconv σ htσ hσ0 y] with z hz
    by_cases hreg : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart
    · have hlim' := (hconvu z hreg).mul ((hz hreg).comp hmt)
      rw [mul_one] at hlim'
      have heq : thm1528RegularSliceIndicator R.flow t f z = f z := by
        simp [thm1528RegularSliceIndicator, hreg]
      rw [heq]
      refine hlim'.congr fun k => ?_
      simp [thm1528CutoffProduct, hreg]
    · have heq : thm1528RegularSliceIndicator R.flow t f z = 0 := by
        simp [thm1528RegularSliceIndicator, hreg]
      rw [heq]
      refine tendsto_const_nhds.congr fun k => ?_
      simp [thm1528CutoffProduct, hreg]
  · filter_upwards [htr hnull hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht] with σ hσ
    intro hσR htσ y' y''
    obtain ⟨D, hD⟩ := hσ hσR htσ y' y''
    refine ⟨fun k => L k * (1 + D * (1 / ((k : ℝ) + 1))), ?_, fun k => ?_⟩
    · have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have hDc : Tendsto (fun _ : ℕ => D) atTop (𝓝 D) := tendsto_const_nhds
      have h := hL.mul (h1.add (hDc.mul h0))
      simpa using h
    · exact hD _ (L k) _ (hL0 k) (hadm k)

end RicciFlow.Bamler.Structure
