/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeSlice
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingFrontier
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularity
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel

/-! # Theorem 15.50 in full, in space-time (`Thm_limit_from_strong_splitting`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331, proof lines 5346–5447), ledger `Thm15.50`.

## Setting and readings

* Rows: `LimitRow E Y` (scale `r = 1`, as in the source's first line of proof), tolerances
  `εᵢ → 0`, strong `(k, εᵢ, 1)`-splitting maps `yⁱ` at the poles. `𝔽`-limit `(φ, R, C)` with
  `I_∞ = (-∞, 0]` (`IsLimitRowSlabLimit`, which records `R.times = Iic 0`).
* Assumption 15.6 (`Aspt_working_ass`) at parameter `Δ`: `CanonicalSplittingRegularity n Δ`,
  `n = dim E`. `Δ` is general.
* **The maps `ψᵢ`.** The source fixes the diffeomorphisms `ψᵢ : Uᵢ → Vᵢ` of
  Subsection `subsec_setup_limit` once. Here they are the glued maps `D` of Lane B's space-time
  core (`LimitRowSpacetimeMaps`, `LimitRowSpacetimeCore.lean`), along `φ` itself, on a window
  `Ioo a 0` with an arbitrary `a`. **One subsequence `ξ` serves the whole regular part
  `ℛ_{(a,0)}` in space-time.** The repository's cores are windowed (rows have finite time
  domains), so "all of `ℛ`" is read as "all of `ℛ_{(a,0)}`, for every window `a`"; every compact
  subset of `ℛ` lies in some window. Across two windows the glued maps differ, so the limits
  differ by an isometry; a single `y∞` for all windows is not claimed.
* **Kernel tie.** The source's `ψᵢ` satisfy `Kⁱ ∘ (ψᵢ, ψᵢ) → K` on `ℛ* × ℛ*` (setup, before
  `Aspt_working_ass`), i.e. they are tied to the correspondence. `LimitRowSpacetimeMaps` records
  only the pole kernel. Assertions (iv)–(vi) are stated for glued maps with this tie
  (`LimitRowSpacetimeMaps.Thm1550KernelTie`); without it, `D` composed with an isometry of `ℛ`
  that fixes `ν∞` but not the two-point kernel would give a different `y∞`, and for `Δ ≤ 2` the
  printed proof of (iv) does not apply. See REVISE note (1).
* (i)–(iv) are stated in every regular chart whose slice at the time in question lies in
  `ℛ_{(a,0)}`; every point of `ℛ` has such a chart (`RegularChart.restrictOpen`).
* (v) "the vector fields `∇y∞_l` are complete" is stated chart-free: through each
  `x ∈ ℛ_t` there is a curve `γ : ℝ → ℛ_t`, `1`-Lipschitz for `d_t`, with
  `y∞_l(γ σ) = y∞_l(x) + σ`. Since `|∇y∞_l| = 1` and `d_t` is locally the length metric of
  `g_t` on `ℛ_t`, such a curve is exactly the maximal integral curve of `∇y∞_l`, defined on `ℝ`.
* (vi) "`𝒳_{<0} ≅ 𝒳' × ℝ^k`" is stated on the window without constructing a product metric
  flow: a metric flow `𝒳'` over `Ioo a 0` and slice bijections `Φ_t : 𝒳_t ≃ 𝒳'_t × ℝ^k` with the
  `ℓ²` product distance, second component `y∞` on `ℛ_t`, and
  `(Φ_s)_* ν_{x;s} = ν'_{Φ_t(x)₁;s} ⊗ Gaussian(Φ_t(x)₂, t - s)` for `s < t`
  (`eq_nu_is_nu_otimes_nu`), with the Gaussian density `(4π τ)^{-k/2} e^{-|b-x|²/4τ}`.

## REVISE notes

1. (Infrastructure, Lane B) `LimitRowSpacetimeMaps` should carry the two-point kernel
   convergence `Kⁱ ∘ (ψᵢ, ψᵢ) → K` (source setup); until then (iv)–(vi) take it as the
   hypothesis `Thm1550KernelTie`, which the source's `ψᵢ` satisfy.
2. (Source typo, proof of (vi)) the Gaussian on `ℝ^k` is printed with `(4π(t-s))^{-n/2}`; the
   correct normalization is `(4π(t-s))^{-k/2}`, used here.
3. (Source typo, proof of (v)) `∫∫ f_s e^{-f_s} dg_t dt` omits the factor `(4πτ)^{-n/2}` of
   `dν`; the argument is unchanged with it.

## Children (each a `…Statement : Prop`) and glue

* `Thm1550CompactnessStatement` (Arzelà–Ascoli in space-time);
* the slice children `StrongSplittingSliceGramStatement`, `StrongSplittingSliceHessianStatement`
  (reused from the slice form) and `LimitRowRegularStarStatement` (`ℛ ⊆ ℛ*`, `Cor_RRstar_RR`);
* `Thm1550TimeInvariantStatement`, `Thm1550KernelIdentityStatement`,
  `Thm1550CompletenessStatement` (over Lem 15.27, Thm 15.45(b)(c)),
  `Thm1550ProductStatement` (over Thm 15.28(c)(d)).

`thm1550_of_children` is the glue. `thm1550_frontier` discharges the Gram child and, for
`2 ≤ dim E`, the Hessian child, over the frontier inputs of the slice form.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Intrinsic predicates on the limit -/

/-- The regular part of a metric flow at the window times `Ioo a 0`. -/
def thm1550Reg {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ) : Set F.SpaceTime :=
  {x | x ∈ F.regularPart ∧ a < (x.time : ℝ) ∧ (x.time : ℝ) < 0}

/-- (i) `∇y∞_j · ∇y∞_l = δ_jl`, in every regular chart whose slice lies in `ℛ_{(a,0)}`. -/
def Thm1550Gram {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ) {k : ℕ}
    (yinf : Fin k → F.SpaceTime → ℝ) : Prop :=
  ∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    (∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ thm1550Reg F a) → ∀ (j l : Fin k) (p : c.Carrier),
      (c.metric s).inner p
        (gradientFun (c.metric s) (fun q => yinf j (c.toSpaceTime (q, ⟨s, hs⟩))) p)
        (gradientFun (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p) =
      if j = l then 1 else 0

/-- (ii) `∇²y∞_l = 0`, in every regular chart whose slice lies in `ℛ_{(a,0)}`. -/
def Thm1550Hessian {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ) {k : ℕ}
    (yinf : Fin k → F.SpaceTime → ℝ) : Prop :=
  ∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    (∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ thm1550Reg F a) → ∀ (l : Fin k) (p : c.Carrier),
      hessTensorAt (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p = 0

/-- (iii) `∂_t y∞_l = 0`: in a regular chart `(p, σ) ↦ c(p, σ)` (whose time direction is
`∂_t`), at interior chart times and points of `ℛ_{(a,0)}`. -/
def Thm1550TimeInvariant {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ) {k : ℕ}
    (yinf : Fin k → F.SpaceTime → ℝ) : Prop :=
  ∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ interior c.times) (p : c.Carrier),
    c.toSpaceTime (p, ⟨s, interior_subset hs⟩) ∈ thm1550Reg F a → ∀ l : Fin k,
      deriv (fun σ => c.chartValue (yinf l) σ p) s = 0

/-- (iv) `eq_K_infty_spatial_symm`: `∇_{x₁}K(x₁;x₀)·∇y∞_l(x₁) + ∇_{x₀}K(x₁;x₀)·∇y∞_l(x₀) = 0`
for the heat kernel `K = regularPartHeatKernel` of the limit, `x₁, x₀ ∈ ℛ_{(a,0)}`,
`t(x₀) < t(x₁)`, read in regular charts whose slices lie in `ℛ_{(a,0)}`. -/
def Thm1550KernelIdentity {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ) {k : ℕ}
    (yinf : Fin k → F.SpaceTime → ℝ) : Prop :=
  ∀ (c₁ c₀ : F.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ c₁.times) (h₀ : s₀ ∈ c₀.times), s₀ < s₁ →
    (∀ p, c₁.toSpaceTime (p, ⟨s₁, h₁⟩) ∈ thm1550Reg F a) →
    (∀ p, c₀.toSpaceTime (p, ⟨s₀, h₀⟩) ∈ thm1550Reg F a) →
    ∀ (l : Fin k) (p₁ : c₁.Carrier) (p₀ : c₀.Carrier),
      (c₁.metric s₁).inner p₁
          (gradientFun (c₁.metric s₁) (fun q => F.regularPartHeatKernel
            (c₁.toSpaceTime (q, ⟨s₁, h₁⟩)) (c₀.toSpaceTime (p₀, ⟨s₀, h₀⟩))) p₁)
          (gradientFun (c₁.metric s₁) (fun q => yinf l (c₁.toSpaceTime (q, ⟨s₁, h₁⟩))) p₁) +
        (c₀.metric s₀).inner p₀
          (gradientFun (c₀.metric s₀) (fun q => F.regularPartHeatKernel
            (c₁.toSpaceTime (p₁, ⟨s₁, h₁⟩)) (c₀.toSpaceTime (q, ⟨s₀, h₀⟩))) p₀)
          (gradientFun (c₀.metric s₀) (fun q => yinf l (c₀.toSpaceTime (q, ⟨s₀, h₀⟩))) p₀) =
        0

/-- (v) completeness of `∇y∞_l` on the slices `ℛ_t`, `t ∈ (a, 0)`, chart-free: through every
`x ∈ ℛ_t` passes a `1`-Lipschitz curve `γ : ℝ → ℛ_t` with `y∞_l ∘ γ = y∞_l(x) + σ`. -/
def Thm1550Complete {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ) {k : ℕ}
    (yinf : Fin k → F.SpaceTime → ℝ) : Prop :=
  ∀ x ∈ thm1550Reg F a, ∀ l : Fin k, ∃ γ : ℝ → F.Slice x.time, γ 0 = x.point ∧
    (∀ σ, (⟨x.time, γ σ⟩ : F.SpaceTime) ∈ F.regularPart) ∧ LipschitzWith 1 γ ∧
    ∀ σ, yinf l ⟨x.time, γ σ⟩ = yinf l x + σ

/-- The heat kernel of `ℝ^k` based at `b` at time lag `τ`: density
`(4π τ)^{-k/2} exp(-|b - z|² / 4τ)` (the source prints `-n/2`; see REVISE note (2)). -/
def thm1550Gaussian (k : ℕ) (b : EuclideanSpace ℝ (Fin k)) (τ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin k)) :=
  volume.withDensity fun z => ENNReal.ofReal
    ((4 * Real.pi * τ) ^ (-(k : ℝ) / 2) * Real.exp (-‖b - z‖ ^ 2 / (4 * τ)))

/-- (vi) `𝒳_{(a,0)} ≅ 𝒳' × ℝ^k` as metric flows, with `ℝ^k`-coordinate `y∞` on `ℛ`. -/
def Thm1550Product {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ) (k : ℕ)
    (yinf : Fin k → F.SpaceTime → ℝ) : Prop :=
  ∃ (X' : MetricFlow.{u} (Ioo a 0))
    (Φ : ∀ (t : I) (ht : (t : ℝ) ∈ Ioo a 0),
      F.Slice t ≃ X'.Slice ⟨t, ht⟩ × EuclideanSpace ℝ (Fin k)),
    (∀ (t : I) (ht : (t : ℝ) ∈ Ioo a 0) (x x' : F.Slice t),
      dist x x' = Real.sqrt (dist (Φ t ht x).1 (Φ t ht x').1 ^ 2 +
        dist (Φ t ht x).2 (Φ t ht x').2 ^ 2)) ∧
    (∀ (t : I) (ht : (t : ℝ) ∈ Ioo a 0) (x : F.Slice t),
      (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart → ∀ l : Fin k, (Φ t ht x).2 l = yinf l ⟨t, x⟩) ∧
    ∀ (s t : I) (hs : (s : ℝ) ∈ Ioo a 0) (ht : (t : ℝ) ∈ Ioo a 0) (hst : s < t)
      (x : F.Slice t),
      (F.kernel s t hst.le x).map (Φ s hs) =
        (X'.kernel ⟨s, hs⟩ ⟨t, ht⟩ hst.le (Φ t ht x).1).prod
          (thm1550Gaussian k (Φ t ht x).2 ((t : ℝ) - s))

/-! ## The convergence and the kernel tie -/

section Maps

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

open scoped Classical in
/-- **Local smooth convergence `yⁱ_l → y∞_l` on `ℛ_{(a,0)}` along `φ ∘ ξ`, through the glued
maps `D`**: jointly in `(t, x)` in every regular chart (space-time `C^∞` on compacta of the
chart region in `ℛ_{(a,0)}`), and slice by slice in every chart whose slice lies in
`ℛ_{(a,0)}`, with `y∞` smooth on those slices. -/
def Thm1550Converges (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) {k : ℕ}
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ) (ξ : ℕ → ℕ) (yinf : Fin k → R.flow.SpaceTime → ℝ) :
    Prop :=
  (∀ (l : Fin k) (c : R.flow.RegularChart),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (thm1550Reg R.flow a))
      (fun i q => if h : q.1 ∈ c.times then
          y (φ (ξ i)) l ((Z (φ (ξ i))).T + q.1) (lrstSliceRead (D.map (ξ i)) c c' q.1 h q.2)
        else 0)
      (fun q => lrstChartFun c (yinf l) q.1 (c'.symm q.2))) ∧
  ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    (∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ thm1550Reg R.flow a) →
    (∀ l : Fin k, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun p => yinf l (c.toSpaceTime (p, ⟨s, hs⟩)))) ∧
    ∀ (l : Fin k), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
      MapCInfConvergenceOnCompacts c'.target
        (fun i z => y (φ (ξ i)) l ((Z (φ (ξ i))).T + s)
          (D.map (ξ i) (c.toSpaceTime (c'.symm z, ⟨s, hs⟩))))
        (fun z => yinf l (c.toSpaceTime (c'.symm z, ⟨s, hs⟩)))

/-- **The kernel tie** of the source's `ψᵢ` (setup of Section 15): `Kⁱ ∘ (ψᵢ, ψᵢ) → K`
locally uniformly on `{(x, y) ∈ ℛ* × ℛ* : t(y) < t(x)}`. -/
def LimitRowSpacetimeMaps.Thm1550KernelTie
    (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) : Prop :=
  ∀ K : Set (R.flow.SpaceTime × R.flow.SpaceTime), IsCompact K →
    (∀ z ∈ K, z.1 ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧
      z.2 ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧ (z.2.time : ℝ) < z.1.time) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ K,
      |(Z (φ i)).K (D.map i z.1) ((Z (φ i)).T + z.1.time) (D.map i z.2)
          ((Z (φ i)).T + z.2.time) - R.flow.regularPartHeatKernel z.1 z.2| < ε

end Maps

/-! ## The frozen statement -/

variable (E) in
/-- **Bamler III, Theorem 15.50 (`Thm_limit_from_strong_splitting`, TeX line 5331), in full.**
Rows with tolerances `εᵢ → 0` and strong `(k, εᵢ, 1)`-splitting maps `yⁱ` at the poles; an
`𝔽`-limit `(φ, R, C)` over `I_∞ = (-∞, 0]`; Assumption 15.6 at `Δ`
(`CanonicalSplittingRegularity n Δ`, `n = dim E`); a window `Ioo a 0` with its setting and any
glued maps `D` (Lane B's space-time core). Then there are one subsequence `ξ` and
`y∞ : Fin k → 𝒳 → ℝ` with

* local smooth convergence `yⁱ_l → y∞_l` on `ℛ_{(a,0)}` along `φ ∘ ξ`, in space-time
  (`Thm1550Converges`);
* (i) `∇y∞_j · ∇y∞_l = δ_jl`, (ii) `∇²y∞_l = 0`, (iii) `∂_t y∞_l = 0` on `ℛ_{(a,0)}`;
* for maps with the source's kernel tie: (iv) `eq_K_infty_spatial_symm`; (v) if `Δ ≥ 2`, the
  fields `∇y∞_l` are complete on every `ℛ_t`; (vi) if `Δ ≥ 4`,
  `𝒳_{(a,0)} ≅ 𝒳' × ℝ^k` as metric flows, with `ℝ^k`-coordinate `y∞`.

See the module docstring for the readings of "all of `ℛ`", "complete" and the product. -/
def Thm1550Statement (n Δ k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ →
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
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
      ∃ ξ : ℕ → ℕ, StrictMono ξ ∧ ∃ yinf : Fin k → R.flow.SpaceTime → ℝ,
        Thm1550Converges D y ξ yinf ∧ Thm1550Gram R.flow a yinf ∧
        Thm1550Hessian R.flow a yinf ∧ Thm1550TimeInvariant R.flow a yinf ∧
        (D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf ∧
          (2 ≤ Δ → Thm1550Complete R.flow a yinf) ∧
          (4 ≤ Δ → Thm1550Product R.flow a k yinf))

/-! ## Children -/

variable (E) in
/-- **Child (compactness, space-time).** Source: "standard local derivative estimates and
`Prop_properties_splitting_map`" (proof, first paragraph). *Why true:* the Gaussian moments of
12.21 (`eq_yi_2m_bound`) bound `∫ y² dν` on each slice; the kernel floor of `D` turns this into
local `L²` bounds on compacta of `ℛ*`; the radius floor gives interior parabolic estimates for
`□ yⁱ = 0`; `ψ_k^* g_k → g`, `ψ_k^* ∂_t → ∂_t` (fields of `D`) transfer them to the chart reads,
uniformly on space-time compacta; Arzelà–Ascoli with a diagonal over a countable compact
exhaustion of `ℛ_{(a,0)} ⊆ ℛ*` (`Cor_RRstar_RR`) gives one subsequence for the whole window, and
the slice reads converge as restrictions (at chart-boundary times by the same estimates on the
slice). The limit is smooth on slices as a `C^∞` limit. -/
def Thm1550CompactnessStatement (k : ℕ) : Prop :=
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
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
      ∃ ξ : ℕ → ℕ, StrictMono ξ ∧ ∃ yinf : Fin k → R.flow.SpaceTime → ℝ,
        Thm1550Converges D y ξ yinf

variable (E) in
/-- **Child (time invariance, (iii)).** Along any subsequence with a space-time limit whose
Hessian vanishes, `∂_t y∞_l = 0`. Source: "the identities are clear". *Why true:* in a chart
read `Ψ_k(σ, z)`, `∂_σ (yⁱ ∘ Ψ_k) = (∂_t yⁱ)(Ψ_k) + dyⁱ(∂_σ Ψ_k)`; the second term tends to `0`
since `ψ_k^* ∂_t → ∂_t` (field `time_vector` of `D`, with `|∇yⁱ|` locally bounded), and
`∂_t yⁱ = Δ yⁱ` at band times; by the joint `C^∞` convergence the limit satisfies
`∂_σ y∞ = Δ_{g_σ} y∞ = tr ∇²y∞ = 0` at interior chart times. -/
def Thm1550TimeInvariantStatement (k : ℕ) : Prop :=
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
      Thm1550Converges D y ξ yinf → Thm1550Hessian R.flow a yinf →
      Thm1550TimeInvariant R.flow a yinf

variable (E) in
/-- **Child (heat-kernel translation identity, (iv)).** Source: proof, paragraphs 2–3
(`eq_upi_identities`–`eq_uppinfity_int_HK`). *Why true:* for `u∞ ∈ C^∞_c(ℛ_{t₀})` and its
transport `u'` along the flow of `∇yⁱ_l`, the heat flows `u''ⁱ` satisfy
`□ |∂_h u''ⁱ - ∇yⁱ_l · ∇u''ⁱ| ≤ 2 |∇²yⁱ_l| |∇²u''ⁱ|`, whose weighted integral tends to `0` by
12.21(b); the kernel tie gives `u''ⁱ → ∫ u' K dg`, so `∂_h u''∞ = ∇y∞_l · ∇u''∞`; at `h = 0`,
integration by parts with `∇²y∞_l = 0` gives the identity tested against every `u∞`. -/
def Thm1550KernelIdentityStatement (k : ℕ) : Prop :=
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
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf

variable (E) in
/-- **Child (completeness, (v), `Δ ≥ 2`).** Source: proof, paragraphs 4–6. *Why true:* by
Thm 15.45(c) the averaged entropy `(2/τ') ∫_{τ'/2}^{τ'} 𝒩_x` tends to `0` at every `x ∈ ℛ`;
along a maximal trajectory `γ` of `∇y∞_l` in `ℛ_{t₁}` it is constant: `∂_s f_s = ∇y∞_l · ∇f_s`
by (iv), and the boundary term against the cutoffs `η_r` of Lem 15.27(b) is
`≤ C r^{-1} · r^{Δ - ε} → 0` by Lem 15.27(a) (here `Δ ≥ 2` is used), then `δ → 0` by dominated
convergence. Thm 15.45(b) (with the nullity condition for a.e. scale) gives
`inf_s r̃(γ(s)) ≥ c √τ' > 0`; with unit speed and Lem 15.27(b4) the trajectory stays in a
compact subset of `ℛ_{t₁}` on bounded parameter intervals, so it is defined on `ℝ`; the unit
speed and `y∞_l(γ s) = y∞_l(x) + s` give the chart-free form. -/
def Thm1550CompletenessStatement (n Δ k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 2 ≤ Δ →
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
      Thm1550Complete R.flow a yinf

variable (E) in
/-- **Child (metric-flow splitting, (vi), `Δ ≥ 4`).** Source: proof, last paragraph. *Why
true:* (i)–(iii), (v) and `Ric(∇y∞_l) = 0` make the flows of the `∇y∞_l` a free proper
isometric `ℝ^k`-action on each `ℛ_t` commuting with `∂_t`, with `y∞` as equivariant
projection, so `ℛ_t ≅ N_t × ℝ^k` isometrically. By Thm 15.28(c) `(𝒳_t, d_t)` is the metric
completion of `(ℛ_t, d_{g_t})`, hence `𝒳_t ≅ 𝒳'_t × ℝ^k` with the `ℓ²` distance;
`ν'_{x';s} := (proj)_* ν_{(x', 0);s}` makes `𝒳'` a metric flow, and both sides of
`eq_nu_is_nu_otimes_nu` induce bounded heat flows on `ℛ`, which agree by Thm 15.28(d)
(`Δ ≥ 3`), so the measures agree. -/
def Thm1550ProductStatement (n Δ k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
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
      Thm1550Complete R.flow a yinf → Thm1550Product R.flow a k yinf

/-! ## The glue -/

/-- Points of `ℛ_{(a,0)}` lie in `ℛ*` of the window, over `ℛ ⊆ ℛ*`. -/
theorem thm1550Reg_subset_limitRowStar [NeZero (Module.finrank ℝ E)]
    (hstar : LimitRowRegularStarStatement.{u} E) {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) :
    thm1550Reg R.flow a ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
  rintro ⟨⟨s, hs⟩, p⟩ ⟨hreg, has, hs0⟩
  have hsw : s ∈ Ioo a 0 := ⟨has, hs0⟩
  exact ⟨hsw, hstar Y Z hlim φ R C hZ a M hS hI hIn hcompat
    (limitRowWindowPoint_mem_regularPart Z φ R hZ.2.1 M a hs hsw p hreg)⟩

/-- **Theorem 15.50 in full, over its children.** The subsequence and `y∞` are obtained once,
from the compactness child; (i) and (ii) are the slice children of the slice form applied to the
slices of `D` (`LimitRowSpacetimeMaps.sliceConvergence`); (iii)–(vi) are the remaining children,
fed the same `ξ` and `y∞`. -/
theorem thm1550_of_children {n Δ k : ℕ}
    (hC : Thm1550CompactnessStatement.{u} E k)
    (hstar : LimitRowRegularStarStatement.{u} E)
    (hG : StrongSplittingSliceGramStatement.{u} E k)
    (hH : ∀ [NeZero (Module.finrank ℝ E)], StrongSplittingSliceHessianStatement.{u} E k)
    (hT : Thm1550TimeInvariantStatement.{u} E k)
    (hK : Thm1550KernelIdentityStatement.{u} E k)
    (hV : Thm1550CompletenessStatement.{u} E n Δ k)
    (hP : Thm1550ProductStatement.{u} E n Δ k) :
    Thm1550Statement.{u} E n Δ k := by
  intro _ hn hΔ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D
  obtain ⟨ξ, hξ, yinf, hconv⟩ := hC Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D
  have hsub := thm1550Reg_subset_limitRowStar hstar hlim hZ hS hI hIn hcompat
  have hgram : Thm1550Gram R.flow a yinf := by
    intro c s hs hpts j l p
    have hpts' : ∀ q, c.toSpaceTime (q, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
      fun q => hsub (hpts q)
    have hd : c.dim = Module.finrank ℝ E := D.dim_eq c (p, ⟨s, hs⟩) (hpts' p)
    have hs0 : s < 0 := (hpts p).2.2
    obtain ⟨hsm, hcv⟩ := hconv.2 c s hs hpts
    exact hG Y Z y hlim hy φ hZ.1 s hs0 c.dim c.Carrier (c.metric s) hd
      (D.sliceConvergence c s hs hpts') ξ hξ (fun l q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩)))
      ⟨hsm, hcv⟩ j l p
  have hhess : Thm1550Hessian R.flow a yinf := by
    intro c s hs hpts l p
    have hpts' : ∀ q, c.toSpaceTime (q, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
      fun q => hsub (hpts q)
    have hd : c.dim = Module.finrank ℝ E := D.dim_eq c (p, ⟨s, hs⟩) (hpts' p)
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
      ⟨by rw [finrank_euclideanSpace_fin, hd]; exact NeZero.ne _⟩
    have hs0 : s < 0 := (hpts p).2.2
    obtain ⟨hsm, hcv⟩ := hconv.2 c s hs hpts
    exact hH Y Z y hlim hy φ hZ.1 s hs0 c.dim c.Carrier (c.metric s) hd
      (D.sliceConvergence c s hs hpts') ξ hξ (fun l q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩)))
      ⟨hsm, hcv⟩ l p
  have htime := hT Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hhess
  refine ⟨ξ, hξ, yinf, hconv, hgram, hhess, htime, fun htie => ?_⟩
  have hker := hK Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
    hhess htime htie
  have hcomp : 2 ≤ Δ → Thm1550Complete R.flow a yinf := fun h2 =>
    hV hn hΔ h2 Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
      hhess htime htie hker
  exact ⟨hker, hcomp, fun h4 => hP hn hΔ h4 Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat
    D ξ hξ yinf hconv hgram hhess htime htie hker (hcomp (by omega))⟩

/-- **Theorem 15.50 in full for `2 ≤ dim E`**, with the slice Gram child
(`strongSplittingSliceGram`) and the slice Hessian child in dimension `≥ 2`
(`strongSplittingSliceHessian_of_two_le`) discharged. -/
theorem thm1550_frontier {n Δ k : ℕ} (h2 : 2 ≤ Module.finrank ℝ E)
    (hC : Thm1550CompactnessStatement.{u} E k)
    (hstar : LimitRowRegularStarStatement.{u} E)
    (hT : Thm1550TimeInvariantStatement.{u} E k)
    (hK : Thm1550KernelIdentityStatement.{u} E k)
    (hV : Thm1550CompletenessStatement.{u} E n Δ k)
    (hP : Thm1550ProductStatement.{u} E n Δ k) :
    Thm1550Statement.{u} E n Δ k :=
  thm1550_of_children hC hstar (strongSplittingSliceGram k)
    (fun {_} => strongSplittingSliceHessian_of_two_le h2) hT hK hV hP

end RicciFlow.Bamler.Structure
