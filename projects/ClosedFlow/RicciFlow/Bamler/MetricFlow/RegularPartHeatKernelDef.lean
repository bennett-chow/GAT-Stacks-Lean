/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelZeroDim

/-!
# The heat kernel on a metric flow (journal Definition 9.14) and Theorem 9.12(f)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 9.12(f)
(`Thm_regular_part_XX_f`) and Definition 9.14: "the function `K` from Assertion (f) is called the
heat kernel on `𝒳`". Throughout, `𝒳` is a metric flow over a left-open interval `I` (`hI`: `I` is
order-connected; `hIl`: `I` has no least element), the standing assumption of Section 9.2.

## Encoding of Definition 9.14

`IsRegularPartHeatKernel F K` collects the assertions of Theorem 9.12(f) about a function
`K : 𝒳 × 𝒳 → ℝ` on the domain `{(x;y) : y ∈ R, 𝔱(y) < 𝔱(x)}` (values off the domain are not
constrained):
- `nonneg`: `K ≥ 0`, reading the paper's `ℝ₊` as `[0, ∞)` (its proof obtains `K` from
  Theorem 9.12(d), which gives `v ≥ 0`). With `(0, ∞)` the assertion is false for general metric
  flows: in the ghost-sheet flow (scout S-TI3, verified by V-TI3) `K ≡ 0` on a regular component,
  which receives heat but carries no backward mass (Lean certificate, dimension-0 form:
  `regularPartHeatKernel_ghostTwoPoint_eq_zero`). Module `RegularPartHeatKernelPositive` shows
  that for `y ∈ R`, `K(x;y) > 0` exactly when `y` lies in the intrinsic support
  `sliceSupport 𝔱(y)`, and proves `K > 0` on the domain for `H`-concentrated flows
  (`regularPartHeatKernel_pos_of_isHConcentrated`, and for every bundled heat kernel
  `RegularPartHeatKernel.pos_of_isHConcentrated`), for the flows of metric flow pairs
  (`Bamler.MetricFlowPair.regularPartHeatKernel_pos`) and under `InitialDataAttainment`. By
  Gaussian regularization `z ↦ ν_{z;s}(S)` on `𝒳_t` is constant or takes values in `(0, 1)`, so
  parts of a flow that exchange no heat in either direction do not occur (reviews R-912f of IC-30,
  advisory A1, and R-AIR25 of IC-129);
- `density`: `dν_{x;s} = K(x;·) dg_s` on `R_s`, read in every regular chart `φ` admissible at
  `s < 𝔱(x)` (`s ∈ openTimes φ`): `φ_s^* ν_{x;s} = K(x; φ_s(·)) dg'_s`. The volume measure `dg_s`
  of `R_s` is chart-wise (see module `RegularPartHeatKernel`): the slice images of admissible
  charts cover `R_s` exactly, and the density read in two charts agrees;
- `smooth`: `K(x;·)` is smooth on `R_{<𝔱(x)}`, chart-wise;
- `continuousOn`: `K` is continuous on its domain, for the natural topology on `𝒳 × 𝒳`;
- `cinftyLoc`, `cinftyLocZeroDim`: `x ↦ K(x;·)` is continuous in `C^∞_loc`. For charts of positive
  dimension: on every chart cylinder (`ChartCylinder`: reflected time `t = -τ` over a window
  `[τ₀, τ₁]` of admissible times followed by a later admissible time `τ₂`, times a closed
  Euclidean coordinate ball) every mixed jet `D_y^m ∂_t^k` of the chart representation converges
  uniformly as `x → x₀`, for `x₀` after the window. Finitely many such cylinders cover any compact
  subset of `R_{<𝔱(x₀)}` of positive local dimension (`exists_finite_chartCylinder_cover`, module
  `RegularPartHeatKernelCover`) and mixed jets in product coordinates control all derivatives, so
  this is `C^∞_loc` convergence. For zero-dimensional charts there are no spatial derivatives,
  and all time derivatives converge uniformly on admissible windows.

The two remaining sentences of the paper's assertion (f) — joint smoothness of `K` on
`R × R` (difference quotients) and the heat-flow property of `K(·; y)` — are not part of this
encoding (they are not part of this work package).

`RegularPartHeatKernel F` bundles such a function: **the heat kernel on `𝒳`**. It is unique on
the domain (`IsRegularPartHeatKernel.eq_regularPartHeatKernel`), so the definite article of
Definition 9.14 is justified.

## Main results

- `isRegularPartHeatKernel_regularPartHeatKernel`: **journal Theorem 9.12(f), the first two
  sentences (the encoded assertions)** for `regularPartHeatKernel`, for every metric flow over a
  left-open interval, with no `H`-concentration, no smooth structure on `R` and no
  `TransitionsTimeIndependent`.
- `heatKernel`: the heat kernel `RegularPartHeatKernel F`.
- `IsRegularPartHeatKernel.eq_regularPartHeatKernel`: uniqueness on the domain.
-/

open Set Filter MeasureTheory Topology Manifold Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ}

attribute [local instance] borelOf

/-- **Journal Theorem 9.12(f), the assertions defining the heat kernel (Definition 9.14).** See
the module docstring for the encoding of each field. -/
structure IsRegularPartHeatKernel (F : MetricFlow.{u} I) (K : F.SpaceTime → F.SpaceTime → ℝ) :
    Prop where
  /-- `K ≥ 0` on `{(x;y) : y ∈ R, 𝔱(y) < 𝔱(x)}`. -/
  nonneg : ∀ x y : F.SpaceTime, y ∈ F.regularPart → (y.time : ℝ) < x.time → 0 ≤ K x y
  /-- `dν_{x;s} = K(x;·) dg_s` on `R_s`, in every admissible chart. -/
  density : ∀ (φ : F.RegularChart) (x : F.SpaceTime) {s : ℝ} (hs : s ∈ φ.openTimes)
    (hsx : s < x.time),
    Measure.comap (φ.slice ⟨s, hs.1⟩)
        (F.kernel ⟨s, φ.times_subset hs.1⟩ x.time hsx.le x.point) =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)).withDensity
        fun p => ENNReal.ofReal (K x (φ.toSpaceTime (p, ⟨s, hs.1⟩)))
  /-- `K(x;·)` is smooth on `R_{<𝔱(x)}`, in every chart. -/
  smooth : ∀ (φ : F.RegularChart) (x : F.SpaceTime),
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × φ.Carrier => φ.chartValue (K x) q.1 q.2)
      ({s | s ∈ φ.openTimes ∧ s < x.time} ×ˢ univ)
  /-- `K` is continuous on its domain. -/
  continuousOn : ContinuousOn (fun z : F.SpaceTime × F.SpaceTime => K z.1 z.2)
    {z | z.2 ∈ F.regularPart ∧ (z.2.time : ℝ) < z.1.time}
  /-- `x ↦ K(x;·)` is continuous in `C^∞_loc` on charts of positive dimension: every mixed jet
  converges uniformly on every chart cylinder. -/
  cinftyLoc : ∀ (C : F.ChartCylinder) {r : ℝ}, r < C.radius → ∀ x₀ : F.SpaceTime,
    C.τ₂ < x₀.time → ∀ k m : ℕ,
    TendstoUniformlyOn
      (fun x (p : ℝ × C.chart.Coord) => mixedJet (-C.τ₁) (-C.τ₀) k m
        (reflectedChart (I := 𝓡 C.chart.dim) C.center (C.chart.chartValue (K x))) p.1 p.2)
      (fun p => mixedJet (-C.τ₁) (-C.τ₀) k m
        (reflectedChart (I := 𝓡 C.chart.dim) C.center (C.chart.chartValue (K x₀))) p.1 p.2)
      (𝓝 x₀) (Icc (-C.τ₁) (-C.τ₀) ×ˢ closedBall C.ballCenter r)
  /-- `x ↦ K(x;·)` is continuous in `C^∞_loc` on zero-dimensional charts: every time derivative
  converges uniformly on every admissible window. -/
  cinftyLocZeroDim : ∀ (φ : F.RegularChart), φ.dim = 0 → ∀ {c d : ℝ}, c ∈ φ.openTimes →
    d ∈ φ.openTimes → c ≤ d → ∀ (q : φ.Carrier) (x₀ : F.SpaceTime), d < x₀.time → ∀ k : ℕ,
    TendstoUniformlyOn
      (fun x τ => iteratedDerivWithin k (fun σ => φ.chartValue (K x) σ q) (Icc c d) τ)
      (fun τ => iteratedDerivWithin k (fun σ => φ.chartValue (K x₀) σ q) (Icc c d) τ)
      (𝓝 x₀) (Icc c d)

/-- **Journal Definition 9.14: the heat kernel on a metric flow**: a function with all the
assertions of Theorem 9.12(f) encoded in `IsRegularPartHeatKernel`. -/
structure RegularPartHeatKernel (F : MetricFlow.{u} I) where
  /-- The function `K(x; y)`. -/
  toFun : F.SpaceTime → F.SpaceTime → ℝ
  /-- The assertions of Theorem 9.12(f). -/
  isRegularPartHeatKernel : IsRegularPartHeatKernel F toFun

variable {F : MetricFlow.{u} I}

/-- **Journal Theorem 9.12(f), the first two sentences.** For a metric flow over a left-open
interval, the function `regularPartHeatKernel` has all the encoded assertions, which are those of
the first two sentences of Theorem 9.12(f): it is nonnegative, `dν_{x;s} = K(x;·) dg_s` on `R_s`,
`K(x;·)` is smooth on `R_{<𝔱(x)}`, `K` is continuous, and `x ↦ K(x;·)` is continuous in
`C^∞_loc`. The last two sentences of (f), joint smoothness of `K` on `R × R` and the heat-flow
property of `K(·; y)`, are not encoded. -/
theorem isRegularPartHeatKernel_regularPartHeatKernel (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) : IsRegularPartHeatKernel F F.regularPartHeatKernel where
  nonneg _ _ hy hyx := regularPartHeatKernel_nonneg hI hIl hy hyx
  density φ x _ hs hsx := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl φ x hs hsx
  smooth φ x := contMDiffOn_regularPartHeatKernel hI hIl φ x
  continuousOn := by
    rintro ⟨x, y⟩ ⟨hy, hyx⟩
    obtain ⟨n, hn⟩ := isRegularPoint_iff_exists_hasLocalDimension.1 hy
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact (continuousAt_regularPartHeatKernel_of_dim_eq_zero hI hIl hn hyx).continuousWithinAt
    · exact (continuousAt_regularPartHeatKernel hI hIl hpos hn hyx).continuousWithinAt
  cinftyLoc C _ hr x₀ hx₀ k m := C.tendstoUniformlyOn_mixedJet hI hIl hr hx₀ k m
  cinftyLocZeroDim φ h0 _ _ hc hd hcd q x₀ hx₀ k :=
    tendstoUniformlyOn_iteratedDerivWithin_of_dim_eq_zero hI hIl φ h0 hc hd hcd q hx₀ k

/-- **The heat kernel on a metric flow over a left-open interval** (journal Definition 9.14),
with the function `regularPartHeatKernel`. -/
def heatKernel (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) :
    F.RegularPartHeatKernel :=
  ⟨F.regularPartHeatKernel, isRegularPartHeatKernel_regularPartHeatKernel hI hIl⟩

/-- **Uniqueness of the heat kernel**: a function with the density and smoothness assertions of
Theorem 9.12(f) and `K ≥ 0` agrees with `regularPartHeatKernel` on the domain
`{(x;y) : y ∈ R, 𝔱(y) < 𝔱(x)}`. -/
theorem IsRegularPartHeatKernel.eq_regularPartHeatKernel (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {K : F.SpaceTime → F.SpaceTime → ℝ}
    (hK : IsRegularPartHeatKernel F K) {x y : F.SpaceTime} (hy : y ∈ F.regularPart)
    (hyx : (y.time : ℝ) < x.time) : K x y = F.regularPartHeatKernel x y := by
  obtain ⟨φ, hφ, ⟨p, s⟩, rfl⟩ := hy
  have hs : (s : ℝ) ∈ φ.openTimes := ⟨s.2, hφ⟩
  have hsx : (s : ℝ) < x.time := hyx
  have hcont : Continuous fun q : φ.Carrier => K x (φ.toSpaceTime (q, ⟨s, hs.1⟩)) := by
    have h1 := (hK.smooth φ x).continuousOn
    have h2 : ContinuousOn (fun q : φ.Carrier => φ.chartValue (K x) s q) univ :=
      h1.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun q _ => ⟨⟨hs, hsx⟩, mem_univ q⟩)
    refine continuousOn_univ.1 (h2.congr fun q _ => ?_)
    exact (φ.chartValue_of_mem _ hs.1 q).symm
  exact eq_regularPartHeatKernel_of_comap_eq_withDensity hI hIl φ x hs hsx hcont
    (fun q => hK.nonneg x _ (φ.isRegularPoint _ hs.2) hsx) (hK.density φ x hs hsx) p

/-- **Uniqueness of the heat kernel, bundled form**: two heat kernels agree on the domain. -/
theorem RegularPartHeatKernel.eq_of_mem (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (K₁ K₂ : F.RegularPartHeatKernel) {x y : F.SpaceTime}
    (hy : y ∈ F.regularPart) (hyx : (y.time : ℝ) < x.time) : K₁.toFun x y = K₂.toFun x y :=
  (K₁.isRegularPartHeatKernel.eq_regularPartHeatKernel hI hIl hy hyx).trans
    (K₂.isRegularPartHeatKernel.eq_regularPartHeatKernel hI hIl hy hyx).symm

end Bamler.MetricFlow

end
