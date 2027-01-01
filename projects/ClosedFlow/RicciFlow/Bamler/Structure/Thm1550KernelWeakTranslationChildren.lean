/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550KernelIdentityChildren
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingHessianSmall

/-! # Theorem 15.50 (iv), the weak translation identity, over five children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383. The frozen child
`Thm1550KernelWeakTranslationStatement E k` (`Thm1550KernelIdentityChildren.lean`, line 134) is
proved here over five named children.

## The route

The source flows `u^i` along `∇y^i_l` only to identify `∂_h u''^i|_{h=0}` with the heat flow of
`∇y^i_l · ∇u^i`; no flow is needed. With `U = P_{t₀,t₁} f` (heat flow of `f`),
`A = ∇y · ∇U` and `B = P_{t₀,t₁}(∇y · ∇f)`, one has `□ (A - B) = -2 ∇²y · ∇²U`,
`(A - B)(t₀) = 0`, so `∫ |A - B| dν_{t₁} ≤ (2 ∫∫ |∇²y|² dν)^{1/2} (∫ |∇f|² dν_{t₀})^{1/2}` (the
source's display). Since the row kernels converge only in `C⁰` (the kernel tie), the point
`x₁` is reached by testing also in `x₁` against `w` and integrating by parts on the `w` side.
The limit object is the **doubly tested pairing** (`thm1550ChartDoubleWeak`)
`DW(w, v) = ∫∫ (⟨∇y∞, ∇w⟩(q) v(p) + w(q) ⟨∇y∞, ∇v⟩(p)) K(c₁(q, s₁); c₀(p, s₀))`.

* `Thm1550KernelPointwiseOfDoubleWeakStatement` (generic metric flows): `DW(·, v) = 0` gives the
  pointwise identity at every `p₁` (integration by parts against harmonic `y₁`, Fubini, the
  fundamental lemma in `q`).
* `Thm1550RowDoubleWeakTieStatement` (rows): `DW` with the row kernels read through `D` tends to
  `DW` (the kernel tie, uniform on the compact `c₁(supp w) × c₀(supp v)`).
* `RicciFlowHeatHessianDefectStatement` (generic Ricci flow): the row pairing
  `thm1550HeatHessianDefectPair` is at most `Λ G₁ (2 ∫∫ |∇²y|² dν)^{1/2}`.
* `Thm1550RowTransplantRegularityStatement` (rows): the transplants `w ∘ ψ⁻¹`, `v ∘ ψ⁻¹`
  (`thm1550Transplant`) are eventually smooth, dominated by the conjugate kernel and have
  bounded gradient.
* `Thm1550RowTransplantConvergenceStatement` (rows): the row-kernel `DW` minus the row pairing
  of the transplants tends to `0` (change of variables through the slice maps, `C²` convergence
  of `y` and of the metrics, `Δy∞ = 0`).

Proved here: `thm1550ChartDoubleWeak_eq_zero_of_children` (`DW = 0`, with Prop 12.21 in the form
`LimitRow.eventually_hessian_lintegral_le`), and the glue
`thm1550KernelWeakTranslation_of_children`. No localisation is needed: the two chart slices lie
in `ℛ_{(a,0)} ⊆ ℛ*` (`limitRowRegularStar`), so every compact set of them lies eventually in one
domain of `D`. The shared generic `RicciFlowHeatTranslationDefectStatement` (time translation,
Ricci energy) does not serve: here the translation is spatial and the energy is the Hessian
energy of `y`; the new generic child is its analogue.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## The quantities -/

/-- **The doubly tested pairing** in two regular charts, against a kernel `Kf`:
`∫_q ∫_p (⟨∇y₁, ∇w⟩(q) v(p) + w(q) ⟨∇y₀, ∇v⟩(p)) Kf(q, p) dg_{s₀}(p) dg_{s₁}(q)`. -/
def thm1550ChartDoubleWeak {I : Set ℝ} {F : MetricFlow.{u} I} (c₁ c₀ : F.RegularChart)
    (s₁ s₀ : ℝ) (y₁ w : c₁.Carrier → ℝ) (y₀ v : c₀.Carrier → ℝ)
    (Kf : c₁.Carrier → c₀.Carrier → ℝ) : ℝ :=
  ∫ q, ∫ p, ((c₁.metric s₁).inner q (gradientFun (c₁.metric s₁) y₁ q)
        (gradientFun (c₁.metric s₁) w q) * v p +
      w q * (c₀.metric s₀).inner p (gradientFun (c₀.metric s₀) y₀ p)
        (gradientFun (c₀.metric s₀) v p)) * Kf q p
    ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)
    ∂riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)

open scoped Classical in
/-- The transplant `w ∘ m⁻¹` of `w` through `m` on `S`, extended by `0`. -/
def thm1550Transplant {N P : Type*} (m : N → P) (S : Set N) (w : N → ℝ) : P → ℝ :=
  fun x => if h : ∃ q ∈ S, m q = x then w h.choose else 0

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The row pairing of the Hessian defect.** For a time-dependent `y`, test functions `e`, `f`
and times `t₀ < t₁`, with `U = P_{t₀,t₁} f`:
`∫ ((⟨∇e, ∇y⟩ + e Δy) U + e P_{t₀,t₁}(⟨∇y, ∇f⟩)) dg_{t₁}`. By the divergence theorem it is
`-∫ e (⟨∇y, ∇U⟩ - P_{t₀,t₁}(⟨∇y, ∇f⟩)) dg_{t₁}`. -/
def thm1550HeatHessianDefectPair [NeZero (Module.finrank ℝ E)] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M) (y : ℝ → M → ℝ)
    (e f : M → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  ∫ x, (((g t₁).inner x (gradientFun (g t₁) e x) (gradientFun (g t₁) (y t₁) x) +
          e x * sliceLaplacian g t₁ (y t₁) x) * kernelEvolution g K t₀ f t₁ x +
      e x * kernelEvolution g K t₀
        (fun z => (g t₀).inner z (gradientFun (g t₀) (y t₀) z) (gradientFun (g t₀) f z)) t₁ x)
    ∂sliceVolume g t₁

section Maps

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- The slice map `q ↦ ψ_i(c(q, s))` of the glued maps through a regular chart. -/
def thm1550SliceMap (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) (i : ℕ)
    (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ c.times) : c.Carrier → (Z (φ i)).M :=
  fun q => D.map i (c.toSpaceTime (q, ⟨s, hs⟩))

/-- The row kernel read through the glued maps on two chart slices:
`(q, p) ↦ K_i(ψ_i c₁(q, s₁), T_i + s₁; ψ_i c₀(p, s₀), T_i + s₀)`. -/
def thm1550RowChartKernel (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) (i : ℕ)
    {c₁ c₀ : R.flow.RegularChart} {s₁ s₀ : ℝ} (h₁ : s₁ ∈ c₁.times) (h₀ : s₀ ∈ c₀.times) :
    c₁.Carrier → c₀.Carrier → ℝ :=
  fun q p => (Z (φ i)).K (thm1550SliceMap D i c₁ h₁ q) ((Z (φ i)).T + s₁)
    (thm1550SliceMap D i c₀ h₀ p) ((Z (φ i)).T + s₀)

end Maps

/-! ## The children -/

/-- **Child (generic metric flows): pointwise from doubly tested.** For a metric flow over a
left-open interval, regular charts `c₁`, `c₀`, interior chart times `s₀ < s₁ < T ∈ I`, smooth
`y₁`, `y₀` with `Δy₁ = 0`, and a test function `v`: if `DW(w, v) = 0` for every test function `w`
on `c₁`, then at every `p₁`
`∫ v(p) ⟨∇_q K(c₁(q, s₁); c₀(p, s₀))|_{p₁}, ∇y₁(p₁)⟩ dg_{s₀}`
`= ∫ ⟨∇y₀, ∇v⟩ K(x₁; c₀(·, s₀)) dg_{s₀}`.

*Route (250–350 lines).* `G(q, p) = K(c₁(q, s₁); c₀(p, s₀))` is smooth on `c₁ × c₀`
(`contMDiffOn_regularPartHeatKernel_chartProd`, as in `regularPartKernelLeftGradientRegularity`).
For each `p`, `parallelFieldIntegrationByParts` (harmonic `y₁`, `K := G(·, p)`) gives
`∫_q ⟨∇y₁, ∇w⟩ G(·, p) = -∫_q w ⟨∇_q G, ∇y₁⟩`; Fubini (compactly supported continuous integrands
on `c₁ × c₀`) turns `DW(w, v) = 0` into `∫_q w(q) (B(q) - ∫_p v(p) ⟨∇_q G(q, p), ∇y₁(q)⟩) = 0`,
`B(q) = ∫_p ⟨∇y₀, ∇v⟩ G(q, p)`; both terms are continuous in `q` (parametric integrals of jointly
continuous functions with compact support in `p`), so `eq_zero_of_forall_integral_mul_eq_zero`
gives the identity at every `q`, in particular at `p₁`.

*Truth check.* Signs: in `ℝ` with `K(x₁; x₀) = k(x₁ - x₀)`, `y = x`:
`DW = -∫∫ w(q) v(p) (k'(q - p) - k'(q - p)) = 0`, and both sides of the conclusion are
`∫ v(p) k'(x₁ - p) dp`. No hypothesis on `y₀` beyond smoothness is needed; `T` keeps the pair
in the domain of joint smoothness. Verdict: true; generic. -/
def Thm1550KernelPointwiseOfDoubleWeakStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
    ∀ (c₁ c₀ : F.RegularChart) (s₁ s₀ T : ℝ) (h₁ : s₁ ∈ interior c₁.times)
      (h₀ : s₀ ∈ interior c₀.times), T ∈ I → s₁ < T → s₀ < s₁ →
    ∀ (y₁ : c₁.Carrier → ℝ) (y₀ : c₀.Carrier → ℝ),
      ContMDiff (𝓡 c₁.dim) 𝓘(ℝ, ℝ) ∞ y₁ → ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ y₀ →
      (∀ q, laplacian (LeviCivita (c₁.metric s₁)) (c₁.metric s₁) y₁ q = 0) →
    ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
      (∀ w : c₁.Carrier → ℝ, ContMDiff (𝓡 c₁.dim) 𝓘(ℝ, ℝ) ∞ w → HasCompactSupport w →
        thm1550ChartDoubleWeak c₁ c₀ s₁ s₀ y₁ w y₀ v (fun q p => F.regularPartHeatKernel
          (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))
          (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) = 0) →
      ∀ p₁ : c₁.Carrier,
        ∫ p, v p * (c₁.metric s₁).inner p₁
            (gradientFun (c₁.metric s₁) (fun q => F.regularPartHeatKernel
              (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))
              (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) p₁)
            (gradientFun (c₁.metric s₁) y₁ p₁)
          ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) =
        ∫ p, (c₀.metric s₀).inner p (gradientFun (c₀.metric s₀) y₀ p)
            (gradientFun (c₀.metric s₀) v p) *
            F.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
              (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))
          ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)

variable (E) in
/-- **Child (rows): the doubly tested pairing with the row kernels converges.** With the
binders of `Thm1550KernelWeakTranslationStatement` that concern the maps (no splitting maps):
for any smooth `y₁`, `y₀` and test functions `w`, `v` on the two chart slices (in `ℛ_{(a,0)}`),
`DW(w, v)` against `K_{φ(ξ k)} ∘ (ψ_{ξ k}, ψ_{ξ k})` tends to `DW(w, v)` against `K`.

*Route (120–180 lines).* `ℛ_{(a,0)} ⊆ ℛ*` (`thm1550Reg_subset_limitRowStar`,
`limitRowRegularStar`); the compact `{(c₁(q, s₁), c₀(p, s₀)) : q ∈ supp w, p ∈ supp v}` lies in
`ℛ* × ℛ*` with `s₀ < s₁`, so the kernel tie gives uniform convergence there (along `ξ k → ∞`);
the coefficient `a(q, p)` is continuous with support in `supp w × supp v`, and
`|DW_k - DW| ≤ ε (∫ |⟨∇y₁, ∇w⟩| ∫ |v| + ∫ |w| ∫ |⟨∇y₀, ∇v⟩|)` as in
`tendsto_integral_mul_of_tendstoUniformlyOn_tsupport`; the row integrands are continuous for
large `k` (`slice_smooth` on `domain (ξ k)`, which eventually contains the compact).

*Truth check.* The integrands vanish off a fixed compact; on it the row kernels converge
uniformly. Not vacuous (constant rows `ℝ^k × N` with the identity maps). Verdict: true. -/
def Thm1550RowDoubleWeakTieStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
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
        (ξ : ℕ → ℕ), StrictMono ξ → D.Thm1550KernelTie →
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ c₁.times) (h₀ : s₀ ∈ c₀.times),
        s₀ < s₁ → (∀ p, c₁.toSpaceTime (p, ⟨s₁, h₁⟩) ∈ thm1550Reg R.flow a) →
        (∀ p, c₀.toSpaceTime (p, ⟨s₀, h₀⟩) ∈ thm1550Reg R.flow a) →
        ∀ (y₁ w : c₁.Carrier → ℝ) (y₀ v : c₀.Carrier → ℝ),
          ContMDiff (𝓡 c₁.dim) 𝓘(ℝ, ℝ) ∞ y₁ → ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ y₀ →
          ContMDiff (𝓡 c₁.dim) 𝓘(ℝ, ℝ) ∞ w → HasCompactSupport w →
          ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          Tendsto (fun j => thm1550ChartDoubleWeak c₁ c₀ s₁ s₀ y₁ w y₀ v
              (thm1550RowChartKernel D (ξ j) h₁ h₀)) atTop
            (𝓝 (thm1550ChartDoubleWeak c₁ c₀ s₁ s₀ y₁ w y₀ v
              (fun q p => R.flow.regularPartHeatKernel (c₁.toSpaceTime (q, ⟨s₁, h₁⟩))
                (c₀.toSpaceTime (p, ⟨s₀, h₀⟩)))))

variable (E) in
/-- **Child (generic Ricci flow): the Hessian defect of a heat flow.** Source: proof of
Theorem 15.50, TeX lines 5367–5378 (`□ ∂_h u'' = 0`, `□ (∇y · ∇u'') = -2 ∇²y · ∇²u''` and the
displayed three-line estimate). Let `g` be a Ricci flow on a compact manifold over `J ⊇ [a, T]`,
`K` its heat kernel on `[a, T]`, `ν_t = K(p, T; ·, t) dg_t`, `y` a smooth solution of the heat
equation on `[t₀, t₁]`, `a ≤ t₀ < t₁ < T`, `e`, `f` smooth with `|e| ≤ Λ K(p, T; ·, t₁)` and
`|∇f|_{g_{t₀}} ≤ G₁`. Then `|thm1550HeatHessianDefectPair g K y e f t₀ t₁| ≤ Λ G₁ √(2 E)`,
`E = ∫_{t₀}^{t₁} ∫ |∇²y|² dν_t dt`.

*Route (300–400 lines; split if longer).* (i) Divergence theorem on the closed manifold:
the pairing is `-∫ e (A - B) dg_{t₁}`, `A = ⟨∇y, ∇U⟩`, `U = P_{t₀,·} f`, `B = P_{t₀,·}(⟨∇y, ∇f⟩)`.
(ii) Polarizing the Bochner identity `□ |∇u|² = -2 |∇²u|²` for heat flows under Ricci flow
(`heatMetricDefect`, `kernelHeatHessianEnergy`, `BochnerComponents.lean`) over `y ± U`:
`□ A = -2 ⟨∇²y, ∇²U⟩`; `□ B = 0`; `(A - B)(t₀) = 0`. (iii) Duhamel and reproduction:
`∫ |A - B| dν_{t₁} ≤ 2 ∫∫ |∇²y| |∇²U| dν`, Cauchy–Schwarz, and
`∫∫ |∇²U|² dν ≤ ½ ∫ |∇f|² dν_{t₀} ≤ ½ G₁²` (`kernelHeatEnergy_sub_eq_integral_dissipation`).
(iv) `|∫ e (A - B) dg_{t₁}| ≤ Λ ∫ |A - B| dν_{t₁}`.

*Truth check.* Constant: `2 √E · G₁/√2 = G₁ √(2E)`. `e = 0` or `y` affine with `∇²y = 0`
(e.g. flat torus, `y` a coordinate is not global; take `M` any, `y` constant) gives `0 ≤ 0`.
Junk: `t₁ ≠ t₀` so `kernelEvolution` is the kernel integral; `t₁ < T` keeps `ν_{t₁}` a kernel
measure; `E ≠ ⊤` excludes the junk `toReal = 0`. Verdict: true; generic. -/
def RicciFlowHeatHessianDefectStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (J : Set ℝ) (K : KernelFunction M) (a T : ℝ)
    (p : M), RicciFlow.Geometry.Flow.IsRicciFlowOn g J → Icc a T ⊆ J →
    IsEvolvingHeatKernel g a T K →
    ∀ (y : ℝ → M → ℝ) (e f : M → ℝ) (Λ G₁ t₀ t₁ : ℝ),
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry y) (Icc t₀ t₁ ×ˢ univ) →
    (∀ t ∈ Icc t₀ t₁, ∀ x, HasDerivWithinAt (fun s => y s x) (sliceLaplacian g t (y t) x)
      (Icc t₀ t₁) t) →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ e → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    0 ≤ Λ → 0 ≤ G₁ → a ≤ t₀ → t₀ < t₁ → t₁ < T →
    (∀ x, |e x| ≤ Λ * K p T x t₁) →
    (∀ z, (g t₀).inner z (gradientFun (g t₀) f z) (gradientFun (g t₀) f z) ≤ G₁ ^ 2) →
    (∫⁻ t in Icc t₀ t₁, ∫⁻ x, ENNReal.ofReal (normSq0S (g t) x 2 (hessTensorAt (g t) (y t) x))
      ∂conjugateKernelMeasure g K T p t) ≠ ⊤ →
    |thm1550HeatHessianDefectPair g K y e f t₀ t₁| ≤
      Λ * G₁ * Real.sqrt (2 * (∫⁻ t in Icc t₀ t₁, ∫⁻ x,
        ENNReal.ofReal (normSq0S (g t) x 2 (hessTensorAt (g t) (y t) x))
        ∂conjugateKernelMeasure g K T p t).toReal)

variable (E) in
/-- **Child (rows): regularity and bounds of the transplants.** With the binders concerning the
maps: for test functions `w`, `v` on the two chart slices (in `ℛ_{(a,0)}`) there are `Λ, G₁ ≥ 0`
such that eventually the transplants `e_k = w ∘ ψ⁻¹`, `f_k = v ∘ ψ⁻¹` through the slice maps
`ψ_{ξ k} c₁(·, s₁)`, `ψ_{ξ k} c₀(·, s₀)` (`thm1550Transplant` on `supp w`, `supp v`) are smooth,
`|e_k| ≤ Λ K_k(p_k, T_k; ·, T_k + s₁)` and `|∇f_k|_{g_k(T_k + s₀)} ≤ G₁`.

*Route (250–300 lines).* For large `k` the compacts `c₁(supp w, s₁)`, `c₀(supp v, s₀)` and
compact neighbourhoods of them lie in `domain (ξ k)` (`exhausts`); there the slice maps are
smooth (`slice_smooth`), injective (`injOn`, same time) and, by the `C⁰` convergence of the
pulled-back metrics (`slice_metric`) and `c.dim = dim E` (`dim_eq`), local diffeomorphisms
(inverse function theorem in charts); so near each point of the image the transplant is `w`
composed with a smooth local inverse, and it vanishes on the open complement of the compact
image. Domination: `|e_k| ≤ sup |w|` and `K_k(p_k, T_k; ψ c₁(q, s₁), T_k + s₁) ≥ c > 0` on
`supp w` (`density_lower`, `σ = 0`); `Λ = sup |w| / c`. Gradient: `|∇f_k|²(ψ x) = |∇v|²` in the
pulled-back metric, `≤ 2 sup |∇v|²_{g∞}` eventually (`slice_metric`); `0` off the image.

*Truth check.* Well defined: the slice maps are injective on the supports for large `k`, so
`h.choose` is the unique preimage. The quantifier order (`Λ, G₁` before `k`) matches the floors
chosen before `k`. Verdict: true. -/
def Thm1550RowTransplantRegularityStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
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
        (ξ : ℕ → ℕ), StrictMono ξ →
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ c₁.times) (h₀ : s₀ ∈ c₀.times),
        s₀ < s₁ → (∀ p, c₁.toSpaceTime (p, ⟨s₁, h₁⟩) ∈ thm1550Reg R.flow a) →
        (∀ p, c₀.toSpaceTime (p, ⟨s₀, h₀⟩) ∈ thm1550Reg R.flow a) →
        ∀ (w : c₁.Carrier → ℝ) (v : c₀.Carrier → ℝ),
          ContMDiff (𝓡 c₁.dim) 𝓘(ℝ, ℝ) ∞ w → HasCompactSupport w →
          ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∃ Λ G₁ : ℝ, 0 ≤ Λ ∧ 0 ≤ G₁ ∧ ∀ᶠ j in atTop,
            ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
              (thm1550Transplant (thm1550SliceMap D (ξ j) c₁ h₁) (tsupport w) w) ∧
            ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
              (thm1550Transplant (thm1550SliceMap D (ξ j) c₀ h₀) (tsupport v) v) ∧
            (∀ x, |thm1550Transplant (thm1550SliceMap D (ξ j) c₁ h₁) (tsupport w) w x| ≤
              Λ * (Z (φ (ξ j))).K (Z (φ (ξ j))).p (Z (φ (ξ j))).T x ((Z (φ (ξ j))).T + s₁)) ∧
            ∀ z, ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s₀)).inner z
              (gradientFun ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s₀))
                (thm1550Transplant (thm1550SliceMap D (ξ j) c₀ h₀) (tsupport v) v) z)
              (gradientFun ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s₀))
                (thm1550Transplant (thm1550SliceMap D (ξ j) c₀ h₀) (tsupport v) v) z) ≤
              G₁ ^ 2

variable (E) in
/-- **Child (rows): the transplanted row pairing approximates the row doubly tested pairing.**
With all binders of `Thm1550KernelWeakTranslationStatement`: for test functions `w`, `v` on the
two chart slices, `DW(w, v)` (coefficients from `y∞_l`, row kernels through `ψ_{ξ k}`) minus
the row pairing `thm1550HeatHessianDefectPair` of `y^{φ(ξ k)}_l` and the transplants
`e_k = w ∘ ψ⁻¹`, `f_k = v ∘ ψ⁻¹` between the times `T_k + s₀`, `T_k + s₁` tends to `0`.

*Route (350–400 lines).* For large `k` the slice maps `m₁ = ψ c₁(·, s₁)`, `m₀ = ψ c₀(·, s₀)`
are isometries from the pulled-back metrics onto open sets containing the supports of `e_k`,
`f_k` (as in `Thm1550RowTransplantRegularityStatement`), so with the Jacobians `J₁, J₀ → 1`
uniformly on the supports (`slice_metric`, `C⁰`):
`∫ (⟨∇e, ∇y⟩ + e Δy) U dg = ∫_q (⟨∇w, ∇(y ∘ m₁)⟩ + w Δ(y ∘ m₁))_{m₁^* g} (U ∘ m₁) J₁ dg∞`,
`U(m₁ q) = ∫_p K_k(m₁ q; m₀ p) v(p) J₀(p) dg∞(p)` (`riemannianVolumeMeasure_map_of_injective_
local_isometry`), and similarly for the `B` term with `⟨∇(y ∘ m₀), ∇v⟩_{m₀^* g}`. The `C²`
convergence of `y ∘ m` to `y∞` (`Thm1550Converges`, second clause) and of the metrics
(`slice_metric`, `p = 1`) makes the coefficients converge uniformly on the supports; the
`Δ(y ∘ m₁)` term tends to `Δy∞ = 0` (`Thm1550Hessian`); the row kernels are uniformly bounded
on the compact of pairs (the kernel tie). Hence the difference tends to `0`.

*Truth check.* Signs: `DW` has `+⟨∇y, ∇w⟩ v` and `+w ⟨∇y, ∇v⟩`, matching the two terms of the
pairing. Uses only `Δy∞ = 0` among (i)–(iii). Not vacuous (constant rows). Verdict: true. -/
def Thm1550RowTransplantConvergenceStatement (k : ℕ) : Prop :=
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
      D.Thm1550KernelTie →
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ c₁.times) (h₀ : s₀ ∈ c₀.times),
        s₀ < s₁ → (∀ p, c₁.toSpaceTime (p, ⟨s₁, h₁⟩) ∈ thm1550Reg R.flow a) →
        (∀ p, c₀.toSpaceTime (p, ⟨s₀, h₀⟩) ∈ thm1550Reg R.flow a) →
        ∀ (l : Fin k) (w : c₁.Carrier → ℝ) (v : c₀.Carrier → ℝ),
          ContMDiff (𝓡 c₁.dim) 𝓘(ℝ, ℝ) ∞ w → HasCompactSupport w →
          ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          Tendsto (fun j =>
            thm1550ChartDoubleWeak c₁ c₀ s₁ s₀ (fun q => yinf l (c₁.toSpaceTime (q, ⟨s₁, h₁⟩)))
              w (fun q => yinf l (c₀.toSpaceTime (q, ⟨s₀, h₀⟩))) v
              (thm1550RowChartKernel D (ξ j) h₁ h₀) -
            thm1550HeatHessianDefectPair (Z (φ (ξ j))).S.base.metric (Z (φ (ξ j))).K
              (y (φ (ξ j)) l)
              (thm1550Transplant (thm1550SliceMap D (ξ j) c₁ h₁) (tsupport w) w)
              (thm1550Transplant (thm1550SliceMap D (ξ j) c₀ h₀) (tsupport v) v)
              ((Z (φ (ξ j))).T + s₀) ((Z (φ (ξ j))).T + s₁)) atTop (𝓝 0)

/-! ## The doubly tested identity -/

/-- A tolerance `e ∈ (0, 1)`, `e ≤ ε`, whose splitting band `[T - e⁻¹, T - e]` contains
`[T + s₀, T + s₁]` with room on the left. -/
theorem thm1550KWT_exists_band {s₀ s₁ ε : ℝ} (h01 : s₀ < s₁) (hs₁ : s₁ < 0) (hε : 0 < ε) :
    ∃ e : ℝ, e ∈ Ioo (0 : ℝ) 1 ∧ -e⁻¹ < s₀ ∧ s₁ ≤ -e ∧ e ≤ ε := by
  have hs₀ : 0 < 1 - s₀ := by linarith
  set e : ℝ := min (min (1 / 2) (-s₁)) (min (1 / (1 - s₀)) ε) with hedef
  have he : 0 < e := lt_min (lt_min (by norm_num) (by linarith)) (lt_min (by positivity) hε)
  have he1 : e ≤ 1 / (1 - s₀) := (min_le_right _ _).trans (min_le_left _ _)
  have hinv : 1 - s₀ ≤ e⁻¹ := by
    have h := one_div_le_one_div_of_le he he1
    rwa [one_div_one_div, one_div] at h
  refine ⟨e, ⟨he, ?_⟩, by linarith, ?_, (min_le_right _ _).trans (min_le_right _ _)⟩
  · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  · have h : e ≤ -s₁ := (min_le_left _ _).trans (min_le_right _ _)
    linarith

/-- **The doubly tested identity `DW(w, v) = 0`** over the four row/generic children: the row
pairings tend to `DW` (the tie), differ from the transplanted row pairings by `o(1)`, and those
are bounded by `Λ G₁ √(2 E_k)` with the Hessian energies `E_k → 0` (Prop 12.21,
`LimitRow.eventually_hessian_lintegral_le`). -/
theorem thm1550ChartDoubleWeak_eq_zero_of_children {k : ℕ}
    (hKT : Thm1550RowDoubleWeakTieStatement.{u} E)
    (hG : RicciFlowHeatHessianDefectStatement.{u} E)
    (hTrS : Thm1550RowTransplantRegularityStatement.{u} E)
    (hTrC : Thm1550RowTransplantConvergenceStatement.{u} E k)
    [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    {y : ∀ i, Fin k → ℝ → (Z i).M → ℝ}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hy : ∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ j, (Z (φ (j + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}
    (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
    {ξ : ℕ → ℕ} (hξ : StrictMono ξ) {yinf : Fin k → R.flow.SpaceTime → ℝ}
    (hconv : Thm1550Converges D y ξ yinf) (hgram : Thm1550Gram R.flow a yinf)
    (hhess : Thm1550Hessian R.flow a yinf) (htime : Thm1550TimeInvariant R.flow a yinf)
    (htie : D.Thm1550KernelTie)
    (c₁ c₀ : R.flow.RegularChart) {s₁ s₀ : ℝ} (h₁ : s₁ ∈ c₁.times) (h₀ : s₀ ∈ c₀.times)
    (h01 : s₀ < s₁) (hs₁0 : s₁ < 0)
    (hpts₁ : ∀ p, c₁.toSpaceTime (p, ⟨s₁, h₁⟩) ∈ thm1550Reg R.flow a)
    (hpts₀ : ∀ p, c₀.toSpaceTime (p, ⟨s₀, h₀⟩) ∈ thm1550Reg R.flow a) (l : Fin k)
    {w : c₁.Carrier → ℝ} (hw : ContMDiff (𝓡 c₁.dim) 𝓘(ℝ, ℝ) ∞ w) (hwc : HasCompactSupport w)
    {v : c₀.Carrier → ℝ} (hv : ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v)
    (hvc : HasCompactSupport v) :
    thm1550ChartDoubleWeak c₁ c₀ s₁ s₀ (fun q => yinf l (c₁.toSpaceTime (q, ⟨s₁, h₁⟩))) w
      (fun q => yinf l (c₀.toSpaceTime (q, ⟨s₀, h₀⟩))) v
      (fun q p => R.flow.regularPartHeatKernel (c₁.toSpaceTime (q, ⟨s₁, h₁⟩))
        (c₀.toSpaceTime (p, ⟨s₀, h₀⟩))) = 0 := by
  obtain ⟨hsm₁, -⟩ := hconv.2 c₁ s₁ h₁ hpts₁
  obtain ⟨hsm₀, -⟩ := hconv.2 c₀ s₀ h₀ hpts₀
  have hR := hKT Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ htie c₁ c₀ s₁ s₀ h₁ h₀ h01
    hpts₁ hpts₀ _ w _ v (hsm₁ l) (hsm₀ l) hw hwc hv hvc
  obtain ⟨Λ, G₁, hΛ, hG₁, hev⟩ := hTrS Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ
    c₁ c₀ s₁ s₀ h₁ h₀ h01 hpts₁ hpts₀ w v hw hwc hv hvc
  have hdiff := hTrC Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
    hhess htime htie c₁ c₀ s₁ s₀ h₁ h₀ h01 hpts₁ hpts₀ l w v hw hwc hv hvc
  have hφξ : StrictMono fun j => φ (ξ j) := hZ.1.comp hξ
  have hlimX : Tendsto (fun j => (Z (φ (ξ j))).tolerance) atTop (𝓝 0) :=
    hlim.comp hφξ.tendsto_atTop
  have hs₀0 : s₀ < 0 := h01.trans hs₁0
  -- the Hessian energies of the rows on `[T + s₀, T + s₁]`
  set En : ℕ → ℝ≥0∞ := fun j =>
    ∫⁻ t in Icc ((Z (φ (ξ j))).T + s₀) ((Z (φ (ξ j))).T + s₁), ∫⁻ x,
      ENNReal.ofReal (normSq0S ((Z (φ (ξ j))).S.base.metric t) x 2
        (hessTensorAt ((Z (φ (ξ j))).S.base.metric t) (y (φ (ξ j)) l t) x))
      ∂conjugateKernelMeasure (Z (φ (ξ j))).S.base.metric (Z (φ (ξ j))).K (Z (φ (ξ j))).T
        (Z (φ (ξ j))).p t with hEn
  have hEle : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, En j ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨e, he, he₀, he₁, heε⟩ := thm1550KWT_exists_band h01 hs₁0 hε
    filter_upwards [LimitRow.eventually_hessian_lintegral_le (X := fun j => Z (φ (ξ j)))
      (y := fun j => y (φ (ξ j))) hlimX (fun j => hy (φ (ξ j))) he he₀ he₁] with j hj
    exact (hj l).trans (ENNReal.ofReal_le_ofReal heε)
  have hE : Tendsto En atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact Eventually.of_forall fun _ => le_top
    · have h := hEle ε.toReal (ENNReal.toReal_pos hε.ne' hεt)
      rwa [ENNReal.ofReal_toReal hεt] at h
  have hEr : Tendsto (fun j => (En j).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE
    rwa [ENNReal.toReal_zero] at h
  -- eventually `[T + s₀, T + s₁]` lies in the splitting band
  have hband : ∀ᶠ j in atTop,
      splittingStart (Z (φ (ξ j))).T (Z (φ (ξ j))).tolerance 1 ≤ (Z (φ (ξ j))).T + s₀ ∧
      (Z (φ (ξ j))).T + s₁ ≤ splittingEnd (Z (φ (ξ j))).T (Z (φ (ξ j))).tolerance 1 := by
    obtain ⟨e, he, he₀, he₁, -⟩ := thm1550KWT_exists_band h01 hs₁0 one_pos
    filter_upwards [hlimX.eventually (ge_mem_nhds he.1)] with j hj
    have hpos := (Z (φ (ξ j))).tolerance_mem.1
    have hinv : e⁻¹ ≤ (Z (φ (ξ j))).tolerance⁻¹ := inv_anti₀ hpos hj
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    constructor <;> linarith
  -- the generic estimate on each row
  have hbound : ∀ᶠ j in atTop,
      |thm1550HeatHessianDefectPair (Z (φ (ξ j))).S.base.metric (Z (φ (ξ j))).K
          (y (φ (ξ j)) l)
          (thm1550Transplant (thm1550SliceMap D (ξ j) c₁ h₁) (tsupport w) w)
          (thm1550Transplant (thm1550SliceMap D (ξ j) c₀ h₀) (tsupport v) v)
          ((Z (φ (ξ j))).T + s₀) ((Z (φ (ξ j))).T + s₁)| ≤
        Λ * G₁ * Real.sqrt (2 * (En j).toReal) := by
    filter_upwards [hev, hband, hEle 1 one_pos] with j ⟨hes, hfs, hdom, hgrad⟩ ⟨hb₀, hb₁⟩ hE1
    have hsub : Icc ((Z (φ (ξ j))).T + s₀) ((Z (φ (ξ j))).T + s₁) ⊆
        Icc (splittingStart (Z (φ (ξ j))).T (Z (φ (ξ j))).tolerance 1)
          (splittingEnd (Z (φ (ξ j))).T (Z (φ (ξ j))).tolerance 1) :=
      Icc_subset_Icc hb₀ hb₁
    exact hG (Z (φ (ξ j))).M (Z (φ (ξ j))).S.base.metric (Z (φ (ξ j))).D.carrier
      (Z (φ (ξ j))).K (splittingStart (Z (φ (ξ j))).T (Z (φ (ξ j))).tolerance 1)
      (Z (φ (ξ j))).T (Z (φ (ξ j))).p (Z (φ (ξ j))).flow (Z (φ (ξ j))).window
      (Z (φ (ξ j))).heatKernel (y (φ (ξ j)) l) _ _ Λ G₁ ((Z (φ (ξ j))).T + s₀)
      ((Z (φ (ξ j))).T + s₁) (((hy (φ (ξ j))).smooth l).mono (prod_mono hsub subset_rfl))
      (fun t ht x => ((hy (φ (ξ j))).heat l t (hsub ht) x).mono hsub) hes hfs hΛ hG₁ hb₀
      (by linarith) (by linarith) hdom hgrad (lt_of_le_of_lt hE1 ENNReal.ofReal_lt_top).ne
  have hW : Tendsto (fun j =>
      thm1550HeatHessianDefectPair (Z (φ (ξ j))).S.base.metric (Z (φ (ξ j))).K
        (y (φ (ξ j)) l)
        (thm1550Transplant (thm1550SliceMap D (ξ j) c₁ h₁) (tsupport w) w)
        (thm1550Transplant (thm1550SliceMap D (ξ j) c₀ h₀) (tsupport v) v)
        ((Z (φ (ξ j))).T + s₀) ((Z (φ (ξ j))).T + s₁)) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun j => Λ * G₁ * Real.sqrt (2 * (En j).toReal)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun j => 2 * (En j).toReal) atTop (𝓝 0) := by
        simpa using hEr.const_mul 2
      have h := ((Real.continuous_sqrt.tendsto 0).comp h2).const_mul (Λ * G₁)
      simpa using h
    exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hbound) hlim0
  have hR0 := hdiff.add hW
  simp only [sub_add_cancel, zero_add] at hR0
  exact tendsto_nhds_unique hR hR0

/-! ## The glue -/

/-- **`Thm1550KernelWeakTranslationStatement` over its five children.** The chart times are
interior (`thm1550Reg_mem_interior_times`), `y∞_l` is smooth on the two slices and harmonic on
the slice of `c₁` (`∇²y∞ = 0`, `laplacian_eq_zero_of_hessTensorAt_eq_zero`; the chart dimension
from `ℛ ⊆ ℛ*`, `limitRowRegularStar`), the doubly tested identity holds for every `w`
(`thm1550ChartDoubleWeak_eq_zero_of_children`), and the pointwise child concludes. An empty
slice `c₀` makes both sides `0`. -/
theorem thm1550KernelWeakTranslation_of_children {k : ℕ}
    (hP : Thm1550KernelPointwiseOfDoubleWeakStatement.{u})
    (hKT : Thm1550RowDoubleWeakTieStatement.{u} E)
    (hG : RicciFlowHeatHessianDefectStatement.{u} E)
    (hTrS : Thm1550RowTransplantRegularityStatement.{u} E)
    (hTrC : Thm1550RowTransplantConvergenceStatement.{u} E k) :
    Thm1550KernelWeakTranslationStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie c₁ c₀ s₁ s₀ h₁ h₀ h01 hpts₁ hpts₀ l p₁ v hv hvc
  rcases isEmpty_or_nonempty c₀.Carrier with hE | ⟨⟨p₀⟩⟩
  · have h0 : riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) = 0 :=
      Measure.eq_zero_of_isEmpty _
    simp only [h0, integral_zero_measure]
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ R.times := by rw [hRt]; exact mem_Iic.2 le_rfl
  have hi₁ := thm1550Reg_mem_interior_times hRt c₁ h₁ p₁ (hpts₁ p₁)
  have hi₀ := thm1550Reg_mem_interior_times hRt c₀ h₀ p₀ (hpts₀ p₀)
  have hs₁0 : s₁ < 0 := (hpts₁ p₁).2.2
  have hstar := thm1550Reg_subset_limitRowStar (limitRowRegularStar E) hlim hZ hS hI hIn hcompat
  have hd : c₁.dim = Module.finrank ℝ E := D.dim_eq c₁ (p₁, ⟨s₁, h₁⟩) (hstar (hpts₁ p₁))
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c₁.dim))) :=
    ⟨by rw [finrank_euclideanSpace_fin, hd]; exact NeZero.ne _⟩
  obtain ⟨hsm₁, -⟩ := hconv.2 c₁ s₁ h₁ hpts₁
  obtain ⟨hsm₀, -⟩ := hconv.2 c₀ s₀ h₀ hpts₀
  have hlap : ∀ q, laplacian (LeviCivita (c₁.metric s₁)) (c₁.metric s₁)
      (fun q => yinf l (c₁.toSpaceTime (q, ⟨s₁, h₁⟩))) q = 0 := fun q =>
    laplacian_eq_zero_of_hessTensorAt_eq_zero _ (hsm₁ l) q (hhess c₁ s₁ h₁ hpts₁ l q)
  exact hP R.flow hRo hRl c₁ c₀ s₁ s₀ 0 hi₁ hi₀ h0 hs₁0 h01 _ _ (hsm₁ l) (hsm₀ l) hlap v hv hvc
    (fun w hw hwc => thm1550ChartDoubleWeak_eq_zero_of_children hKT hG hTrS hTrC hlim hy hZ hlt
      hS D hξ hconv hgram hhess htime htie c₁ c₀ h₁ h₀ h01 hs₁0 hpts₁ hpts₀ l hw hwc hv hvc) p₁

end RicciFlow.Bamler.Structure
