/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowSliceCoefficientChildren
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartCoordFormulaProof

/-! # Theorem 15.50 (iv): the two chart-local row children over coordinate children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383.

`Thm1550RowSliceGradientChartLocalStatement` and `Thm1550RowSliceLaplacianChartLocalStatement`
(`Thm1550RowSliceCoefficientChildren.lean`) are proved here over frozen children, following the
split (a) extraction / (b) identity / (c) analysis. Fix `q₀`, the chart `c' = chartAt q₀`, a
compact chart ball `K ⊆ c'.target` and `O = c'⁻¹(int K)` (`rscl_exists_chart_nbhd`). Write
`ψ_j = thm1550SliceMap D (ξ j) c hs`, `G_j(z)_ab = g_j(d(ψ_j ∘ c'⁻¹) e_a, d(ψ_j ∘ c'⁻¹) e_b)`
(`rsclRowG`), `G∞ = (c.metric s)(dc'⁻¹ e_a, dc'⁻¹ e_b)` (`rsclChartG`), `ỹ_j = y_j ∘ ψ_j ∘ c'⁻¹`
(`rsclRowY`) and `ỹ∞ = y∞ ∘ c'⁻¹`.

*Generic children (shared by both statements; any Riemannian `d`-manifold and atlas chart):*
* `RsclChartJetRegularStatement`: `(G∞, ∂G∞, ∂f̃, ∂²f̃)` is continuous on `c'.target` and
  `det G∞ ≠ 0` there;
* `RsclChartGradientIdentityStatement`: `⟨∇f, ∇h⟩ = G∞^{ab} ∂_a f̃ ∂_b h̃` (identity, limit);
* `RsclChartLaplacianZeroStatement`: `∇²f = 0` at `q` gives `rsclLap(G∞, ∂G∞, ∂f̃, ∂²f̃) = 0`.

*Row children:*
* `Thm1550RowSliceChartMetricC0Statement` (extraction, `C⁰` of `G`);
* `Thm1550RowSliceChartMetricC1Statement` (extraction, `C¹` of `G`);
* `Thm1550RowSliceChartSplitJetStatement` (extraction, `C²` of `ỹ`);
* `Thm1550RowSliceChartGradientIdentityStatement` (identity through `ψ_j ∘ c'⁻¹`);
* `Thm1550RowSliceChartLaplacianIdentityStatement` (Voss–Weyl through `ψ_j ∘ c'⁻¹`).

The analysis child (c) is proved: `rscl_eventually_abs_sub_le`
(`Thm1550RowSliceChartCoordFormulaProof.lean`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Coordinate data -/

/-- The coordinate Gram matrix `G(z)_ab = g(dc'⁻¹ e_a, dc'⁻¹ e_b)` of a metric in a chart. -/
def rsclChartG {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) : Fin d → Fin d → ℝ :=
  fun a b => sliceMetricCoord g c' (z, rsclE a, rsclE b)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Maps

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- The row coordinate Gram matrix `G_j(z)_ab = g_j(d(ψ_j ∘ c'⁻¹) e_a, d(ψ_j ∘ c'⁻¹) e_b)` at
time `T_j + s`. -/
def rsclRowG (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) (j : ℕ)
    (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ c.times)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (z : EuclideanSpace ℝ (Fin c.dim)) : Fin c.dim → Fin c.dim → ℝ :=
  fun a b => rowSliceMetricCoord ((Z (φ j)).S.base.metric ((Z (φ j)).T + s))
    (thm1550SliceMap D j c hs) c' (z, rsclE a, rsclE b)

/-- The row splitting map read in the chart: `ỹ_j = y_j(T_j + s) ∘ ψ_j ∘ c'⁻¹`. -/
def rsclRowY (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) {n : ℕ}
    (y : ∀ i, Fin n → ℝ → (Z i).M → ℝ) (j : ℕ) (l : Fin n) (c : R.flow.RegularChart) {s : ℝ}
    (hs : s ∈ c.times) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    EuclideanSpace ℝ (Fin c.dim) → ℝ :=
  fun z => y (φ j) l ((Z (φ j)).T + s) (thm1550SliceMap D j c hs (c'.symm z))

end Maps

/-! ## Generic children -/

/-- **Generic child (limit data are regular).** For a Riemannian `d`-manifold `(N, g)`, an atlas
chart `c'` and a smooth `f`, the jet `(G, ∂G, ∂f̃, ∂²f̃)`, `f̃ = f ∘ c'⁻¹`, is continuous on
`c'.target`, and `det G ≠ 0` there.

*Route.* `G` is smooth on the target (`lrgt_contDiffAt_chartMetricCoord`-style: the metric
read in the chart), hence so is `∂G`; `f̃` is smooth on the open target, so `∂f̃`, `∂²f̃` are
continuous there (`ContDiffOn.continuousOn_fderiv_of_isOpen`). `det G ≠ 0`: `dc'⁻¹` injective
and `g` positive definite, as in `ccb_chartGram_det_ne_zero`. About 120 lines.

*Refute note.* For `N = ℝᵈ`, `g` Euclidean, `c' = id`: `G = 1`. Verdict: true. -/
def RsclChartJetRegularStatement : Prop :=
  ∀ {d : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] (g : SmoothRiemannianMetric (𝓡 d) N),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N, ∀ f : N → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f →
      ContinuousOn (fun z => (rsclChartG g c' z, rsclDG (rsclChartG g c') z,
          rsclD1 (f ∘ c'.symm) z, rsclD2 (f ∘ c'.symm) z)) c'.target ∧
        ∀ z ∈ c'.target, (Matrix.of (rsclChartG g c' z)).det ≠ 0

/-- **Generic child (identity (b), gradient, in a chart).** `⟨∇f, ∇h⟩_g(q) = G^{ab} ∂_a f̃ ∂_b h̃`
at `z = c' q`.

*Route.* `L = dc'⁻¹(z)` is bijective; `∂_a f̃ = df(L e_a) = g(∇f, L e_a)`; writing `∇f = L u`,
`∇h = L v` gives `∂f̃ = G u`, `∂h̃ = G v` and `g(∇f, ∇h) = uᵀ G v = (∂f̃)ᵀ G⁻¹ ∂h̃` (`G`
symmetric). About 150 lines.

*Refute note.* `N = ℝᵈ` Euclidean, `c' = id`: both sides are `∇f · ∇h`. Verdict: true. -/
def RsclChartGradientIdentityStatement : Prop :=
  ∀ {d : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] (g : SmoothRiemannianMetric (𝓡 d) N),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N, ∀ f h : N → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f →
      ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ h → ∀ q ∈ c'.source,
      g.inner q (gradientFun g f q) (gradientFun g h q) =
        rsclGrad (rsclChartG g c' (c' q)) (rsclD1 (f ∘ c'.symm) (c' q))
          (rsclD1 (h ∘ c'.symm) (c' q))

/-- **Generic child (identity (b), Laplacian of the limit, in a chart).** If `∇²f = 0` at
`q ∈ c'.source`, the coordinate Laplacian `G^{ab} (∂_a∂_b f̃ - Γ^m_ab ∂_m f̃)` vanishes at
`c' q`.

*Route.* In the chart, `∇²f(e_a, e_b) = ∂_a∂_b f̃ - Γ^m_ab ∂_m f̃` with the coordinate
Christoffel symbols of `G` (`hessTensorAt_apply`, the chart Levi-Civita formula), so the
contraction with `G^{ab}` vanishes. About 250 lines (the Christoffel identification).

*Refute note.* `N = ℝᵈ`, `c' = id`, `f` affine: `∂²f = 0`, `∂G = 0`. Verdict: true. -/
def RsclChartLaplacianZeroStatement : Prop :=
  ∀ {d : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 d) N),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N, ∀ f : N → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f →
      ∀ q ∈ c'.source, hessTensorAt g f q = 0 →
      rsclLap (rsclChartG g c' (c' q)) (rsclDG (rsclChartG g c') (c' q))
        (rsclD1 (f ∘ c'.symm) (c' q)) (rsclD2 (f ∘ c'.symm) (c' q)) = 0

/-! ## Row children -/

variable (E) in
/-- **Row child (extraction (a), `C⁰` of the metric).** On a compact `K ⊆ c'.target` of a chart
slice in `ℛ*`, `G_{ξ j} → G∞` uniformly.

*Route.* `D.slice_metric` at `p = 0` on `K × B̄ × B̄` at the points `(z, e_a, e_b)`, along `ξ`
(`MapCPConvergenceOn.comp_subseq`). Proved: `thm1550RowSliceChartMetricC0`.

*Refute note.* Direct restriction of a field of `D`. Verdict: true. -/
def Thm1550RowSliceChartMetricC0Statement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) (ξ : ℕ → ℕ), StrictMono ξ →
    ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    (∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat) →
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, ∀ K ⊆ c'.target, IsCompact K →
      TendstoUniformlyOn (fun j => rsclRowG D (ξ j) c hs c') (rsclChartG (c.metric s) c')
        atTop K

variable (E) in
/-- **Row child (extraction (a), `C¹` of the metric).** On a compact `K ⊆ c'.target` of a chart
slice in `ℛ*`, `∂G_{ξ j} → ∂G∞` uniformly.

*Route.* `D.slice_metric` at `p = 1` on `K × B̄ × B̄`. Eventually `ψ_j` is smooth near
`c'⁻¹ K` (`D.exhausts`, `D.slice_smooth`), so `G_j` and the full coordinate metric are
differentiable there; the derivative of the difference restricted to the affine slice
`z ↦ (z, e_a, e_b)` is the difference of the derivatives (as in
`mapCPConvergenceOn_affine_slice`). About 200 lines.

*Refute note.* `C¹` convergence of `ψ_j^* g_j` is part of Bamler II, Thm 9.31, encoded in
`slice_metric`. Verdict: true. -/
def Thm1550RowSliceChartMetricC1Statement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) (ξ : ℕ → ℕ), StrictMono ξ →
    ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    (∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat) →
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, ∀ K ⊆ c'.target, IsCompact K →
      TendstoUniformlyOn (fun j => rsclDG (rsclRowG D (ξ j) c hs c'))
        (rsclDG (rsclChartG (c.metric s) c')) atTop K

variable (E) in
/-- **Row child (extraction (a), `C²` of the splitting maps).** In the setting of the
chart-local statements, on a compact `K ⊆ c'.target`: `∂ỹ_{ξ j} → ∂ỹ∞` and
`∂²ỹ_{ξ j} → ∂²ỹ∞` uniformly.

*Route.* The second clause of `Thm1550Converges` at `p = 2` bounds the derivatives of
`ỹ_j - ỹ∞` of order `≤ 2` on `K`. `ỹ∞` is smooth on the target (first part of that clause),
and eventually `ỹ_j` is smooth near `K`: `ψ_j` is smooth near `c'⁻¹ K` (`D.exhausts`,
`D.slice_smooth`) and `y_j(T_j + s)` is smooth once `T_j + s` is in the splitting band
(`splitting_component_contMDiff`, as in `thm1550RowTransplantRegularity`). Then the
derivatives of the difference are the differences of the derivatives. About 200 lines.

*Refute note.* The convergence is a hypothesis; only the passage from derivatives of the
difference to differences of derivatives is added, which needs differentiability on both sides
(supplied above). Verdict: true. -/
def Thm1550RowSliceChartSplitJetStatement (k : ℕ) : Prop :=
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
      Thm1550Converges D y ξ yinf →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
        (∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ thm1550Reg R.flow a) →
        ∀ (l : Fin k), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        ∀ K ⊆ c'.target, IsCompact K →
          TendstoUniformlyOn (fun j => rsclD1 (rsclRowY D y (ξ j) l c hs c'))
              (rsclD1 fun z => yinf l (c.toSpaceTime (c'.symm z, ⟨s, hs⟩))) atTop K ∧
            TendstoUniformlyOn (fun j => rsclD2 (rsclRowY D y (ξ j) l c hs c'))
              (rsclD2 fun z => yinf l (c.toSpaceTime (c'.symm z, ⟨s, hs⟩))) atTop K

variable (E) in
/-- **Row child (identity (b), gradient, through `ψ_j ∘ c'⁻¹`).** Eventually, at every
`q ∈ c'.source ∩ supp w`, the row pairing `⟨∇e_j, ∇y_j⟩_{g_j}(ψ_j q)` equals
`G_j^{ab} ∂_a w̃ ∂_b ỹ_j` at `c' q`, `w̃ = w ∘ c'⁻¹`.

*Route.* Eventually `ψ_j` is smooth, injective and a local diffeomorphism on an open
`V ⊇ supp w` (`thm1550RTR_eventually_embedding`), so `χ = ψ_j ∘ c'⁻¹` has bijective
differential at `c' q`, `e_j` is smooth (`thm1550Transplant_contMDiff`) with `e_j ∘ ψ_j = w`
near `q` (`thm1550Transplant_eventuallyEq`), hence `∂(e_j ∘ χ) = ∂w̃` at `c' q`; `y_j(T_j + s)`
is smooth once `T_j + s` is in the band. The pairing identity is then the computation of
`RsclChartGradientIdentityStatement` with `L = dχ(c' q)` (the same linear algebra, with the
target manifold `M_j` modelled on `E`). About 250 lines.

*Refute note.* Static row, identity maps: `G_j = G∞`, `e_j = w`, the identity of the generic
child. Verdict: true. -/
def Thm1550RowSliceChartGradientIdentityStatement (k : ℕ) : Prop :=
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
        (ξ : ℕ → ℕ), StrictMono ξ →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
        (∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ thm1550Reg R.flow a) →
        ∀ (l : Fin k) (w : c.Carrier → ℝ), ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ w →
          HasCompactSupport w → ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
          ∀ᶠ j in atTop, ∀ q ∈ c'.source, q ∈ tsupport w →
          ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s)).inner
                (thm1550SliceMap D (ξ j) c hs q)
                (gradientFun ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s))
                  (thm1550Transplant (thm1550SliceMap D (ξ j) c hs) (tsupport w) w)
                  (thm1550SliceMap D (ξ j) c hs q))
                (gradientFun ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s))
                  (y (φ (ξ j)) l ((Z (φ (ξ j))).T + s)) (thm1550SliceMap D (ξ j) c hs q)) =
            rsclGrad (rsclRowG D (ξ j) c hs c' (c' q)) (rsclD1 (w ∘ c'.symm) (c' q))
              (rsclD1 (rsclRowY D y (ξ j) l c hs c') (c' q))

variable (E) in
/-- **Row child (identity (b), Laplacian, Voss–Weyl through `ψ_j ∘ c'⁻¹`).** On a compact
`K ⊆ c'.target`, eventually, `Δ_{g_j} y_j(ψ_j(c'⁻¹ z)) = rsclLap(G_j, ∂G_j, ∂ỹ_j, ∂²ỹ_j)(z)`
for `z ∈ K`.

*Route.* Eventually `ψ_j` is an injective local diffeomorphism on an open `V ⊇ c'⁻¹ K`
(`thm1550RTR_eventually_embedding`); with `dim c = dim E` (`D.dim_eq`) transport the model
`ℝ^{dim c} ≃ E` and use `laplacian_comp_of_local_isometry_on` for the pulled-back metric
`ψ_j^* g_j` on `V`, then the chart non-divergence form (`laplacian_eq_chart_nondivergence`,
`laplacian_eq_chartVossWeyl_of_contMDiffOn`) in `c'`; `y_j(T_j + s)` is smooth once `T_j + s`
is in the band. About 350 lines.

*Refute note.* Static row, identity maps, `y` the `ℝ^k` coordinates: both sides vanish.
Verdict: true. -/
def Thm1550RowSliceChartLaplacianIdentityStatement (k : ℕ) : Prop :=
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
        (ξ : ℕ → ℕ), StrictMono ξ →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
        (∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ thm1550Reg R.flow a) →
        ∀ (l : Fin k), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        ∀ K ⊆ c'.target, IsCompact K → ∀ᶠ j in atTop, ∀ z ∈ K,
          sliceLaplacian (Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s)
              (y (φ (ξ j)) l ((Z (φ (ξ j))).T + s)) (thm1550SliceMap D (ξ j) c hs (c'.symm z)) =
            rsclLap (rsclRowG D (ξ j) c hs c' z) (rsclDG (rsclRowG D (ξ j) c hs c') z)
              (rsclD1 (rsclRowY D y (ξ j) l c hs c') z) (rsclD2 (rsclRowY D y (ξ j) l c hs c') z)

/-! ## The chart-local statements over the children -/

/-- **`Thm1550RowSliceGradientChartLocalStatement` over its children**: the analysis child (c)
(`rscl_eventually_abs_sub_le`) applied on a compact chart ball to `(G, ∂w̃, ∂ỹ)`, with the row
identity on the left and the generic chart identity (and symmetry of `g∞`) on the right. -/
theorem thm1550RowSliceGradientChartLocal_of_children {k : ℕ}
    (hjet : RsclChartJetRegularStatement.{u}) (hid : RsclChartGradientIdentityStatement.{u})
    (hG0 : Thm1550RowSliceChartMetricC0Statement.{u} E)
    (hY : Thm1550RowSliceChartSplitJetStatement.{u} E k)
    (hR : Thm1550RowSliceChartGradientIdentityStatement.{u} E k) :
    Thm1550RowSliceGradientChartLocalStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv c s hs hpts
    l w hw hwc ε hε q₀ _
  have hstar : ∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
    fun p => thm1550Reg_subset_limitRowStar (limitRowRegularStar E) hlim hZ hS hI hIn hcompat
      (hpts p)
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀ with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ q₀
  obtain ⟨K, hK, hKt, O, hO, hq₀O, hOs, hOK⟩ := rscl_exists_chart_nbhd c' (mem_chart_source _ q₀)
  set yl : c.Carrier → ℝ := fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩)) with hyl
  have hylsm : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ yl := (hconv.2 c s hs hpts).1 l
  obtain ⟨hcw, hdet⟩ := hjet (c.metric s) c' hc' w hw
  obtain ⟨hcy, -⟩ := hjet (c.metric s) c' hc' yl hylsm
  let F : ℕ → EuclideanSpace ℝ (Fin c.dim) →
      (Fin c.dim → Fin c.dim → ℝ) × (Fin c.dim → ℝ) × (Fin c.dim → ℝ) := fun j z =>
    (rsclRowG D (ξ j) c hs c' z, rsclD1 (w ∘ c'.symm) z, rsclD1 (rsclRowY D y (ξ j) l c hs c') z)
  let F₀ : EuclideanSpace ℝ (Fin c.dim) →
      (Fin c.dim → Fin c.dim → ℝ) × (Fin c.dim → ℝ) × (Fin c.dim → ℝ) := fun z =>
    (rsclChartG (c.metric s) c' z, rsclD1 (w ∘ c'.symm) z, rsclD1 (yl ∘ c'.symm) z)
  have hF₀c : ContinuousOn F₀ K := by
    have h1 := hcw.mono hKt
    have h2 := hcy.mono hKt
    exact h1.fst.prodMk (h1.snd.snd.fst.prodMk h2.snd.snd.fst)
  have hF₀U : MapsTo F₀ K {p | (Matrix.of p.1).det ≠ 0} := fun z hz => hdet z (hKt hz)
  have hconvF : TendstoUniformlyOn F F₀ atTop K :=
    rscl_tendstoUniformlyOn_prodMk
      (hG0 Y Z φ R C M a hI hIn hcompat D ξ hξ c s hs hstar c' hc' K hKt hK)
      (rscl_tendstoUniformlyOn_prodMk (rscl_tendstoUniformlyOn_const K _)
        (hY Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv c s hs hpts l
          c' hc' K hKt hK).1)
  have hev := rscl_eventually_abs_sub_le rscl_isOpen_det_ne rscl_continuousOn_grad hK hF₀c
    hF₀U hconvF hε
  have hrow := hR Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ c s hs hpts l w hw hwc
    c' hc'
  refine ⟨O, hO, hq₀O, ?_⟩
  filter_upwards [hev, hrow] with j hj hrj q hqO hqw
  rw [hrj q (hOs hqO) hqw, (c.metric s).symm q,
    hid (c.metric s) c' hc' w yl hw hylsm q (hOs hqO)]
  exact hj (c' q) (hOK q hqO)

/-- **`Thm1550RowSliceLaplacianChartLocalStatement` over its children**: the analysis child
(c) with vanishing limit (`rscl_eventually_abs_le_of_eq_zero`) applied on a compact chart ball to
`(G, ∂G, ∂ỹ, ∂²ỹ)`; the limit formula vanishes by `Thm1550Hessian` and the generic chart
Laplacian child, and the row value is the formula by the row Voss–Weyl child. -/
theorem thm1550RowSliceLaplacianChartLocal_of_children {k : ℕ}
    (hjet : RsclChartJetRegularStatement.{u}) (hlapz : RsclChartLaplacianZeroStatement.{u})
    (hG0 : Thm1550RowSliceChartMetricC0Statement.{u} E)
    (hG1 : Thm1550RowSliceChartMetricC1Statement.{u} E)
    (hY : Thm1550RowSliceChartSplitJetStatement.{u} E k)
    (hR : Thm1550RowSliceChartLaplacianIdentityStatement.{u} E k) :
    Thm1550RowSliceLaplacianChartLocalStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hhess c s hs hpts
    l q₀ ε hε
  have hstar : ∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
    fun p => thm1550Reg_subset_limitRowStar (limitRowRegularStar E) hlim hZ hS hI hIn hcompat
      (hpts p)
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀ with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ q₀
  obtain ⟨K, hK, hKt, O, hO, hq₀O, hOs, hOK⟩ := rscl_exists_chart_nbhd c' (mem_chart_source _ q₀)
  set yl : c.Carrier → ℝ := fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩)) with hyl
  have hylsm : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ yl := (hconv.2 c s hs hpts).1 l
  obtain ⟨hcy, hdet⟩ := hjet (c.metric s) c' hc' yl hylsm
  let F : ℕ → EuclideanSpace ℝ (Fin c.dim) → (Fin c.dim → Fin c.dim → ℝ) ×
      (Fin c.dim → Fin c.dim → Fin c.dim → ℝ) × (Fin c.dim → ℝ) × (Fin c.dim → Fin c.dim → ℝ) :=
    fun j z => (rsclRowG D (ξ j) c hs c' z, rsclDG (rsclRowG D (ξ j) c hs c') z,
      rsclD1 (rsclRowY D y (ξ j) l c hs c') z, rsclD2 (rsclRowY D y (ξ j) l c hs c') z)
  let F₀ : EuclideanSpace ℝ (Fin c.dim) → (Fin c.dim → Fin c.dim → ℝ) ×
      (Fin c.dim → Fin c.dim → Fin c.dim → ℝ) × (Fin c.dim → ℝ) × (Fin c.dim → Fin c.dim → ℝ) :=
    fun z => (rsclChartG (c.metric s) c' z, rsclDG (rsclChartG (c.metric s) c') z,
      rsclD1 (yl ∘ c'.symm) z, rsclD2 (yl ∘ c'.symm) z)
  have hF₀c : ContinuousOn F₀ K := hcy.mono hKt
  have hF₀U : MapsTo F₀ K {p | (Matrix.of p.1).det ≠ 0} := fun z hz => hdet z (hKt hz)
  have hYc := hY Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv c s hs hpts
    l c' hc' K hKt hK
  have hconvF : TendstoUniformlyOn F F₀ atTop K :=
    rscl_tendstoUniformlyOn_prodMk
      (hG0 Y Z φ R C M a hI hIn hcompat D ξ hξ c s hs hstar c' hc' K hKt hK)
      (rscl_tendstoUniformlyOn_prodMk
        (hG1 Y Z φ R C M a hI hIn hcompat D ξ hξ c s hs hstar c' hc' K hKt hK)
        (rscl_tendstoUniformlyOn_prodMk hYc.1 hYc.2))
  have hzero : ∀ z ∈ K, rsclLap (F₀ z).1 (F₀ z).2.1 (F₀ z).2.2.1 (F₀ z).2.2.2 = 0 := by
    intro z hz
    have h := hlapz (c.metric s) c' hc' yl hylsm (c'.symm z) (c'.map_target (hKt hz))
      (hhess c s hs hpts l (c'.symm z))
    rwa [c'.right_inv (hKt hz)] at h
  have hev := rscl_eventually_abs_le_of_eq_zero rscl_isOpen_det_ne rscl_continuousOn_lap hK hF₀c
    hF₀U hconvF hzero hε
  have hrow := hR Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ c s hs hpts l c' hc'
    K hKt hK
  refine ⟨O, hO, hq₀O, ?_⟩
  filter_upwards [hev, hrow] with j hj hrj q hqO
  have h1 := hrj (c' q) (hOK q hqO)
  rw [c'.left_inv (hOs hqO)] at h1
  rw [h1]
  exact hj (c' q) (hOK q hqO)

end RicciFlow.Bamler.Structure
