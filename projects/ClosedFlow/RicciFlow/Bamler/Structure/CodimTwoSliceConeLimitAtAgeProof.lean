/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeRadialAtAgeProof
import RicciFlow.Bamler.Structure.AlmostConeSliceEquicontinuityProof

/-! # The slice cone limit at one age over the regular slice and the cone theorem

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5776) with `k = n - 1`, `Δ = 1`, its proof (lines 5778–5850), used in the proof of
`Prop_eps_reg_codim_2` (lines 5915–5935).

The open child `CodimTwoSliceConeLimitAtAgeStatementGen E n` of
`CodimTwoConeRadialAtAgeProof.lean` is closed here (`codimTwoSliceConeLimitAtAgeGen`) over two
named children:

* `CodimTwoRegularSliceConeDataAtAgeStatementGen E n` (Paper II, Theorems 9.31 and 9.58, and
  the Claim `eq_tdrrm_q_bound`, lines 5803–5836): after a further subsequence, a slice
  convergence at time `-a` onto the regular slice `ℛ_{-a}` (nonempty), which captures the
  regular-scale row points (`r_Rm ≥ ρ`, `fᵢ ≤ ρ⁻¹`) in chart images of one compact set, and
  on which, for any limits `y∞`, `q∞` of the coordinates and of the radial functions, the
  gradient fields `∇q∞`, `∇y∞_j` have complete integral curves through every point of
  `{q∞ > 0}` (line 5838) and `e^{-(q∞ + |y∞|²)/(4a)}` has finite volume
  (`ν^∞_{-a}(ℛ_{-a}) ≤ 1`);
* `SplitRadialConeStructureStatement n` (the cone theorem, lines 5838–5850, pure Riemannian
  geometry): on an `n`-manifold with `y∞`, `q∞` satisfying `eq_y_infty_identities` and
  `eq_q_infty_idenitities`, complete gradient flows on `{q∞ > 0}` and finite Gaussian
  volume, `{q∞ > 0}` is the image of an injective local isometry
  `Link × {s > 0} × ℝ^{n-1} → N` over a finite nonempty link, with `q∞ = s²` and `y∞ = y`.

Proved here (the assembly):
* the restriction of a slice convergence to a subsequence (`SliceConvergence.subseq`);
* the almost-cone slice along any strictly monotone sequence (`codimTwoAlmostConeSliceAlong`),
  from the proved children of `codimTwoAlmostConeSlice_of_children`, so that it applies to
  the subsequence of the regular slice;
* the coordinate limit and its identities (`limitFromStrongSplitting`, Theorem 15.50), the
  radial limit and its identities, and the capture of the controlled row points by
  `ψᵢ ∘ Θ` of one compact box `{ρ/2 ≤ s², ‖(s, y)‖ ≤ B}`.

The composed `codimTwoConeRadialChartsAtAgeGen_of_children` gives the frozen
`CodimTwoConeRadialChartsAtAgeStatementGen E n` over the same two children.

## Faithfulness notes

* The regular-slice child quantifies its completeness and volume clauses over every pair of
  limits `(y∞, q∞)` along every subsequence. This is harmless: any such limits agree with
  the ones of Theorem 15.50 and of the almost-cone theorem along a common further
  subsequence, so they satisfy the identities, and the Claim applies to them.
* Completeness is asked only through points of `{q∞ > 0}`: there the Claim gives
  `r_Rm ≥ c √q∞` with relatively compact balls, and both flows preserve `{q∞ > 0}`
  (`q∞` is constant along `∇y∞_j` and `q∞ = q₀ e^{4t}` along `∇q∞`).
* The link is finite by the Gaussian volume: each branch carries volume
  `∫_{s > 0} e^{-(s² + |y|²)/(4a)} ds dy > 0`. It is nonempty since `N ≠ ∅` and `∇²q∞ ≠ 0`
  everywhere (`hessTensorAt_ne_zero_of_eq`), so `q∞ ≥ 0` is positive somewhere.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (the regular slice at age `a`; Paper II, Theorems 9.31 and 9.58; the Claim
`eq_tdrrm_q_bound`, lines 5803–5836, and line 5838).** Under the hypotheses of
`CodimTwoSliceConeLimitAtAgeStatementGen`, along any subsequence `s` and at any age
`a ∈ (1, 2)`, after a further subsequence `ψ` there is a slice convergence `L` at time `-a`
onto a nonempty Hausdorff σ-compact `n`-manifold `(N, g)` such that

* (capture) for every `ρ > 0` the row points with `r_Rm ≥ ρ` and `fᵢ ≤ ρ⁻¹` at time `Tᵢ - a`
  lie eventually in the chart image of one compact subset of `N`;
* (completeness, finite volume) for any `C^∞` limits `y∞`, `q∞` of the coordinates and of the
  radial functions `qᵢ` along a further subsequence, the integral curves of `∇q∞` and of each
  `∇y∞_j` through every point of `{q∞ > 0}` are defined on all of `ℝ`, and
  `∫ e^{-(q∞ + |y∞|²)/(4a)} dg < ∞`.

Why true. Take `N = ℛ_{-a}`, the regular part of the time `-a` slice of the `𝔽`-limit,
with `g = g∞_{-a}`; along `φ` the rows converge smoothly on `ℛ` (Paper II, Theorems 9.31,
9.58), whose slice `-a` is a `SliceConvergence` (curvature-radius and kernel floors on
compacta of `ℛ`). `N ≠ ∅`: by the Claim of line 5926 and `Thm_limit_from_almost_cone`,
`ℛ = (M'∞ × ℝ^{n-1}) × ℝ₋` is invariant under `∂_t`, and `ℛ ≠ ∅` since `ν^∞_t(𝒮_t) = 0` for
almost every `t`. Capture: a row point with `r_Rm ≥ ρ` and `K ≥ c(ρ)` lies at bounded
`H_n`-distance from the `H_n`-center, so subconverges within `C` to a point of `ℛ_{-a}` with
`r_Rm ≥ ρ`, in the compact set `{r_Rm ≥ ρ/2, K ≥ c/2}` of `ℛ_{-a}`; the contradiction
argument gives one compact `K'` and the inclusion in `ψᵢ(K')` for large `i`. Completeness:
any limits `y∞`, `q∞` agree with those of Theorems 15.50 and `Thm_limit_from_almost_cone`
along a further subsequence, so they satisfy `eq_q_infty_idenitities`; by the Claim
`eq_tdrrm_q_bound` (Assumption `Aspt_working_ass` holds for `Δ = 1`) balls of radius
`c(Y) √q∞(x)` around `x ∈ ℛ_{-a}` are relatively compact in `ℛ_{-a}`. The fields `∇y∞_j`
are unit and `q∞` is constant along them; along `∇q∞`, `q∞ = q₀ e^{4t}` and the speed is
`2 √q∞`; so each trajectory stays for a time `c(Y)/2` in a compact ball and extends for all
times (line 5838). Volume: `q∞ + |y∞|² = 4a(f∞ - W∞)`, so the integral is
`e^{W∞} (4πa)^{n/2} ν^∞_{-a}(ℛ_{-a}) ≤ e^{W∞} (4πa)^{n/2}`, by Fatou from the chart images
of compacta (density and metric convergence). -/
def CodimTwoRegularSliceConeDataAtAgeStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ s : ℕ → ℕ, StrictMono s → ∀ a ∈ Ioo (1 : ℝ) 2,
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ (N : Type u) (_ : TopologicalSpace N)
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N)
          (_ : T2Space N) (_ : SigmaCompactSpace N) (g : SmoothRiemannianMetric (𝓡 n) N)
          (L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (s (ψ i))) (-a) g),
          Nonempty N ∧
          (∀ ρ : ℝ, 0 < ρ → ∃ K : Set N, IsCompact K ∧ ∀ᶠ i in atTop,
            {x | ENNReal.ofReal ρ ≤
                curvatureRadius (X (φ (s (ψ i)))).S x ((X (φ (s (ψ i)))).T - a) ∧
              (X (φ (s (ψ i)))).potential ((X (φ (s (ψ i)))).T - a) x ≤ ρ⁻¹} ⊆
              L.chart i '' K) ∧
          ∀ χ : ℕ → ℕ, StrictMono χ →
          ∀ (yinf : Fin (codimTwoSplitDim n) → N → ℝ) (q : N → ℝ),
            L.CoordinateLimit y χ yinf →
            L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
            (∀ z, 0 < q z →
              (∃ γ : ℝ → N, γ 0 = z ∧ IsMIntegralCurve γ (gradientFun g q)) ∧
              ∀ j, ∃ γ : ℝ → N, γ 0 = z ∧ IsMIntegralCurve γ (gradientFun g (yinf j))) ∧
            (∫⁻ z, ENNReal.ofReal (Real.exp (-((4 * a)⁻¹ * (q z + ∑ j, yinf j z ^ 2))))
              ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) N g) ≠ ⊤

/-- **Child (the cone theorem; `Thm_limit_from_almost_cone`, lines 5762–5776 and the proof,
lines 5838–5850, with `k = n - 1`).** Let `(N, g)` be a Hausdorff σ-compact `n`-manifold,
`n ≥ 2`, nonempty, with smooth `y∞ : N → ℝ^{n-1}` and `q∞ : N → ℝ` such that the `∇y∞_j` are
orthonormal, `∇²y∞_j = 0`, `|∇q∞|² = 4q∞` and `∇²q∞ = 2g - 2 Σ dy∞_j ⊗ dy∞_j`; suppose the
integral curves of `∇q∞` and of each `∇y∞_j` through points of `{q∞ > 0}` are complete and
`∫ e^{-c(q∞ + |y∞|²)} dg < ∞` for some `c > 0`. Then there are a finite nonempty link and a
map `Θ : Link × {s > 0} × ℝ^{n-1} → N`, injective, smooth, with `Θ^* g = ds² + |dy|²`,
`q∞ ∘ Θ = s²`, `y∞ ∘ Θ = y`, whose image is `{q∞ > 0}`.

Why true. On `{q∞ > 0}` put `r = √q∞`; then `|∇r| = 1`, `∇²r = (g - Σ dy∞_j² - dr²)/r`, and
`∇²q∞(∇y∞_j, ·) = 0` with `|∇q∞|² = 4q∞` force `⟨∇q∞, ∇y∞_j⟩ = 0`. So `∇r, ∇y∞_1, …` is a
commuting orthonormal frame (the `∇y∞_j` are parallel, `[∇y∞_j, ∇r] = ∇²r(∇y∞_j)^♯ = 0`),
with complete flows on `{q∞ > 0}` (reparametrize `∇q∞ = 2r ∇r`). Let
`Link = {r = 1, y∞ = 0}`, a discrete set, and `Θ(b, s, w) = Fl^{y}_{w} Fl^{r}_{s - 1}(b)`.
Then `r ∘ Θ = s`, `y∞ ∘ Θ = w`, `Θ` pulls the frame back to `∂_s, ∂_w` (an isometry for
`ds² + |dw|²`), is injective (the values `(r, y∞)` fix `(s, w)`, then invert the flows), and
onto `{q∞ > 0}` (flow any point back to `{r = 1, y∞ = 0}`). Each branch `Θ(b, ·)` carries
weighted volume `∫_{s > 0} e^{-c(s² + |w|²)} ds dw > 0` on disjoint images, so the link is
finite. It is nonempty: at any `z ∈ N`, `∇²q∞ ≠ 0` (`hessTensorAt_ne_zero_of_eq`, the
`n - 1` covectors `dy∞_j` have a common kernel vector), so `q∞ ≥ 0` (from `|∇q∞|² = 4q∞`) is
positive near `z`. -/
def SplitRadialConeStructureStatement (n : ℕ) : Prop :=
  2 ≤ n →
  ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N] (g : SmoothRiemannianMetric (𝓡 n) N)
    (yinf : Fin (codimTwoSplitDim n) → N → ℝ) (q : N → ℝ),
    (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (yinf j)) → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q →
    (∀ j j' z, g.inner z (gradientFun g (yinf j) z) (gradientFun g (yinf j') z) =
      if j = j' then 1 else 0) →
    (∀ j z, hessTensorAt g (yinf j) z = 0) →
    (∀ z, g.inner z (gradientFun g q z) (gradientFun g q z) = 4 * q z) →
    (∀ z (v w : TangentSpace (𝓡 n) z), hessTensorAt g q z (vec2 v w) =
      2 * g.inner z v w - 2 * ∑ j, g.inner z (gradientFun g (yinf j) z) v *
        g.inner z (gradientFun g (yinf j) z) w) →
    (∀ z, 0 < q z →
      (∃ γ : ℝ → N, γ 0 = z ∧ IsMIntegralCurve γ (gradientFun g q)) ∧
      ∀ j, ∃ γ : ℝ → N, γ 0 = z ∧ IsMIntegralCurve γ (gradientFun g (yinf j))) →
    ∀ c : ℝ, 0 < c →
    (∫⁻ z, ENNReal.ofReal (Real.exp (-(c * (q z + ∑ j, yinf j z ^ 2))))
      ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) N g) ≠ ⊤ →
    Nonempty N →
    ∃ (Link : Type) (_ : Finite Link), Nonempty Link ∧
    ∃ cone : Link → ConeHalfModel (codimTwoSplitDim n) → N,
      (∀ b, ContMDiffOn 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) (𝓡 n) ∞ (cone b)
        {z | 0 < z.1}) ∧
      InjOn (fun w : Link × ConeHalfModel (codimTwoSplitDim n) => cone w.1 w.2)
        (univ ×ˢ {z | 0 < z.1}) ∧
      (∀ b (z : ConeHalfModel (codimTwoSplitDim n)), 0 < z.1 →
        ∀ v w : ConeHalfModel (codimTwoSplitDim n),
          g.inner (cone b z)
            (mfderiv 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) (𝓡 n) (cone b) z v)
            (mfderiv 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) (𝓡 n) (cone b) z w) =
          coneEuclideanMetricCoord (codimTwoSplitDim n) (z, v, w)) ∧
      (∀ b (z : ConeHalfModel (codimTwoSplitDim n)), 0 < z.1 → q (cone b z) = z.1 ^ 2) ∧
      (∀ b (z : ConeHalfModel (codimTwoSplitDim n)), 0 < z.1 →
        ∀ j, yinf j (cone b z) = z.2 j) ∧
      ∀ z, 0 < q z → ∃ b, ∃ w : ConeHalfModel (codimTwoSplitDim n), 0 < w.1 ∧ cone b w = z

/-! ## Restriction of a slice convergence to a subsequence -/

/-- A slice convergence along `φ` restricts to one along `φ ∘ χ` for `χ` strictly
monotone. -/
def SliceConvergence.subseq {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] {g : SmoothRiemannianMetric (𝓡 d) N} (L : SliceConvergence X φ t g)
    {χ : ℕ → ℕ} (hχ : StrictMono χ) : SliceConvergence X (fun i => φ (χ i)) t g where
  domain i := L.domain (χ i)
  domain_open i := L.domain_open (χ i)
  exhausts K hK := hχ.tendsto_atTop.eventually (L.exhausts K hK)
  chart i := L.chart (χ i)
  chart_smooth i := L.chart_smooth (χ i)
  chart_injOn i := L.chart_injOn (χ i)
  metric_converges c hc K hK hKc p := (L.metric_converges c hc K hK hKc p).comp_subseq hχ
  radius_lower K hK := by
    obtain ⟨r, hr, h⟩ := L.radius_lower K hK
    exact ⟨r, hr, hχ.tendsto_atTop.eventually h⟩
  density_lower K hK := by
    obtain ⟨η, hη, c, hc, h⟩ := L.density_lower K hK
    exact ⟨η, hη, c, hc, hχ.tendsto_atTop.eventually h⟩

/-! ## The almost-cone slice along any subsequence -/

/-- **The almost-cone slice (`eq_q_infty_idenitities`) along any strictly monotone sequence.**
The glue of `codimTwoAlmostConeSlice_of_children` uses only `StrictMono φ`; here it is run
on the proved children, with the radial limit returned as a `C^∞` function limit. -/
theorem codimTwoAlmostConeSliceAlong [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hdim : Module.finrank ℝ E = n) {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
    {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} {δ : ℕ → ℝ}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i))
    (hstat : ∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    (hself : ∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2)
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
    {g : SmoothRiemannianMetric (𝓡 n) N}
    (L : SliceConvergence (fun i => (X i).toLimitRow) φ (-a) g) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) {yinf : Fin (codimTwoSplitDim n) → N → ℝ}
    (hyinf : L.CoordinateLimit y ψ yinf) :
    ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ q : N → ℝ,
      L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) (ψ ∘ ψ') q ∧
      (∀ z, g.inner z (gradientFun g q z) (gradientFun g q z) = 4 * q z) ∧
      (∀ z (v w : TangentSpace (𝓡 n) z), hessTensorAt g q z (vec2 v w) =
        2 * g.inner z v w - 2 * ∑ j, g.inner z (gradientFun g (yinf j) z) v *
          g.inner z (gradientFun g (yinf j) z) w) := by
  have hT : AlmostConeSliceDefectTransferStatement.{u} E (codimTwoSplitDim n) :=
    almostConeSliceDefectTransfer_of_equicontinuity _
      (almostConeSliceDefectSliceEquicontinuity _)
  have hC : AlmostConeSliceRadialCompactnessStatement.{u} E (codimTwoSplitDim n) :=
    almostConeSliceRadialCompactness (parabolicInteriorChartBound E)
      (parabolicInteriorChartBoundConjugate E) (ricciFlowChartMetricFamilyBound E)
  have hHc : AlmostConeSliceHessDefectChartStatement.{u} E (codimTwoSplitDim n) :=
    almostConeSliceHessDefectChart _
  have hEc : AlmostConeSliceEnergyDefectChartStatement.{u} E (codimTwoSplitDim n) :=
    almostConeSliceEnergyDefectChart _
  have hHs := almostConeSliceHessDefectSmall_of_transfer _ hT
  have hEs := almostConeSliceEnergyDefectSmall_of_transfer _ hT
  have ht : -a < 0 := by linarith [ha.1]
  obtain ⟨ψ', hψ', q, hq⟩ := hC Y (fun i => (X i).toLimitRow) y hlim hsplit φ hφ (-a) ht
    n N g hdim.symm L ψ hψ yinf hyinf
  have hyχ := hyinf.comp hψ'
  have hχ : StrictMono (ψ ∘ ψ') := hψ.comp hψ'
  have hHz (z₀ : N) : sliceRadialHessDefect g q yinf z₀ = 0 :=
    sliceDefect_eq_zero_of_chart_small (D := sliceRadialHessDefect g q yinf z₀) ht hdim.symm L
      hχ (fun i => (X (φ i)).toLimitRow.radialHessDefect (y (φ i))
        ((X (φ i)).toLimitRow.T + -a))
      (normSq0S_nonneg _ _ _ _) z₀
      (hHc Y (fun i => (X i).toLimitRow) y hlim hsplit φ hφ (-a) ht n N g hdim.symm L
        (ψ ∘ ψ') hχ yinf hyχ q hq z₀)
      (hHs Y (fun i => (X i).toLimitRow) y δ hlim hδ hsplit hstat hself φ hφ (-a) ht n N g
        hdim.symm L)
  have hEz (z₀ : N) : sliceRadialEnergyDefect g q z₀ = 0 :=
    sliceDefect_eq_zero_of_chart_small (D := sliceRadialEnergyDefect g q z₀) ht hdim.symm L hχ
      (fun i => (X (φ i)).toLimitRow.radialEnergyDefect (y (φ i))
        ((X (φ i)).toLimitRow.T + -a))
      (abs_nonneg _) z₀
      (hEc Y (fun i => (X i).toLimitRow) y hlim hsplit φ hφ (-a) ht n N g hdim.symm L
        (ψ ∘ ψ') hχ q hq z₀)
      (hEs Y (fun i => (X i).toLimitRow) y δ hlim hδ hsplit hstat hself φ hφ (-a) ht n N g
        hdim.symm L)
  refine ⟨ψ', hψ', q, hq, fun z => ?_, fun z v w => ?_⟩
  · have h0 := hEz z
    rwa [sliceRadialEnergyDefect, abs_eq_zero, sub_eq_zero] at h0
  · exact hess_identity_of_sliceRadialHessDefect_eq_zero g q yinf z (hHz z) v w

/-! ## The capture of the controlled row points -/

/-- **Capture through the cone map.** If the regular-scale row points lie eventually in the
chart image of a compact `K' ⊂ N`, the radial functions converge to `q∞` through the charts,
and `Θ` maps onto `{q∞ > 0}` with `q∞ ∘ Θ = s²` and `y∞ ∘ Θ = y`, then the controlled row
points lie eventually in `ψᵢ ∘ Θ` of the compact box `{ρ/2 ≤ s², s ≥ 0, ‖(s, y)‖ ≤ B}`. -/
theorem sliceConeCapture {n : ℕ} {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
    {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} {σ : ℕ → ℕ} {a : ℝ}
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] {g : SmoothRiemannianMetric (𝓡 n) N}
    (L : SliceConvergence (fun i => (X i).toLimitRow) σ (-a) g) {χ : ℕ → ℕ}
    (hχ : StrictMono χ) {yinf : Fin (codimTwoSplitDim n) → N → ℝ}
    (hy : ∀ j, Continuous (yinf j)) {q : N → ℝ}
    (hq : L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q)
    (hcap : ∀ ρ : ℝ, 0 < ρ → ∃ K : Set N, IsCompact K ∧ ∀ᶠ i in atTop,
      {x | ENNReal.ofReal ρ ≤ curvatureRadius (X (σ i)).S x ((X (σ i)).T - a) ∧
        (X (σ i)).potential ((X (σ i)).T - a) x ≤ ρ⁻¹} ⊆ L.chart i '' K)
    {Link : Type} {Θ : Link → ConeHalfModel (codimTwoSplitDim n) → N}
    (hΘq : ∀ b (z : ConeHalfModel (codimTwoSplitDim n)), 0 < z.1 → q (Θ b z) = z.1 ^ 2)
    (hΘy : ∀ b (z : ConeHalfModel (codimTwoSplitDim n)), 0 < z.1 →
      ∀ j, yinf j (Θ b z) = z.2 j)
    (hΘsurj : ∀ z, 0 < q z →
      ∃ b, ∃ w : ConeHalfModel (codimTwoSplitDim n), 0 < w.1 ∧ Θ b w = z)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ K : Set (ConeHalfModel (codimTwoSplitDim n)), IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧
      ∀ᶠ i in atTop, (X (σ (χ i))).coneGoodSet (y (σ (χ i))) ((X (σ (χ i))).T - a) ρ ⊆
        ⋃ b, (L.subseq hχ).chart i '' (Θ b '' K) := by
  obtain ⟨K', hK', hev⟩ := hcap ρ hρ
  obtain ⟨M, hM⟩ := hK'.bddAbove_image hq.1.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK'.bddAbove_image (f := fun z => ∑ j, yinf j z ^ 2)
    (continuous_finsetSum _ fun j _ => (hy j).pow 2).continuousOn
  set B : ℝ := max M 0 + max M₂ 0 + 2
  have hKc : IsClosed {w : ConeHalfModel (codimTwoSplitDim n) | ρ / 2 ≤ w.1 ^ 2 ∧ 0 ≤ w.1} :=
    (isClosed_le continuous_const (continuous_fst.pow 2)).inter
      (isClosed_le continuous_const continuous_fst)
  refine ⟨{w | ρ / 2 ≤ w.1 ^ 2 ∧ 0 ≤ w.1} ∩ closedBall 0 B,
    (isCompact_closedBall 0 B).inter_left hKc, fun w hw => ?_, ?_⟩
  · have h1 : 0 < w.1 ^ 2 := lt_of_lt_of_le (half_pos hρ) hw.1.1
    refine lt_of_le_of_ne hw.1.2 fun h => ?_
    rw [← h] at h1
    simp at h1
  · filter_upwards [hχ.tendsto_atTop.eventually hev, hq.eventually_abs_sub_le hK' (half_pos hρ)]
      with i hi hqi x hx
    obtain ⟨hr, hf, hqx⟩ := hx
    obtain ⟨z, hz, rfl⟩ := hi ⟨hr, hf⟩
    have h1 : (X (σ (χ i))).radial (y (σ (χ i))) ((X (σ (χ i))).T + -a)
        (L.chart (χ i) z) - q z ≤ ρ / 2 := (abs_le.mp (hqi z hz)).2
    rw [sub_eq_add_neg] at hqx
    have hqz : ρ / 2 ≤ q z := by linarith
    obtain ⟨b, w, hw, rfl⟩ := hΘsurj z (by linarith)
    have hw1 : w.1 ^ 2 = q (Θ b w) := (hΘq b w hw).symm
    have hw2 : ‖w.2‖ ^ 2 = ∑ j, yinf j (Θ b w) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [hΘy b w hw]
    have hMz : q (Θ b w) ≤ M := hM (mem_image_of_mem q hz)
    have hM₂z : ∑ j, yinf j (Θ b w) ^ 2 ≤ M₂ :=
      hM₂ (mem_image_of_mem (fun z => ∑ j, yinf j z ^ 2) hz)
    refine mem_iUnion.2 ⟨b, Θ b w, ⟨w, ⟨⟨by linarith, hw.le⟩, ?_⟩, rfl⟩, rfl⟩
    rw [mem_closedBall, dist_zero_right, norm_prod_le_iff, Real.norm_eq_abs, abs_of_pos hw]
    have hm1 := le_max_left M 0
    have hm2 := le_max_left M₂ 0
    have hm3 := le_max_right M₂ 0
    constructor
    · nlinarith [sq_nonneg (w.1 - 1)]
    · nlinarith [sq_nonneg (‖w.2‖ - 1), norm_nonneg w.2]

/-! ## The glue -/

/-- **The slice cone limit at one age (`Thm_limit_from_almost_cone`, `k = n - 1`, `Δ = 1`)
over the regular slice and the cone theorem.** -/
theorem codimTwoSliceConeLimitAtAgeGen_of_children {n : ℕ}
    (hA : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hB : SplitRadialConeStructureStatement.{u} n) :
    CodimTwoSliceConeLimitAtAgeStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a ha
  by_cases hn : n ≤ 1
  · exact ((X 0).not_finrank_le_one hE hn).elim
  have h2 : 2 ≤ n := by omega
  obtain ⟨ψ₁, hψ₁, N, _, _, _, _, _, g, L, hNe, hcap, hdata⟩ :=
    hA hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a ha
  have hφ' : StrictMono fun i => φ (s (ψ₁ i)) := (hRC.1.comp hs).comp hψ₁
  have ht : -a < 0 := by linarith [ha.1]
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  obtain ⟨ψ₂, hψ₂, yinf, hyinf, hgram, hhess, -⟩ :=
    limitFromStrongSplitting (k := codimTwoSplitDim n) (by rw [hE]; exact h2) Y
      (fun i => (X i).toLimitRow) y htol hsplit _ hφ' (-a) ht n N g hE.symm L
  obtain ⟨ψ₃, hψ₃, q, hq, henergy, hqhess⟩ :=
    codimTwoAlmostConeSliceAlong hE htol hδ hsplit hst hss hφ' ha L hψ₂ hyinf
  have hχ : StrictMono (ψ₂ ∘ ψ₃) := hψ₂.comp hψ₃
  have hyχ := hyinf.comp hψ₃
  obtain ⟨hcomplete, hvol⟩ := hdata (ψ₂ ∘ ψ₃) hχ yinf q hyχ hq
  have hc : 0 < (4 * a)⁻¹ := by have := ha.1; positivity
  obtain ⟨Link, hfin, hne, Θ, hΘs, hΘi, hΘg, hΘq, hΘy, hΘsurj⟩ :=
    hB h2 N g yinf q hyinf.1 hq.1 hgram hhess henergy hqhess hcomplete _ hc hvol hNe
  refine ⟨fun i => ψ₁ (ψ₂ (ψ₃ i)), hψ₁.comp hχ, Link, Fintype.ofFinite Link, hne, ⟨?_⟩⟩
  exact {
    Carrier := N
    metric := g
    conv := L.subseq hχ
    coord := yinf
    coord_smooth := hyinf.1
    coord_converges := fun j c hc => by
      simp only [sub_eq_add_neg]
      exact hyχ.2 j c hc
    radialLimit := q
    radialLimit_smooth := hq.1
    radial_converges := fun c hc => by
      simp only [sub_eq_add_neg]
      exact hq.2 c hc
    cone := Θ
    cone_smooth := hΘs
    cone_injOn := hΘi
    cone_isometry := hΘg
    cone_radial := hΘq
    cone_coord := hΘy
    capture := fun ρ hρ => sliceConeCapture L hχ (fun j => (hyinf.1 j).continuous) hq hcap
      hΘq hΘy hΘsurj ρ hρ }


/-- **The radial cone charts at one age (`CodimTwoConeRadialChartsAtAgeStatementGen`) over the
regular slice and the cone theorem.** -/
theorem codimTwoConeRadialChartsAtAgeGen_of_children {n : ℕ}
    (hA : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hB : SplitRadialConeStructureStatement.{u} n) :
    CodimTwoConeRadialChartsAtAgeStatementGen.{u} E n :=
  codimTwoConeRadialChartsAtAgeGen_of_sliceConeLimit
    (codimTwoSliceConeLimitAtAgeGen_of_children hA hB)

end RicciFlow.Bamler.Structure
