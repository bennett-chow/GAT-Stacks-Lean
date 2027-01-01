/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastCurvatureDecayProof

/-! # Flatness under a past radius floor over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7135). `CentredPastFlatUnderFloorStatement` (child 2 of
`CentredPastCurvatureDecayProof.lean`) is closed here over three children. Units as there:
`r = 1` in the rows, the paper's `r² = 2`, `t₀ = -1`; row time `τ` is paper time
`-1 + 2 (τ - zᵢ)`, so the row window `[zᵢ - 1/8, zᵢ - 1/16]` is the paper's `[-5/4, -9/8]`.

The route avoids running the limit argument once for every derivative order. Only the `C⁰`
statement `|Rm| → 0` uses Bamler's limit theory; the derivatives follow from generic Ricci
flow analysis (Shi's local estimates) and a generic interpolation inequality.

* `CentredPastSmallCurvatureUnderFloorStatement` (the Bamler content, TeX lines 7102–7106 and
  7128–7135): under the floor there is a fixed `σ ∈ (0, 1/16]` such that, for every `η > 0`,
  eventually `|Rm| ≤ η` on the backward parabolic balls
  `B_{g(s-σ²)}(x, σ) × [s - σ², s]` about every point `(x, s)` of the region;
* `RowBackwardShiBoundStatement` (generic: Shi's local derivative estimates, proved in
  `LocalInteriorShi.lean`, plus distance distortion): `|Rm| ≤ σ⁻²` on such a backward
  parabolic ball bounds `|∇^k Rm|`, `k ≤ m`, at the top time on a `g(s)`-ball `B(x, h)`
  which lies inside the base ball;
* `RowCurvatureInterpolationStatement` (generic, one fixed metric: Landau–Kolmogorov
  interpolation along geodesics): bounds on `|∇^k Rm|`, `k ≤ m + 1`, and smallness of `|Rm|`
  on a ball `B(x, h)` give smallness of `|∇^m Rm|(x)`.

The assembly (`centredPastFlatUnderFloor_of_children`) applies the first child at
`η = min η₀ σ⁻²`, where `η₀` comes from the interpolation child; the Shi window
`[s - 2σ², s + σ²]` lies in the regular row domain because `δᵢ ≤ 1/100` and `σ ≤ 1/16`.

No `hCharts`, Prop 17.3, Cor 17.2, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, all-`Δ`, fixed-time nullity or `CentredSplitStaticLimit` (E2″) input
is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **Child 1: small curvature on backward parabolic balls under the floor**
(`Lem_improve_rrm_10`, TeX lines 7102–7106 and 7128–7135). Same hypotheses as
`CentredPastFlatUnderFloorStatement`, including the floor `r_Rm ≥ ρ` on the time-`(zᵢ - 1/8)`
ball `B(pᵢ, R)` over the window. Then there is `σ ∈ (0, 1/16]` such that for every `η > 0`,
eventually, for every `x` in that ball, every `s ∈ [zᵢ - 1/8, zᵢ - 1/16]`, every
`s' ∈ [s - σ², s]` and every `y` with `d_{g(s - σ²)}(x, y) < σ`, `|Rm|_{g(s')}(y) ≤ η`.

*Why true (TeX route).* Take `σ = min (ρ / c) (1/16)`, `c = c(dim)`. The floor at `(x, s)`
bounds `|Rm| ≤ (4/3)² ρ⁻²` on `B_{g(s)}(x, 3ρ/4) × [s - 9ρ²/16, s + 9ρ²/16]`; by distance
distortion and a first-exit argument, the backward ball `B_{g(s-σ²)}(x, σ) × [s - σ², s]`
lies in it. By contradiction along a subsequence, with points `(yᵢ, s'ᵢ)` in these balls
where `|Rm| > η`. The rows `𝔽`-converge, smoothly on `ℛ` (lines 7102–7106,
`Cor_RRstar_RR`). The floor, `d_{zᵢ - 1/8}(pᵢ, xᵢ) < R` and `r_Rm(pᵢ, zᵢ) ≥ 1` keep the
conjugate heat kernels based at `(xᵢ, sᵢ)` at bounded `W₁`-distance from those at the
centres, so `(xᵢ, sᵢ)` converges within the correspondence to a point of `ℛ`, and the
parabolic balls with the curvature bound converge smoothly into an unscathed parabolic ball
of `ℛ` (`SYNConvParabNbhd`). Its times are paper times `≤ -9/8 < -1`. The splitting maps
converge on `ℛ` (line 7128), `Thm_limit_from_strong_splitting` with `Prop_eps_reg_codim_2`
splits off `ℝ²` (lines 7130–7132), and `Thm_limit_from_static` (with `WA(2)` and the
scale-normalized staticity) gives `Ric ≡ 0`, hence `Rm ≡ 0`, on `ℛ_{(-∞,-1)}` (lines
7133–7135). Smooth convergence gives `|Rm|(yᵢ, s'ᵢ) → 0`, a contradiction. Size: this is the
Bamler core, well beyond 400 lines; it needs a further split (point capture into `ℛ` /
smooth convergence of the floored parabolic balls / `Rm ≡ 0` on `ℛ_{(-∞,-1)}`), each with
limit vocabulary.

*Refute verdict (adversarial).* Not vacuous: the paper's contradiction sequence satisfies
the hypotheses, and the floor is supplied by the sibling child `CentredPastRadiusFloor`.
Junk values: the base time `s - σ² ≥ zᵢ - 1/8 - 1/256` and the top time `s ≤ zᵢ - 1/16` lie in
`Icc (zᵢ - δᵢ⁻¹) (zᵢ + 100) ⊆ regular` (`δᵢ ≤ 1/100`), so only genuine Ricci-flow times are
used; `rm04` is the curvature of the actual metric `g(s')`. Quantifier order: `σ` depends on
`ρ` (and the dimension) only, before `η` and before `i`; uniformity in `i` is exactly what the
contradiction argument yields, and it holds for the full sequence because every hypothesis
is stable under passing to subsequences. No forward-time information is used. -/
def CentredPastSmallCurvatureUnderFloorStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  (∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1) →
  (∀ i, (z i).time + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)) →
  (∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)) →
    ∀ R ρ : ℝ, 0 < ρ →
    (∀ᶠ i in atTop, ∀ x : (X i).data.M,
      riemannianEDistOf ((X i).data.S.base.metric ((z i).time - 1 / 8)) (p i) x <
        ENNReal.ofReal R →
      ∀ s ∈ Icc ((z i).time - 1 / 8) ((z i).time - 1 / 16),
        ENNReal.ofReal ρ ≤ curvatureRadius (X i).data.S x s) →
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 16 ∧ ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ x : (X i).data.M,
      riemannianEDistOf ((X i).data.S.base.metric ((z i).time - 1 / 8)) (p i) x <
        ENNReal.ofReal R →
      ∀ s ∈ Icc ((z i).time - 1 / 8) ((z i).time - 1 / 16), ∀ s' ∈ Icc (s - σ ^ 2) s,
      ∀ y' : (X i).data.M,
        riemannianEDistOf ((X i).data.S.base.metric (s - σ ^ 2)) x y' < ENNReal.ofReal σ →
        Real.sqrt (normSq0S ((X i).data.S.base.metric s') y' 4
          ((X i).data.S.base.rm04 s' y')) ≤ η

/-- **Child 2: Shi bounds on a backward parabolic ball** (generic Ricci flow; Shi's local
derivative estimates, Chow–Lu–Ni Theorem 14.16, proved in the project as
`RicciFlow.Geometry.Flow.LocalInteriorShi.localInteriorShi`, plus distance distortion under
bounded curvature). For every `m` and `σ > 0` there are `C` and `h > 0` such that, for every
closed row `X`, point `x` and time `s` with `[s - 2σ², s + σ²]` in the regular domain: if
`|Rm|_{g(s')}(y) ≤ σ⁻²` whenever `s' ∈ [s - σ², s]` and `d_{g(s-σ²)}(x, y) < σ`, then every
`y` with `d_{g(s)}(x, y) < h` has `d_{g(s-σ²)}(x, y) < σ` and `|∇^k Rm|_{g(s)}(y) ≤ C` for
all `k ≤ m`.

*Why true (route).* `localInteriorShi` with `t₀ = s`, `T = σ²`, `K = σ⁻²`, `r = σ/2`,
`a = s - 2σ²`, `b = s + σ²` (the closed `g(s-σ²)`-ball of radius `σ/2` is compact, `M` being
closed; `Icc a b ⊆ regular ⊆ carrier`) bounds `|∇^k Rm|(y, s)` by
`localInteriorShiConst n k σ⁻² (σ/2) σ²` for `d_{g(s-σ²)}(x, y) ≤ σ/4`; take `C` the maximum
over `k ≤ m`. The norm bridge `nablaKRm04NormSqIntrinsic ↔ curvDerivNorm` is in
`ChartCurvDerivJetBoundProof.lean` / `ForwardWindowHamiltonProof.lean`. Distortion: on the
backward ball `|∂ₜ g| = 2|Ric| ≤ c(n) σ⁻² g`, so over time `σ²` the metrics `g(s - σ²)` and
`g(s)` are comparable with a factor `e^{c(n)}`; with `h = σ e^{-c(n)} / 8` a first-exit
argument keeps every `g(s)`-curve of length `< h` from `x` inside `B_{g(s-σ²)}(x, σ/4)`.
Size estimate: 250–400 lines (Shi application and norm bridge ~100, distortion along curves
and first exit ~200).

*Refute verdict (adversarial).* Not vacuous (any flat row satisfies it with `C = 0`).
Junk values: the regular-domain binder covers `[s - 2σ², s + σ²]`, which contains the Shi
window strictly inside an open regular interval, so the Ricci flow equation holds wherever it
is used. Quantifier order: `C` and `h` depend only on `m`, `σ` and the fixed model `E`, not
on `X`, `x` or `s`, as uniformity in `i` requires; this is right because Shi's constant and
the distortion factor are dimensional once `Kσ² = 1`. The output includes the ball
inclusion, which the assembly needs to transfer `C⁰` smallness from the base ball. -/
def RowBackwardShiBoundStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (m : ℕ) (σ : ℝ), 0 < σ → ∃ C h : ℝ, 0 < h ∧
    ∀ (X : ClosedUnitRicciSource.{u} E) (x : X.data.M) (s : ℝ),
    Icc (s - 2 * σ ^ 2) (s + σ ^ 2) ⊆ X.domain.regular →
    (∀ s' ∈ Icc (s - σ ^ 2) s, ∀ y : X.data.M,
      riemannianEDistOf (X.data.S.base.metric (s - σ ^ 2)) x y < ENNReal.ofReal σ →
      Real.sqrt (normSq0S (X.data.S.base.metric s') y 4 (X.data.S.base.rm04 s' y)) ≤
        σ⁻¹ ^ 2) →
    ∀ y : X.data.M, riemannianEDistOf (X.data.S.base.metric s) x y < ENNReal.ofReal h →
      riemannianEDistOf (X.data.S.base.metric (s - σ ^ 2)) x y < ENNReal.ofReal σ ∧
      ∀ k ≤ m, curvDerivNorm k (X.data.S.base.metric s) y ≤ C

/-- **Child 3: interpolation for curvature derivatives** (generic Riemannian geometry, one
fixed metric; Landau–Kolmogorov along geodesics). For every `m`, `C`, `h > 0` and `ε > 0`
there is `η > 0` such that, for every closed row `X`, time `s` and point `x`: if
`|∇^k Rm|_{g(s)} ≤ C` for all `k ≤ m + 1` and `|Rm|_{g(s)} ≤ η` on the `g(s)`-ball
`B(x, h)`, then `|∇^m Rm|_{g(s)}(x) ≤ ε`.

*Why true (route).* Induction on `j ≤ m`, shrinking the ball: suppose `|∇^{j-1} Rm| ≤ ηⱼ₋₁`
on `B(x', h_{j-1})`. For `x'` in the smaller ball, a unit vector `v` and a parallel
orthonormal frame along the geodesic `γ(t) = exp_{x'}(t v)` (defined for all `t`, `M` closed),
`φ(t) = ∇^{j-1} Rm(E…)(γ(t))` has `|φ| ≤ ηⱼ₋₁`, `φ'' = ∇^{j+1} Rm(γ', γ', E…)`, `|φ''| ≤ C'`,
so `|φ'(0)| ≤ 2ηⱼ₋₁/τ + C'τ/2` for `τ ≤ h_{j-1}/2` (the geodesic stays in the ball).
Optimising `τ` and summing over frame components gives
`|∇^j Rm| ≤ c(n, j) (√(ηⱼ₋₁ C) + ηⱼ₋₁ / h)`, which tends to `0` with `ηⱼ₋₁`. Only bounds up
to order `m + 1` enter. Size estimate: 300–500 lines (geodesics and parallel frames in the
library's tensor vocabulary are the cost); may need a further split into the one-step
Landau inequality and the induction.

*Refute verdict (adversarial).* Not vacuous (flat rows). Junk values: none, since `rm04 s` and
`curvDerivNorm` are the curvature of the smooth metric `g(s)` for every `s`, and no evolution
equation is used; no regular-time binder is needed. Quantifier order: `η` depends only on
`m`, `C`, `h`, `ε` and the dimension of the fixed model `E`, not on `X`, `s` or `x`; this is
right because the Landau step is scale-explicit and the frame sums are dimensional. Negative
`C` makes the hypothesis false at `y = x`, harmless; `m = 0` uses `|Rm| ≤ η` at `x` and the
comparison of `curvDerivNorm 0` with `|Rm|`. -/
def RowCurvatureInterpolationStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (m : ℕ) (C h ε : ℝ), 0 < h → 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ (X : ClosedUnitRicciSource.{u} E) (s : ℝ) (x : X.data.M),
    (∀ y : X.data.M, riemannianEDistOf (X.data.S.base.metric s) x y < ENNReal.ofReal h →
      ∀ k ≤ m + 1, curvDerivNorm k (X.data.S.base.metric s) y ≤ C) →
    (∀ y : X.data.M, riemannianEDistOf (X.data.S.base.metric s) x y < ENNReal.ofReal h →
      Real.sqrt (normSq0S (X.data.S.base.metric s) y 4 (X.data.S.base.rm04 s y)) ≤ η) →
    curvDerivNorm m (X.data.S.base.metric s) x ≤ ε

/-! ## The assembly -/

/-- The Shi window about a time of the past row window lies in the regular row domain. -/
theorem pastShiWindow_subset_regular {I : Set ℝ} {T δ σ s : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 100) (hσ : 0 < σ) (hσ' : σ ≤ 1 / 16)
    (hs : s ∈ Icc (T - 1 / 8) (T - 1 / 16))
    (h : Icc (splittingStart T δ 1) (T + 100) ⊆ I) :
    Icc (s - 2 * σ ^ 2) (s + σ ^ 2) ⊆ I := by
  have hσ2 : σ ^ 2 ≤ 1 / 256 := by nlinarith
  refine (Icc_subset_Icc ?_ ?_).trans h
  · have h100 : (100 : ℝ) ≤ δ⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hδ]
      linarith
    simp only [splittingStart, one_pow, mul_one]
    linarith [hs.1]
  · linarith [hs.2]

/-- **`CentredPastFlatUnderFloorStatement` over its three children.** Child 1 gives `σ`;
child 2 at `(m + 1, σ)` gives `C, h`; child 3 at `(m, C, h, ε)` gives `η`; child 1 at
`min η σ⁻²` then feeds both generic children, eventually in `i`. -/
theorem centredPastFlatUnderFloor_of_children
    (hsmall : CentredPastSmallCurvatureUnderFloorStatement.{u} E)
    (hshi : RowBackwardShiBoundStatement.{u} E)
    (hint : RowCurvatureInterpolationStatement.{u} E) :
    CentredPastFlatUnderFloorStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks hkt hy hyh hN hrad
    hsplit hstat hfib R ρ hρ hfl m ε hε
  obtain ⟨σ, hσ, hσ', hsm⟩ := hsmall hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB
    hreg hks hkt hy hyh hN hrad hsplit hstat hfib R ρ hρ hfl
  obtain ⟨C, h, hh, hCh⟩ := hshi (m + 1) σ hσ
  obtain ⟨η, hη, hηint⟩ := hint m C h ε hh hε
  have hη' : 0 < min η (σ⁻¹ ^ 2) := lt_min hη (by positivity)
  filter_upwards [hsm _ hη'] with i hi x hx s hs
  have hwin := pastShiWindow_subset_regular (hδ i) (hδ' i) hσ hσ' hs (hreg i)
  have hb := hCh (X i) x s hwin
    (fun s' hs' y' hy' => (hi x hx s hs s' hs' y' hy').trans (min_le_right _ _))
  refine hηint (X i) s x (fun y' hy' k hk => (hb y' hy').2 k hk) (fun y' hy' => ?_)
  exact (hi x hx s hs s ⟨sub_le_self _ (sq_nonneg σ), le_rfl⟩ y' (hb y' hy').1).trans
    (min_le_left _ _)

end RicciFlow.Bamler.Structure
