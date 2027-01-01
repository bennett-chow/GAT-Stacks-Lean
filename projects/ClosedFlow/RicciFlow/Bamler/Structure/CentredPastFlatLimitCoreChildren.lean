/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastRadiusFloorProof
import RicciFlow.Bamler.Structure.CentredPastFlatUnderFloorProof
import RicciFlow.Bamler.Structure.Prop173WorkingAssumptionTwo

/-! # One shared set of children for the past flat-limit core of `Lem_improve_rrm_10`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7095–7144). Units as in `CentredPastCurvatureDecayProof.lean`: `r = 1` in the rows,
the paper's `r² = 2`, `t₀ = -1`; row time `τ` is paper time `-1 + 2 (τ - zᵢ)`. The *enlarged
past window* `[zᵢ - 3/16, zᵢ - 1/32]` is the paper's `[-11/8, -17/16] ⊂ (-3/2, -1)`, and the
*past ball* is the time-`(zᵢ - 1/8)` ball `B(pᵢ, R)` (paper time `-5/4`, radius `√2 R`).

Two frozen targets are closed here over the same children:

* `CentredPastWindowCurvatureBoundStatement` (`CentredPastRadiusFloorProof.lean`), by
  `centredPastWindowCurvatureBound_of_children`, over child 1 only;
* `CentredPastSmallCurvatureUnderFloorStatement` (`CentredPastFlatUnderFloorProof.lean`), by
  `centredPastSmallCurvatureUnderFloor_of_children`, over children 1, 2 and 3.

The children:

1. `CentredPastEnlargedRadiusFloorStatement` (Bamler core, lines 7101–7119 and 7128–7144: the
   `𝔽`-limit, the Claim, `Rm ≡ 0` on `ℛ_{(-∞,-1)}`, the complete flat fiber, the flat `ℝ⁴/Γ`
   component, and capture of the past balls): a uniform curvature-radius floor on the past
   balls over the enlarged window.
2. `CentredPastEnlargedFlatUnderFloorStatement` (Bamler core, lines 7102–7106 and 7128–7135:
   smooth convergence on `ℛ` and `Rm ≡ 0` on `ℛ_{(-∞,-1)}`): under such a floor, `|Rm| → 0`
   uniformly on the past balls over the enlarged window.
3. `RowBackwardBallInPastBallStatement` (generic Ricci flow: distance distortion under a
   curvature bound and a first-exit argument): backward balls of a fixed small radius about
   points of the past ball lie in the past ball of radius one larger.

Prop 16.1 (`Prop_eps_reg_codim_2`, TeX line 5862) enters only through children 1 and 2, as
the frozen `EpsRegCodimTwoDomainStatement`, a named binder of both assemblies. Its statement
lives in `Prop173WorkingAssumptionTwo.lean`, whose imports are `WorkingAssumption` →
`SplitStaticCounterexamples`, `ScaleNormalizedStatic`; its binders (closed unit sources,
`splittingStart`, `pointedNashEntropy`, `IsStronglySplit`, `ClosedUnitRicciSource.radius`)
mention neither `CentredSplitStaticEntropyLimit`, `hLim` nor anything of the A1 tree.

The generic step `|Rm| ≤ (ρ/2)⁻² wherever r_Rm ≥ ρ` is proved here
(`sqrt_normSq_rm_le_of_le_curvatureRadius`), from the definition of `r_Rm`.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, all-`Δ`/all-`φ`, fixed-time nullity, `prop161_frontier`,
`cor162_canonical_frontier` or `CentredSplitStaticLimit` (E2″) input is used.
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

/-! ## The shared children -/

/-- **Child 1: the curvature-radius floor on the past balls over the enlarged window**
(`Lem_improve_rrm_10`, TeX lines 7101–7119 and 7128–7144). Given Prop 16.1 and the row
hypotheses of `CentredPastWindowCurvatureBoundStatement`: for every `R` there is `ρ > 0` such
that eventually `r_Rm(x, s) ≥ ρ` for every `x` in the time-`(zᵢ - 1/8)` ball `B(pᵢ, R)` and
every `s ∈ [zᵢ - 3/16, zᵢ - 1/32]`.

*Why true (TeX route).* By contradiction along a subsequence with points where
`r_Rm(xᵢ, sᵢ) → 0`. (a) The rows `𝔽`-converge, pointed at `(pᵢ, zᵢ + 1/2)` (paper time `0`),
smoothly on `ℛ` (lines 7102–7106, `Cor_RRstar_RR`; in Lean `limitRowRegularStar`); the Claim
(lines 7111–7119, `HKCenterConstantRmBound`, `SYNConvParabNbhd`, `r_Rm(pᵢ, zᵢ) ≥ 1`) gives a
regular limit `x∞` of `(pᵢ, zᵢ)` with an unscathed two-sided neighbourhood. (b) The splitting
maps converge on `ℛ` (line 7128); `Thm_limit_from_strong_splitting` (Lean
`LimitFromStrongSplittingStatement`), Prop 16.1 and `Thm_limit_from_static` give
`ℛ_{(-∞,-1)} ≅ ℛ' × ℝ²` and `Rm ≡ 0` there (lines 7130–7135). (c) The fiber floor
(`IntrinsicFiberFloorAt`, `Dᵢ → ∞`) passes to the limit: the fiber component through `x∞`
is complete and survives over `(-3/2, -1/2)`, so the component of `ℛ_{(-3/2,-1)}` through the
worldline of `x∞` is the constant flow on a complete flat `ℝ⁴/Γ` (lines 7136–7144). (d)
Capture: almost-isometric charts from the compact ball of radius `√2 R + 1` of that complete
flat slice cover the row ball `B(pᵢ, R)` at time `zᵢ - 1/8` (first exit along row geodesics
from `pᵢ`), and the worldlines stay in the constant flow over the enlarged window; there
`|Rm| → 0` uniformly, so `r_Rm ≥ ρ` for a fixed `ρ` (small enough that the parabolic
`ρ`-neighbourhoods stay before paper time `-1`), contradicting `r_Rm(xᵢ, sᵢ) → 0`.
Size: well beyond 400 lines (the whole Bamler core). It cannot be split further in the row
vocabulary: steps (a)–(d) speak about one `𝔽`-limit, so the next split needs a `LimitRow`
adapter for these rows, pointed at `(pᵢ, zᵢ + 1/2)` (entropy at that base from the hypothesis
at `(pᵢ, zᵢ)`), after which (b) is `LimitFromStrongSplittingStatement` + `SplitFlatness`
(with the static step), (a) is `limitRowRegularStar` + the Claim, and (c), (d) are separate.

*Refute verdict (adversarial).* Not vacuous: the paper's counterexample sequence satisfies the
hypotheses, and Prop 16.1 is a true frozen statement. Junk values: the enlarged window lies in
`Icc (zᵢ - δᵢ⁻¹) (zᵢ + 100) ⊆ regular` (`δᵢ ≤ 1/100`), so `r_Rm` is the radius of the genuine
flow; `curvatureRadius` intersects its parabolic balls with the domain, which only helps.
Quantifier order: `ρ` depends on `R` only, before `i`; uniformity in `i` is what the
contradiction argument gives, and the full sequence is covered because every hypothesis is
stable under subsequences. The window ends at paper time `-17/16 < -1`, inside the flat
interval, and the floor `ρ` may be taken below `1/8`, so no future-side flatness is used. The
delicate step is (d), the capture of whole row balls (not only of limit points), which uses
the completeness of the flat slice. -/
def CentredPastEnlargedRadiusFloorStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  EpsRegCodimTwoDomainStatement.{u} E →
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
    ∀ R : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ x : (X i).data.M,
      riemannianEDistOf ((X i).data.S.base.metric ((z i).time - 1 / 8)) (p i) x <
        ENNReal.ofReal R →
      ∀ s ∈ Icc ((z i).time - 1 / 8 - 1 / 16) ((z i).time - 1 / 8 + 3 / 32),
        ENNReal.ofReal ρ ≤ curvatureRadius (X i).data.S x s

/-- **Child 2: flatness under a floor on the past balls over the enlarged window**
(`Lem_improve_rrm_10`, TeX lines 7102–7106 and 7128–7135). Given Prop 16.1 and the row
hypotheses: if eventually `r_Rm ≥ ρ` on the past ball `B(pᵢ, R)` over the enlarged window,
then for every `η > 0`, eventually `|Rm| ≤ η` there.

*Why true (TeX route).* By contradiction along a subsequence with points `(xᵢ, sᵢ)` of the
region where `|Rm| > η`. (a) The rows `𝔽`-converge, smoothly on `ℛ` (lines 7102–7106,
`Cor_RRstar_RR`, Lean `limitRowRegularStar`). The floor, `d_{zᵢ - 1/8}(pᵢ, xᵢ) < R` and
`r_Rm(pᵢ, zᵢ) ≥ 1` keep the conjugate heat kernels based at `(xᵢ, sᵢ)` at bounded
`W₁`-distance from those at `(pᵢ, zᵢ - 1/8)`, so after a subsequence `(xᵢ, sᵢ)` converges
within the correspondence, and the `ρ`-parabolic balls with `|Rm| ≤ ρ⁻²` converge smoothly
into an unscathed parabolic ball of `ℛ` (`SYNConvParabNbhd`) about the limit point, whose time
is a paper time `≤ -17/16 < -1`. (b) The splitting maps converge on `ℛ` (line 7128);
`Thm_limit_from_strong_splitting` with Prop 16.1 splits off `ℝ²` (lines 7130–7132) and
`Thm_limit_from_static` (with `WA(2)` and the scale-normalized staticity) gives `Ric ≡ 0`,
hence `Rm ≡ 0`, on `ℛ_{(-∞,-1)}` (lines 7133–7135). Smooth convergence gives
`|Rm|(xᵢ, sᵢ) → 0`, a contradiction. Size: well beyond 400 lines; it shares (a) and (b) with
child 1, and the next split, at the same `LimitRow` adapter, is (a) point capture into `ℛ` /
(b) `Rm ≡ 0` on `ℛ_{(-∞,-1)}` / smooth convergence of `|Rm|` at captured points.

*Refute verdict (adversarial).* Not vacuous: child 1 supplies the floor for every `R`.
Junk values: every time used lies in the enlarged window, inside
`Icc (zᵢ - δᵢ⁻¹) (zᵢ + 100) ⊆ regular`; `rm04 s` is the curvature of the actual metric `g(s)`.
Quantifier order: `ρ` and `R` are given, then `η`, then eventually in `i`; uniform in `i` by
the contradiction argument, and valid for the full sequence because all hypotheses pass to
subsequences. The floor is used only to place the limit points in `ℛ`; without it the
statement would need child 1's capture argument. No forward-time information is used. -/
def CentredPastEnlargedFlatUnderFloorStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  EpsRegCodimTwoDomainStatement.{u} E →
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
      ∀ s ∈ Icc ((z i).time - 1 / 8 - 1 / 16) ((z i).time - 1 / 8 + 3 / 32),
        ENNReal.ofReal ρ ≤ curvatureRadius (X i).data.S x s) →
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ x : (X i).data.M,
      riemannianEDistOf ((X i).data.S.base.metric ((z i).time - 1 / 8)) (p i) x <
        ENNReal.ofReal R →
      ∀ s ∈ Icc ((z i).time - 1 / 8 - 1 / 16) ((z i).time - 1 / 8 + 3 / 32),
        Real.sqrt (normSq0S ((X i).data.S.base.metric s) x 4
          ((X i).data.S.base.rm04 s x)) ≤ η

/-- **Child 3: backward balls stay in the enlarged past ball** (generic Ricci flow: distance
distortion under bounded curvature and a first-exit argument). For every `K` there is
`σ ∈ (0, 1/16]` such that, for every closed row `X`, point `p`, time `t₀` and radius `R` with
`[t₀ - 1/16, t₀ + 3/32]` in the regular domain: if `|Rm| ≤ K` on the time-`t₀` ball
`B(p, R + 1)` at every time of `[t₀ - 1/16, t₀ + 3/32]`, then for every `x` in `B_{t₀}(p, R)`,
every `s ∈ [t₀, t₀ + 1/16]` and every `y` with `d_{g(s - σ²)}(x, y) < σ`,
`d_{g(t₀)}(p, y) < R + 1`.

*Why true (route).* `s - σ² ∈ [t₀ - 1/256, t₀ + 1/16]` lies in the window. On the open set
`U = {d_{t₀}(p, ·) < R + 1}` the Ricci flow equation `∂ₜ g = -2 Ric` and `|Ric| ≤ c(n) K` give
`g(t₀) ≤ e^{c(n) |K| / 8} g(s - σ²)`. Take `σ = min (1/16) (e^{-c(n)|K|/16} / 2)`. A
`g(s - σ²)`-curve from `x` to `y` of length `< σ` has `g(t₀)`-length `< 1/2` while it stays in
`U`; by first exit (continuity of `d_{t₀}(p, ·)`, `U` open) it never leaves
`{d_{t₀}(p, ·) ≤ R + 1/2}`, so `d_{t₀}(p, y) < R + 1`. Same ingredients as
`RowRadiusFloorOfCurvatureBoundStatement` (`CentredPastRadiusFloorProof.lean`) and the
distortion half of `RowBackwardShiBoundStatement`. Size estimate: 250–400 lines (metric
comparison along a curve ~150, first exit ~100, bookkeeping).

*Refute verdict (adversarial).* Not vacuous (flat rows, every `σ`). Junk values: the
regular-domain binder covers the whole window `[t₀ - 1/16, t₀ + 3/32]`, which contains both
`t₀` and `s - σ²`, so the evolution equation holds on every time used. Quantifier order: `σ`
depends on `K` (and the dimension of the fixed model `E`) only, not on `X`, `p`, `t₀`, `R`,
as the assemblies' uniformity in `i` requires; the distortion factor is dimensional once the
time gap is fixed. `R ≤ 0` makes the conclusion vacuous; `K < 0` makes the hypothesis
false at `p` unless the ball is empty. The row manifold is connected, so `d_{g(s - σ²)} < σ`
is realized by curves. -/
def RowBackwardBallInPastBallStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ K : ℝ, ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 16 ∧
    ∀ (X : ClosedUnitRicciSource.{u} E) (p : X.data.M) (t₀ R : ℝ),
    Icc (t₀ - 1 / 16) (t₀ + 3 / 32) ⊆ X.domain.regular →
    (∀ x : X.data.M,
      riemannianEDistOf (X.data.S.base.metric t₀) p x < ENNReal.ofReal (R + 1) →
      ∀ s ∈ Icc (t₀ - 1 / 16) (t₀ + 3 / 32),
        Real.sqrt (normSq0S (X.data.S.base.metric s) x 4 (X.data.S.base.rm04 s x)) ≤ K) →
    ∀ x : X.data.M, riemannianEDistOf (X.data.S.base.metric t₀) p x < ENNReal.ofReal R →
      ∀ s ∈ Icc t₀ (t₀ + 1 / 16), ∀ y : X.data.M,
        riemannianEDistOf (X.data.S.base.metric (s - σ ^ 2)) x y < ENNReal.ofReal σ →
        riemannianEDistOf (X.data.S.base.metric t₀) p y < ENNReal.ofReal (R + 1)

/-! ## A generic bound from the curvature radius -/

/-- A curvature-radius floor `ρ` at a time of the domain bounds `|Rm| ≤ (ρ/2)⁻²` there. -/
theorem sqrt_normSq_rm_le_of_le_curvatureRadius (X : ClosedUnitRicciSource.{u} E)
    {x : X.data.M} {s ρ : ℝ} (hρ : 0 < ρ) (hs : s ∈ X.domain.carrier)
    (h : ENNReal.ofReal ρ ≤ curvatureRadius X.data.S x s) :
    Real.sqrt (normSq0S (X.data.S.base.metric s) x 4 (X.data.S.base.rm04 s x)) ≤
      (ρ / 2)⁻¹ ^ 2 := by
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hlt : ENNReal.ofReal (ρ / 2) < curvatureRadius X.data.S x s :=
    ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (half_lt_self hρ)).trans_le h
  have hr := isCurvatureRadius_of_lt X.data.S hρ2 hlt
  refine hr.2 s hs ?_ x ?_
  · rw [sub_self, abs_zero]
    positivity
  · change riemannianEDistOf (X.data.S.base.metric s) x x < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hρ2

/-! ## The assemblies -/

/-- **`CentredPastWindowCurvatureBoundStatement` over child 1.** Child 1 at `R` gives `ρ`;
`K = (ρ/2)⁻²`. -/
theorem centredPastWindowCurvatureBound_of_children
    (hP161 : EpsRegCodimTwoDomainStatement.{u} E)
    (hfloor : CentredPastEnlargedRadiusFloorStatement.{u} E) :
    CentredPastWindowCurvatureBoundStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks hkt hy hyh hN hrad
    hsplit hstat hfib R
  obtain ⟨ρ, hρ, hfl⟩ := hfloor hP161 hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB
    hreg hks hkt hy hyh hN hrad hsplit hstat hfib R
  refine ⟨(ρ / 2)⁻¹ ^ 2, ?_⟩
  filter_upwards [hfl] with i hi x hx s hs
  exact sqrt_normSq_rm_le_of_le_curvatureRadius (X i) hρ
    ((X i).domain.regular_subset
      (enlargedPastWindow_subset_regular (hδ i) (hδ' i) (hreg i) hs))
    (hi x hx s hs)

/-- **`CentredPastSmallCurvatureUnderFloorStatement` over children 1, 2 and 3.** Child 1 at
`R + 1` gives a floor `ρ₁`, hence `|Rm| ≤ K = (ρ₁/2)⁻²` on the past ball `B(pᵢ, R + 1)`; child 3
at `K` gives `σ`, so the backward balls lie in `B(pᵢ, R + 1)` over the enlarged window; child
2 at `(R + 1, ρ₁, η)` gives the smallness there. The given floor is not needed. -/
theorem centredPastSmallCurvatureUnderFloor_of_children
    (hP161 : EpsRegCodimTwoDomainStatement.{u} E)
    (hfloor : CentredPastEnlargedRadiusFloorStatement.{u} E)
    (hflat : CentredPastEnlargedFlatUnderFloorStatement.{u} E)
    (hball : RowBackwardBallInPastBallStatement.{u} E) :
    CentredPastSmallCurvatureUnderFloorStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks hkt hy hyh hN hrad
    hsplit hstat hfib R _ρ _hρ _hfl
  obtain ⟨ρ₁, hρ₁, hfl₁⟩ := hfloor hP161 hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB
    hreg hks hkt hy hyh hN hrad hsplit hstat hfib (R + 1)
  obtain ⟨σ, hσ, hσ', hbl⟩ := hball ((ρ₁ / 2)⁻¹ ^ 2)
  refine ⟨σ, hσ, hσ', fun η hη => ?_⟩
  have hsm := hflat hP161 hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks hkt hy
    hyh hN hrad hsplit hstat hfib (R + 1) ρ₁ hρ₁ hfl₁ η hη
  filter_upwards [hfl₁, hsm] with i hi hi' x hx s hs s' hs' y' hy'
  have hwin := enlargedPastWindow_subset_regular (hδ i) (hδ' i) (hreg i)
  have hσ2 : σ ^ 2 ≤ 1 / 256 := by nlinarith
  have hs₂ : s ∈ Icc ((z i).time - 1 / 8) ((z i).time - 1 / 8 + 1 / 16) := by
    refine ⟨hs.1, ?_⟩
    linarith [hs.2]
  have hy'R := hbl (X i) (p i) ((z i).time - 1 / 8) R hwin
    (fun x' hx' s'' hs'' => sqrt_normSq_rm_le_of_le_curvatureRadius (X i) hρ₁
      ((X i).domain.regular_subset (hwin hs'')) (hi x' hx' s'' hs'')) x hx s hs₂ y' hy'
  refine hi' y' hy'R s' ⟨?_, ?_⟩
  · linarith [hs'.1, hs.1]
  · linarith [hs'.2, hs.2]

end RicciFlow.Bamler.Structure
