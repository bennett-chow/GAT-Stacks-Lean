/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatChartsInjectiveProof
import RicciFlow.Bamler.Structure.CentredPastFlatDevelopingChartsProof
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Exponential.Defs

/-! # Injectivity of the past flat developing charts over five children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, TeX lines
7146–7147: the past component is a constant flow on `ℝ⁴/Γ`, and `HKThmNLC` (Bamler I,
arXiv:2008.07093, Theorem 6.1) forces `Γ = 1`. `CentredPastFlatChartsInjOnStatement` (the
injectivity clause of `CentredPastFlatChartsInjectiveStatement`) is closed here over five
children, split between the Ricci flow input and generic Riemannian geometry. Write
`tᵢ = zᵢ - 1/8` for the first time of the window and `gᵢ = g(tᵢ)`.

* `PastSliceBallCurvatureDecayStatement` (lines 7101–7144): `|∇^m Rm|_{gᵢ} → 0` on the
  `gᵢ`-balls `B(pᵢ, R)`, along the full sequence. **Proved here** from the existing node
  `CentredPastCurvatureDecayStatement` by the subsequence-of-subsequence principle
  (`pastSliceBallCurvatureDecay_of_centredPastCurvatureDecay`).
* `PastSliceEntropyShiftStatement` (Bamler I entropy comparison, used at line 7116): the
  entropy bound `𝒩_{pᵢ, zᵢ}(δᵢ⁻¹) ≥ -A` moves to the base point `(pᵢ, tᵢ)` at the midpoint
  reference time, with a universal loss `C₀`.
* `SliceExpInjectivityOfEntropyStatement` (line 7147, `HKThmNLC` in its injectivity-radius
  form): an entropy lower bound and `|Rm| ≤ ρ⁻²` on `B(p, 2ρ)` give `exp_q` injective on the
  `ιρ`-ball at every `q ∈ B(p, ρ)`; glue over the proved
  `exists_uniform_expMap_injOn_of_pointedNashEntropy_lower_bound`.
* `FlatWindowSliceCoefficientsStatement` (generic calculus): `FlatWindowConverges` gives the
  `C²` convergence of the pulled-back coefficients `χᵢ^* gᵢ → δ` on compact sets, and
  `d_{gᵢ}(pᵢ, χᵢ x) < 2ρ` on `B(0, ρ)`, eventually.
* `PullbackCoincidenceRigidityStatement` (generic Riemannian geometry, coincidence rigidity):
  maps whose pulled-back coefficients converge in `C²` to `δ`, with `exp` injective on large
  balls at the image points, are eventually injective on every `B(0, R)`.

The assembly is `centredPastFlatChartsInjOn_of_children`.

No `hCharts`, Prop 17.3, Cor 17.2, `Unif`, `hOther`, Nash-transfer, `NoncollapsedRFLimit*`,
`ℛ = ℛ*`, fixed-time nullity, all-`φ`/all-`Δ` or `hBoot` input is used. `WA(2)` is passed
through unchanged to the existing node only.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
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

/-- **Child 1: curvature decay on the past slice balls, along the full sequence**
(`Lem_improve_rrm_10`, TeX lines 7101–7144). The row hypotheses of
`CentredPastFlatChartsInjOnStatement`; for every `R`, `m` and `ε > 0`, eventually
`|∇^m Rm|_{g(zᵢ - 1/8)} ≤ ε` on the time-`(zᵢ - 1/8)` ball `B(pᵢ, R)`.

*Why true.* `CentredPastCurvatureDecayStatement` gives this, on the whole window, along some
subsequence of any family of rows satisfying the hypotheses. The hypotheses pass to
subsequences (`δ ∘ ψ → 0`, `D ∘ ψ → ∞`, the rest are per row), so every subsequence has a
further subsequence along which the bound eventually holds; hence it eventually holds along
the full sequence. This is proved below
(`pastSliceBallCurvatureDecay_of_centredPastCurvatureDecay`, about 30 lines).

*Refute pass.* Not vacuous (the conclusion concerns actual curvature of the rows); the time
`zᵢ - 1/8` lies in the row regular binder `Icc (splittingStart zᵢ δᵢ 1) (zᵢ + 100)` since
`δᵢ ≤ 1/100`, so no junk metric is read; quantifier order `∀ R m ε, ∀ᶠ i` is the order the
paper's smooth convergence gives; uniform in `i` only through `∀ᶠ`. -/
def PastSliceBallCurvatureDecayStatement (E : Type uE) [NormedAddCommGroup E]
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
    BallCurvatureDecay X (fun i => (z i).time - 1 / 8) p (fun i => {(z i).time - 1 / 8})

/-- **Child 2: entropy at the past slice** (Bamler I, arXiv:2008.07093, the Nash entropy
comparison (Corollary 5.11 there; `pointedNashEntropy_comparison_on`) and
`HKCenterConstantRmBound` (Proposition 9.5 there); used in Bamler III at TeX line 7116). A
universal `C₀` (dimension `4`) such that: if the flow is regular on `[s, T + 100]` with the
kernel slab starting before `s`, `s + 100 ≤ T`, `𝒩_{p,T}(T - s) ≥ -A` and `r_Rm(p, T) ≥ 1`,
then the entropy at `(p, T - 1/8)` with reference the midpoint `σ = (s + (T - 1/8))/2` is
`≥ -(A + C₀)`.

*Why true.* Monotonicity in the scale gives `𝒩_σ(p, T) ≥ 𝒩_s(p, T) ≥ -A` (`σ ≥ s`). The
comparison at the common reference `σ` and slice `r = T - 1/8` gives
`𝒩_σ(p, T) - 𝒩_σ(p, r) ≤ √(n/(2(r - σ)) - R_min(σ)) · d_{W₁}^{r}(ν_{p,T;r}, δ_p)`, with
`R_min(σ) ≥ -n/(2(σ - s))` (maximum principle) and `r - σ, σ - s ≥ 49`, so the factor is at
most `1`. Since `|Rm| ≤ 1` on the parabolic ball `P(p, T; 1)`, an `H_n`-centre of `(p, T)` at
time `r` lies within a universal distance of `p` and `ν_{p,T;r}` has variance `≤ H_n/8`, so
the Wasserstein distance is bounded by a universal constant. Estimated 250–350 lines over the
Nash, variance and centre-transport library.

*Refute pass.* Not vacuous (all hypotheses hold for the rows); all times used lie in the
regular binder `[s, T + 100]`, so no junk metric or kernel enters; `C₀` is chosen before the
flow (uniform in `i`); the scale `r - σ ≥ 49` is bounded below, so the comparison factor
does not blow up. -/
def PastSliceEntropyShiftStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → ∃ C₀ : ℝ,
    ∀ (X : ClosedUnitRicciSource.{u} E) (p : X.data.M) (s T A : ℝ),
    X.kernelStart ≤ s → s + 100 ≤ T → Icc s (T + 100) ⊆ X.domain.regular →
    T + 100 ≤ X.time →
    -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel s T p →
    ENNReal.ofReal 1 ≤ curvatureRadius X.data.S p T →
    -(A + C₀) ≤ pointedNashEntropy X.data.S.base.metric X.kernel ((s + (T - 1 / 8)) / 2)
      (T - 1 / 8) p

/-- **Child 3: injectivity of `exp` near a noncollapsed nearly flat point** (Bamler III TeX
line 7147, `HKThmNLC` = Bamler I Theorem 6.1, in its injectivity-radius form). For every
entropy floor `Y` there is `ι > 0` such that: if the flow is regular on `[a, t]` (kernel slab
from before `a`), `ρ ≥ 1`, the reference `σ` is `100ρ²`-separated from `a` and from `t`,
`𝒩_σ(p, t) ≥ -Y` and `|Rm|_{g(t)} ≤ ρ⁻²` on `B_t(p, 2ρ)`, then `exp_q` of `g(t)` is injective
on the `ιρ`-ball at every `q ∈ B_t(p, ρ)`.

*Why true.* For `q ∈ B_t(p, ρ)`: the base-point Lipschitz bound of the Nash entropy at the
reference `σ` (`pointedNashEntropy_lipschitz_on`, with `R_min(σ) ≥ -n/(2(σ - a))`) costs at
most `√(n/(200ρ²) + n/(200ρ²)) · ρ = √(n/100)`; monotonicity in the scale moves the
reference to `t - ρ²` (`≥ σ`). So `𝒩_{q,t}(ρ²) ≥ -(Y + √(n/100))`, and `B_t(q, ρ) ⊆ B_t(p, 2ρ)`
carries `|Rm| ≤ ρ⁻²`. The proved
`exists_uniform_expMap_injOn_of_pointedNashEntropy_lower_bound` (volume noncollapsing plus
Cheeger–Gromov–Taylor) gives the injectivity with its `ι` for the floor `Y + √(n/100)`.
Estimated 150–250 lines (instances as in `ExpandingEntropyFlowLimit.lean`, the kernel and
smoothness restrictions to `[a, t]`, the Lipschitz and monotonicity steps).

*Refute pass.* Not vacuous; `ι` is chosen before the flow, the point and the scale (uniform
in `i` and `ρ`); the radius is `ιρ`, not `ρ`, so no false scale-free claim is made; every
time used lies in `[a, t]`, inside the regular hypothesis; the curvature ball `2ρ` contains
every `B_t(q, ρ)` by the triangle inequality. -/
def SliceExpInjectivityOfEntropyStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ), ∃ ι : ℝ, 0 < ι ∧
    ∀ (X : ClosedUnitRicciSource.{u} E) (p : X.data.M) (a σ t ρ : ℝ),
    X.kernelStart ≤ a → Icc a t ⊆ X.domain.regular → t ≤ X.time → 1 ≤ ρ →
    a + 100 * ρ ^ 2 ≤ σ → σ + 100 * ρ ^ 2 ≤ t →
    -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel σ t p →
    (∀ q ∈ riemannianBallOf (X.data.S.base.metric t) p (2 * ρ),
      curvDerivNorm 0 (X.data.S.base.metric t) q ≤ ρ⁻¹ ^ 2) →
    ∀ q ∈ riemannianBallOf (X.data.S.base.metric t) p ρ,
      InjOn (DifferentialGeometry.Geometry.Riemannian.Exponential.expMap
          (X.data.S.base.metric t) q)
        {v | Real.sqrt ((X.data.S.base.metric t).inner q v v) < ι * ρ}

/-- **Child 4: the window convergence read at the first slice** (generic calculus; the
smooth convergence of TeX lines 7141–7146 read in the developing charts). If the window
`[Sᵢ - 1/8, Sᵢ - 1/16]` is regular, the charts are centred developing charts and
`FlatWindowConverges` holds, then the pulled-back coefficient fields
`x ↦ (χᵢ^* g(Sᵢ - 1/8))(x)` converge in `C²` on compact sets to the constant Euclidean inner
product, and eventually `d_{g(Sᵢ - 1/8)}(pᵢ, χᵢ x) < 2ρ` for `x ∈ B(0, ρ)`.

*Why true.* At `σ = -1/8` the coefficient field is `x ↦ rowMetricCoord(-1/8, x, ·, ·)`,
bilinear in the last two slots. Its `r`-th `x`-derivative has operator norm the supremum over
unit `v, w` of the `r`-th `x`-derivative of `rowMetricCoord(-1/8, x, v, w) - ⟪v, w⟫`, a
partial derivative of the jointly smooth function (the window is regular and eventually
`K ⊆ Uᵢ`), hence bounded by the joint `iteratedFDeriv` that `FlatWindowConverges` controls
on `[-1/8, -1/16] × K × B̄ × B̄`. For the distance: `χᵢ 0 = pᵢ`, and eventually
`B̄(0, ρ) ⊆ Uᵢ`; the segment `s ↦ χᵢ(s x)` has `g`-length `∫₀¹ √((χᵢ^*g)(s x)(x, x)) ds
≤ √(3/2) ‖x‖ < 2ρ` once the coefficients are within `1/2` of `δ`. Estimated 250–350 lines
(restriction of `iteratedFDeriv` to an affine slice, operator norms of bilinear fields, the
length bound for `riemannianEDistOf`).

*Refute pass.* The row binder `Icc (Sᵢ - 1/8) (Sᵢ - 1/16) ⊆ regular` covers the window, so
the joint derivatives are those of the actual smooth flow, not junk; `C²` only (`q = 2` of
`FlatWindowConverges`); the distance bound has `2ρ`, not `ρ`, absorbing the `C⁰` error; it
is eventual in `i` for each fixed `ρ`, matching the hypotheses. -/
def FlatWindowSliceCoefficientsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (S : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M),
  (∀ i, Icc (S i - 1 / 8) (S i - 1 / 16) ⊆ (X i).domain.regular) →
  CentredDevelopingCharts X p U χ → FlatWindowConverges X S χ (-1 / 8) (-1 / 16) →
  (∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → MapCPConvergenceOn K 2
    (fun i => DifferentialGeometry.Geometry.pullbackMetricCoefficients
      ((X i).data.S.base.metric (S i - 1 / 8)) (χ i))
    (fun _ => (innerSL ℝ :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))) ∧
  (∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) ρ,
    riemannianEDistOf ((X i).data.S.base.metric (S i - 1 / 8)) (p i) (χ i x) <
      ENNReal.ofReal (2 * ρ))

/-- **Child 5: coincidence rigidity** (generic Riemannian geometry; the step `N = ℝⁿ ⇒ the
charts are injective` of TeX line 7147). Smooth maps `χᵢ` on open sets exhausting `ℝ⁴`
whose pulled-back coefficients `χᵢ^* gᵢ` converge in `C²` on compact sets to `δ`, such that
for every `ρ` eventually `exp` of `gᵢ` is injective on the `ρ`-ball at every point
`χᵢ x`, `x ∈ B(0, ρ)`, are eventually injective on every ball `B(0, R)`.

*Why true.* The differentials are eventually injective on compacts (as in
`FlatWindowConverges.eventually_mfderiv_injective`). Long joining geodesics: by LFR09
(`exists_short_geodesics_of_metric_C2_eventually`, limit `δ` on `U = B(0, ρ₁)`) applied to
the rescaled fields `x ↦ bᵢ(λx)` (still `C²`-convergent to `δ`; the chart geodesic equation
is invariant under `γ ↦ λγ`), eventually any `x, x' ∈ B(0, R)` are joined by a chart
`bᵢ`-geodesic `γ : [0, 1] → B(0, ρ₁)` with `bᵢ`-speed `≤ 2LR`. If `χᵢ x = χᵢ x'`, then
`χᵢ ∘ γ` is a `gᵢ`-geodesic loop (G10a) and G10b (`eq_of_pullback_geodesic_loop`, with
`ι = ρ > 2LR` and the injectivity of `exp` at `χᵢ(γ(1/2))`, `γ(1/2) ∈ B(0, ρ)`) gives
`x = x'`. Estimated 300–400 lines (rescaling of the LFR09 kernel, `C²` regularity of the
pulled-back coefficients, the complete metric instance of the closed `Mᵢ`).

*Refute pass.* The exp-injectivity hypothesis is not vacuous (supplied by children 1–4 with
radius `→ ∞`); the conclusion is only eventual for each fixed `R`, matching the parent; a
finite flat torus quotient is excluded by the hypothesis (there `exp` is not injective on
large balls), which is where `Γ = 1` enters; no flow or `FlatWindowConverges` value is read,
so there is no junk-time issue; `χᵢ` is used only where it is smooth (`K ⊆ Uᵢ`). -/
def PullbackCoincidenceRigidityStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (X : ℕ → ClosedUnitRicciSource.{u} E) (t : ℕ → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M),
  (∀ i, IsOpen (U i)) →
  (∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∀ᶠ i in atTop, K ⊆ U i) →
  (∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ∞ (χ i) (U i)) →
  (∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → MapCPConvergenceOn K 2
    (fun i => DifferentialGeometry.Geometry.pullbackMetricCoefficients
      ((X i).data.S.base.metric (t i)) (χ i))
    (fun _ => (innerSL ℝ :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))) →
  (∀ ρ : ℝ, ∀ᶠ i in atTop, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) ρ,
    InjOn (DifferentialGeometry.Geometry.Riemannian.Exponential.expMap
        ((X i).data.S.base.metric (t i)) (χ i x))
      {v | Real.sqrt (((X i).data.S.base.metric (t i)).inner (χ i x) v v) < ρ}) →
  ∀ R : ℝ, ∀ᶠ i in atTop, InjOn (χ i) (Metric.ball 0 R)

/-! ## Child 1 over the existing curvature decay node -/

/-- **Child 1 from `CentredPastCurvatureDecayStatement`.** Every subsequence of the rows
satisfies the hypotheses, so has a further subsequence along which the ball curvature decay
holds on the window; hence it holds eventually along the full sequence at the slice
`zᵢ - 1/8`. -/
theorem pastSliceBallCurvatureDecay_of_centredPastCurvatureDecay
    (h : CentredPastCurvatureDecayStatement.{u} E) :
    PastSliceBallCurvatureDecayStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks hkt hy hyh hN hrad
    hsplit hstat hfloor R m ε hε
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨ψ, hψ, hbad⟩ := Filter.extraction_of_frequently_atTop hcon
  obtain ⟨θ, -, hdec⟩ := h hdim hWA A (fun i => X (ψ i)) (fun i => e (ψ i))
    (fun i => y (ψ i)) (fun i => w (ψ i)) (fun i => T₀ (ψ i)) (fun i => L (ψ i))
    (fun i => z (ψ i)) (fun i => p (ψ i)) (fun i => B (ψ i)) (fun i => δ (ψ i))
    (fun i => D (ψ i)) (fun i => hδ (ψ i)) (hδ0.comp hψ.tendsto_atTop) (fun i => hδ' (ψ i))
    (hD.comp hψ.tendsto_atTop) (fun i => hB (ψ i)) (fun i => hreg (ψ i))
    (fun i => hks (ψ i)) (fun i => hkt (ψ i)) (fun i j => hy (ψ i) j)
    (fun i j => hyh (ψ i) j) (fun i => hN (ψ i)) (fun i => hrad (ψ i))
    (fun i => hsplit (ψ i)) (fun i => hstat (ψ i)) (fun i => hfloor (ψ i))
  obtain ⟨k, hk⟩ := (hdec R m ε hε).exists
  apply hbad (θ k)
  intro x hx s hs
  rw [mem_singleton_iff] at hs
  subst hs
  exact hk x hx _ ⟨le_rfl, by linarith⟩

/-! ## The assembly -/

/-- **`CentredPastFlatChartsInjOnStatement` over its five children.** Child 4 gives the
coefficient convergence and the distance bound; children 1–3 give, for every `ρ`, eventually
the injectivity of `exp` on the `ρ`-ball at every chart image `χᵢ x`, `x ∈ B(0, ρ)` (radius
`ρ' = ρ₀/ι + 2ρ₀`, `ρ₀ = max ρ 1`, admissible once `δᵢ⁻¹ ≥ 200ρ'² + 1`); child 5 concludes. -/
theorem centredPastFlatChartsInjOn_of_children
    (h1 : PastSliceBallCurvatureDecayStatement.{u} E)
    (h2 : PastSliceEntropyShiftStatement.{u} E)
    (h3 : SliceExpInjectivityOfEntropyStatement.{u} E)
    (h4 : FlatWindowSliceCoefficientsStatement.{u} E)
    (h5 : PullbackCoincidenceRigidityStatement.{u} E) :
    CentredPastFlatChartsInjOnStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks hkt hy hyh hN hrad
    hsplit hstat hfloor φ hφ U χ hdev hflat
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hwin : ∀ i, Icc ((z (φ i)).time - 1 / 8) ((z (φ i)).time - 1 / 16) ⊆
      (X (φ i)).domain.regular := fun i =>
    pastWindow_subset_regular (X (φ i)) (hδ (φ i)) (hδ' (φ i)) (hreg (φ i))
  obtain ⟨hcoef, hdist⟩ := h4 (fun i => X (φ i)) (fun i => (z (φ i)).time)
    (fun i => p (φ i)) U χ hwin hdev hflat
  have hdec := h1 hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks hkt hy hyh hN
    hrad hsplit hstat hfloor
  obtain ⟨C₀, hC₀⟩ := h2 hdim
  obtain ⟨ι, hι, hexp⟩ := h3 (A + C₀)
  refine h5 (fun i => X (φ i)) (fun i => (z (φ i)).time - 1 / 8) U χ (fun i => (hdev.1 i).1)
    hdev.2.1 hdev.2.2 hcoef ?_
  intro ρ
  set ρ₀ : ℝ := max ρ 1
  have hρ₀1 : 1 ≤ ρ₀ := le_max_right _ _
  have hdiv : 0 ≤ ρ₀ / ι := div_nonneg (by linarith) hι.le
  set ρ' : ℝ := ρ₀ / ι + 2 * ρ₀ with hρ'
  have hρ'1 : 1 ≤ ρ' := by linarith
  have hρ'2 : 2 * ρ₀ ≤ ρ' := by linarith
  have hρ'sq : 1 ≤ ρ' ^ 2 := by nlinarith
  have hιρ' : ρ₀ ≤ ι * ρ' := by
    have h : ι * ρ' = ρ₀ + ι * (2 * ρ₀) := by
      rw [hρ', mul_add, mul_div_cancel₀ _ hι.ne']
    rw [h]
    have : 0 ≤ ι * (2 * ρ₀) := mul_nonneg hι.le (by linarith)
    linarith
  set c : ℝ := (200 * ρ' ^ 2 + 1)⁻¹ with hc
  have hcpos : 0 < c := by positivity
  have hδsmall : ∀ᶠ i in atTop, δ (φ i) ∈ Iic c :=
    (hδ0.comp hφ.tendsto_atTop) (Iic_mem_nhds hcpos)
  have hcurv := hφ.tendsto_atTop.eventually (hdec (2 * ρ') 0 (ρ'⁻¹ ^ 2) (by positivity))
  filter_upwards [hδsmall, hcurv, hdist ρ₀ (by linarith)] with i hi hci hdi x hx
  have hinvδ : 200 * ρ' ^ 2 + 1 ≤ (δ (φ i))⁻¹ := by
    have h := inv_anti₀ (hδ (φ i)) hi
    rwa [hc, inv_inv] at h
  have hss : splittingStart (z (φ i)).time (δ (φ i)) 1 = (z (φ i)).time - (δ (φ i))⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hent := hC₀ (X (φ i)) (p (φ i)) (splittingStart (z (φ i)).time (δ (φ i)) 1)
    (z (φ i)).time A (hks (φ i)) (by linarith) (hreg (φ i)) (hkt (φ i)) (hN (φ i))
    (hrad (φ i))
  have hxρ₀ : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) ρ₀ :=
    Metric.ball_subset_ball (le_max_left _ _) hx
  have hmem : χ i x ∈ riemannianBallOf
      ((X (φ i)).data.S.base.metric ((z (φ i)).time - 1 / 8)) (p (φ i)) ρ' :=
    lt_of_lt_of_le (hdi x hxρ₀) (ENNReal.ofReal_le_ofReal hρ'2)
  have hInj := hexp (X (φ i)) (p (φ i)) (splittingStart (z (φ i)).time (δ (φ i)) 1)
    ((splittingStart (z (φ i)).time (δ (φ i)) 1 + ((z (φ i)).time - 1 / 8)) / 2)
    ((z (φ i)).time - 1 / 8) ρ' (hks (φ i))
    ((Icc_subset_Icc le_rfl (by linarith)).trans (hreg (φ i))) (by linarith [hkt (φ i)])
    hρ'1 (by linarith) (by linarith) hent (fun q hq => hci q hq _ (mem_singleton _))
    (χ i x) hmem
  refine hInj.mono fun v hv => ?_
  have hv' : Real.sqrt (((X (φ i)).data.S.base.metric ((z (φ i)).time - 1 / 8)).inner
      (χ i x) v v) < ρ := hv
  exact hv'.trans_le ((le_max_left ρ 1).trans hιρ')

end RicciFlow.Bamler.Structure
