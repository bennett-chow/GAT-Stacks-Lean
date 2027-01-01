/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FactorTenImprovement
import RicciFlow.Bamler.Structure.ConeLimitEngine

/-! # E2″: the centred static two-split limit for the factor-ten improvement

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Lem_improve_rrm_10` (lines 7101–7150). The rows are normalized to `r = 1`.
Each row is split and almost static at its own centre `(pᵢ, sᵢ)`, with
`sᵢ = zᵢ.time` the time of a regular two-scalar fiber. The pole time
`X.time` lies at least `100` later. Each row carries an intrinsic fiber floor:
every point at intrinsic fiber distance `< Dᵢ` from `pᵢ` has `r_Rm ≥ 1/2`, and
`Dᵢ → ∞`.

The output, pointed at the limit `p∞` of the centres, has:
* (a) the limits of the pointed Nash entropies `𝒩_{pᵢ, sᵢ}(Λ²)` for all `Λ ≥ 1`;
* (b) a Ricci-flat static limit with local splitting off `ℝ^k` along the limit
  coordinates;
* (c) the fiber component `N₀` through `p∞` (the connected component of the
  level set of the limit coordinates). It is complete: sequences in `N₀` that
  are Cauchy for the limit distance converge in `N₀`. It has curvature
  `|Rm| ≤ 4` on all `1/2`-balls around its points.

The fiber hypothesis copies verbatim the intrinsic floor of
`FactorTenEntropyScaleStatement` (Chat A, `Prop173FactorTenImprovement.lean`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The intrinsic fiber floor of `FactorTenEntropyScaleStatement` at scale one,
at the plain centre `p`. Some point `q` of the regular two-dimensional fiber of
`z` lies over `p`. Every fiber point at intrinsic fiber distance `< D` from `q`
has curvature radius at least `1/2` at the fiber time. -/
def IntrinsicFiberFloorAt (X : ClosedUnitRicciSource.{u} E)
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (w : ℝ → X.data.M → ℝ≥0∞) (T₀ : ℝ) (L : ℝ≥0∞)
    (z : RegularTimeTwoScalarFiber (n := 2)
      (fun t => (X.data.S.base.metric t).transContinuousLinearEquiv e) (y 0) (y 1) w T₀ L)
    (p : X.data.M) (D : ℝ) : Prop :=
  let g := fun t => (X.data.S.base.metric t).transContinuousLinearEquiv e
  let _ := regularLevelChartedSpace z.firstSmooth z.first z.firstRegular
  let _ := regularLevelIsManifold z.firstSmooth z.first z.firstRegular
  let gL := regularLevelMetric (g z.time) z.firstSmooth z.first z.firstRegular
  let hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
      (fun x : {x : X.data.M // y 0 z.time x = z.first} => y 1 z.time x.1) :=
    z.secondSmooth.comp
      (contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
      {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
    regularLevelChartedSpace hhL z.second z.secondRegular
  let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
    regularLevelIsManifold hhL z.second z.secondRegular
  let gFiber : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
    regularLevelMetric gL hhL z.second z.secondRegular
  ∃ q : {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second},
    q.1.1 = p ∧
    ∀ p' : {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second},
      riemannianEDistOf gFiber q p' < ENNReal.ofReal D →
      ENNReal.ofReal (1 / 2) ≤ curvatureRadius X.data.S p'.1.1 z.time

/-- **E2″.** The centred static split limit of rows at centres `(p i, s i)`,
pointed at the limit of the centres. -/
structure CentredSplitStaticLimit (k : ℕ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (p : ∀ i, (X i).data.M) (s : ℕ → ℝ) where
  /-- The selected subsequence. -/
  subsequence : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono subsequence
  /-- (a) The limits of the centred entropies at the scales `Λ²`. -/
  entropyScale : ℝ → ℝ
  /-- (a) Convergence of the centred entropies at every scale `Λ ≥ 1`. -/
  entropy_converges : ∀ Λ : ℝ, 1 ≤ Λ →
    Tendsto (fun i => pointedNashEntropy (X (subsequence i)).data.S.base.metric
      (X (subsequence i)).kernel (s (subsequence i) - Λ ^ 2) (s (subsequence i))
      (p (subsequence i))) atTop (𝓝 (entropyScale Λ))
  /-- The regular part of the limit near the centres. -/
  Limit : Type u
  [topology : TopologicalSpace Limit]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin 4)) Limit]
  [smooth : IsManifold (𝓡 4) ∞ Limit]
  [t2 : T2Space Limit]
  [sigmaCompact : SigmaCompactSpace Limit]
  /-- The static limit metric. -/
  metric : SmoothRiemannianMetric (𝓡 4) Limit
  /-- The limit splitting coordinates. -/
  coordinate : Fin k → Limit → ℝ
  /-- The limit coordinates are smooth. -/
  coordinate_smooth : ∀ a, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (coordinate a)
  /-- The limit of the centres. -/
  basepoint : Limit
  /-- The open chart domains. -/
  domain : ℕ → Set Limit
  /-- The chart domains are open. -/
  domain_open : ∀ i, IsOpen (domain i)
  /-- The chart domains exhaust the limit. -/
  exhausts : ∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i
  /-- The spatial charts into the rows. -/
  chart : ∀ i, Limit → (X (subsequence i)).data.M
  /-- The charts are smooth on their domains. -/
  chart_smooth : ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (chart i) (domain i)
  /-- Lifts of the centres. -/
  lift : ℕ → Limit
  /-- The lifts are chart preimages of the centres on late rows. -/
  lift_spec : ∀ᶠ i in atTop, lift i ∈ domain i ∧ chart i (lift i) = p (subsequence i)
  /-- The lifts converge to the basepoint. -/
  lift_tendsto : Tendsto lift atTop (𝓝 basepoint)
  /-- Parabolic smooth convergence around the centre times, uniformly in time. -/
  metric_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit,
    ∀ K ⊆ c.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X (subsequence i)).data.S.base.metric
          (s (subsequence i)) (chart i) c)
        (limitMetricCoord metric c)
  /-- Smooth convergence of the splitting coordinates at the centre times. -/
  coordinate_converges : ∀ a : Fin k, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit,
    MapCInfConvergenceOnCompacts c.target
      (fun i z => y (subsequence i) a (s (subsequence i)) (chart i (c.symm z)))
      (fun z => coordinate a (c.symm z))
  /-- (b) The static limit is Ricci flat. -/
  ricci_flat : ∀ x : Limit, metricRicciAt metric x = 0
  /-- (b) Local isometric splitting off `ℝ^k` along the limit coordinates. -/
  local_split : ∀ x : Limit, ∃ V : Set (EuclideanSpace ℝ (Fin (4 - k)) ×
      EuclideanSpace ℝ (Fin k)), IsOpen V ∧
    ∃ ψ : EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k) → Limit,
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4) ∞
        ψ V ∧ InjOn ψ V ∧ IsOpen (ψ '' V) ∧ x ∈ ψ '' V ∧
      (∀ z ∈ V, Function.Injective (mfderiv
        𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4) ψ z)) ∧
      (∀ z ∈ V, ∀ a, coordinate a (ψ z) = z.2 a) ∧
      (∀ z ∈ V, ∀ v w : EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k),
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (0, v.2))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (0, w.2)) = inner ℝ v.2 w.2 ∧
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (v.1, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (0, w.2)) = 0) ∧
      (∀ z ∈ V, ∀ z' ∈ V, z.1 = z'.1 →
        ∀ v w : EuclideanSpace ℝ (Fin (4 - k)),
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (w, 0)) =
          metric.inner (ψ z')
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z' (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z' (w, 0)))
  /-- (c) Completeness of the fiber component through the basepoint, for the
  limit distance. -/
  fiber_complete : ∀ x : ℕ → Limit,
    (∀ j, x j ∈ connectedComponentIn
      {z | ∀ a, coordinate a z = coordinate a basepoint} basepoint) →
    (∀ η : ℝ, 0 < η → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      riemannianEDistOf metric (x i) (x j) < ENNReal.ofReal η) →
    ∃ xlim ∈ connectedComponentIn
      {z | ∀ a, coordinate a z = coordinate a basepoint} basepoint,
      Tendsto x atTop (𝓝 xlim)
  /-- (c) The curvature floor `r_Rm ≥ 1/2` along the fiber component. -/
  fiber_curvature : ∀ x ∈ connectedComponentIn
      {z | ∀ a, coordinate a z = coordinate a basepoint} basepoint,
    ∀ z, riemannianEDistOf metric x z < ENNReal.ofReal (1 / 2) →
      Real.sqrt (normSq0S metric z 4 (metricRm04At metric z)) ≤ 4

attribute [instance] CentredSplitStaticLimit.topology CentredSplitStaticLimit.charts
  CentredSplitStaticLimit.smooth CentredSplitStaticLimit.t2
  CentredSplitStaticLimit.sigmaCompact

/-- **E2″ producer** (`Lem_improve_rrm_10`, line 7150 limit). The rows of
`FactorTenEntropyScaleStatement` at `r = 1`, with tolerances `δ i → 0` and
fiber floors `D i → ∞`, have a centred static two-split limit for the
transformed coordinates `B(y - y(p))`. The working assumption at `Δ = 2` is
taken as a named hypothesis, as in E2′. -/
def CentredSplitStaticLimitStatement (E : Type uE) [NormedAddCommGroup E]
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
    Nonempty (CentredSplitStaticLimit 2 X
      (fun i => splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))
      p (fun i => (z i).time))

/-- E2″ together with the last step of the source (line 7150): the limit of the
centred entropies vanishes at every scale. In the source this comes from the
complete flat fiber, the flat `ℝ⁴` component (non-collapsing) and the
blow-down. Added for Chat A (option B); the frozen E2″ is unchanged. -/
structure CentredSplitStaticEntropyLimit (k : ℕ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (p : ∀ i, (X i).data.M) (s : ℕ → ℝ)
    extends CentredSplitStaticLimit k X y p s where
  /-- The limit entropies vanish at every scale `Λ ≥ 1`. -/
  entropy_zero : ∀ Λ : ℝ, 1 ≤ Λ → entropyScale Λ = 0

/-- **E2″ producer with vanishing limit entropy** (`Lem_improve_rrm_10`, line 7150,
including its last step). Same hypotheses as `CentredSplitStaticLimitStatement`. The rows of
`FactorTenEntropyScaleStatement` at `r = 1`, with tolerances `δ i → 0` and
fiber floors `D i → ∞`, have a centred static two-split limit for the
transformed coordinates `B(y - y(p))`. The working assumption at `Δ = 2` is
taken as a named hypothesis, as in E2′. -/
def CentredSplitStaticEntropyLimitStatement (E : Type uE) [NormedAddCommGroup E]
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
    Nonempty (CentredSplitStaticEntropyLimit 2 X
      (fun i => splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))
      p (fun i => (z i).time))

end RicciFlow.Bamler.Structure
