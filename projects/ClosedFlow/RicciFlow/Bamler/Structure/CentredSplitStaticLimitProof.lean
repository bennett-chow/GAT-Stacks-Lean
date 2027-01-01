/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredSplitStaticEntropyLimitProof

/-! # E2″ over the blow-down child and the fiber-limit child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7100–7161).

E2″ (`CentredSplitStaticLimitStatement`) has two independent parts:

* (a) the convergence of the centred entropies `𝒩_{pᵢ, sᵢ}(Λ²)` at every scale `Λ ≥ 1`
  along the selected subsequence;
* (b), (c) the pointed static two-split limit with its complete fiber component.

Part (a) is discharged here, with limit `0`, from the blow-down child
`CentredBlowDownEntropyStatement` (already a named child of `hLim`, TeX lines 7154–7160)
and the proved squeeze `centredEntropy_tendsto_zero_of_blowDown`: the full sequence
converges, so every subsequence does.

Part (b), (c) is the new named child `CentredSplitStaticFiberLimitStatement`, whose output
`CentredSplitStaticFiberLimit` carries every field of `CentredSplitStaticLimit` except the two
entropy fields, verbatim.

* `CentredSplitStaticFiberLimit.withZeroEntropy`: the assembly of the two parts;
* `centredSplitStaticLimit_of_children`: E2″ over the two children.

Induction staging: both children take `WorkingAssumptionStatement E 2` as a hypothesis,
exactly as E2″ does; no all-`Δ`, `hCharts`, Prop 17.3 or Cor 17.2 input is used.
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

/-- **E2″ without the entropy fields.** Every field of `CentredSplitStaticLimit` except
`entropyScale` and `entropy_converges`, verbatim: the pointed static split limit at the
centres `(p i, s i)` with its complete fiber component of curvature at most `4`. -/
structure CentredSplitStaticFiberLimit (k : ℕ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (p : ∀ i, (X i).data.M) (s : ℕ → ℝ) where
  /-- The selected subsequence. -/
  subsequence : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono subsequence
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

attribute [instance] CentredSplitStaticFiberLimit.topology CentredSplitStaticFiberLimit.charts
  CentredSplitStaticFiberLimit.smooth CentredSplitStaticFiberLimit.t2
  CentredSplitStaticFiberLimit.sigmaCompact

/-- **The fiber-limit child** (`Lem_improve_rrm_10`, TeX lines 7101–7150, up to and
excluding the blow-down). Same hypotheses as `CentredSplitStaticLimitStatement`; the output
is E2″ without its entropy fields.

*Why true.* Pass to a subsequence with `𝔽`-convergence of the rows pointed at the pole
(lines 7102–7106, Bamler III Thm 7.6, `ConeLimitRowCompactness`), smooth on `ℛ`
(`Cor_RRstar_RR`). By the Claim (lines 7111–7119) the centres converge to a regular
`x∞`, with an unscathed two-sided parabolic neighbourhood (here: `r_Rm(pᵢ, sᵢ) ≥ 1`
two-sided). Change of base point (line 7123) points the flows at the centres. The
splitting maps converge smoothly on `ℛ` (lines 7128–7129, `Lem_conv_P_star`), and
`Thm_limit_from_strong_splitting` with `Prop_eps_reg_codim_2` split `ℛ_{<s}` off `ℝ²`;
`Thm_limit_from_static` (conclusion (1) only, valid at `Δ = 2`) gives `Ric ≡ 0` there
(lines 7130–7135). The fiber `Σ∞` through `x∞` is totally geodesic; by the implicit function
theorem its points are limits of fiber points of `Σᵢ` (path lifting along `Σ∞` gives
intrinsic distance `< Dᵢ` eventually), so the intrinsic floor passes to the limit and the
fiber component is complete with `r_Rm ≥ 1/2` (lines 7137–7140). The component of `ℛ`
through `x∞` is a constant flat flow (lines 7141–7147); pseudolocality (Perelman, Sec. 10)
extends it as a constant flow past the centre time (line 7147), which is the `[0, η]` half
of `metric_converges`. `Limit` is that component at the centre time, with charts from the
smooth convergence. -/
def CentredSplitStaticFiberLimitStatement (E : Type uE) [NormedAddCommGroup E]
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
    Nonempty (CentredSplitStaticFiberLimit 2 X
      (fun i => splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))
      p (fun i => (z i).time))

/-- **Assembly.** A fiber limit together with full-sequence convergence of the centred
entropies to `0` at every scale `Λ ≥ 1` is an E2″ limit, with `entropyScale = 0`. -/
def CentredSplitStaticFiberLimit.withZeroEntropy {k : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {p : ∀ i, (X i).data.M} {s : ℕ → ℝ} (F : CentredSplitStaticFiberLimit k X y p s)
    (hN : ∀ Λ : ℝ, 1 ≤ Λ → Tendsto (fun i => pointedNashEntropy (X i).data.S.base.metric
      (X i).kernel (s i - Λ ^ 2) (s i) (p i)) atTop (𝓝 0)) :
    CentredSplitStaticLimit k X y p s where
  subsequence := F.subsequence
  strictMono := F.strictMono
  entropyScale := fun _ => 0
  entropy_converges Λ hΛ := (hN Λ hΛ).comp F.strictMono.tendsto_atTop
  Limit := F.Limit
  metric := F.metric
  coordinate := F.coordinate
  coordinate_smooth := F.coordinate_smooth
  basepoint := F.basepoint
  domain := F.domain
  domain_open := F.domain_open
  exhausts := F.exhausts
  chart := F.chart
  chart_smooth := F.chart_smooth
  lift := F.lift
  lift_spec := F.lift_spec
  lift_tendsto := F.lift_tendsto
  metric_converges := F.metric_converges
  coordinate_converges := F.coordinate_converges
  ricci_flat := F.ricci_flat
  local_split := F.local_split
  fiber_complete := F.fiber_complete
  fiber_curvature := F.fiber_curvature

/-- **E2″** (`CentredSplitStaticLimitStatement`, `Lem_improve_rrm_10` line 7150 limit), over
the fiber-limit child and the blow-down child. -/
theorem centredSplitStaticLimit_of_children
    (hFib : CentredSplitStaticFiberLimitStatement.{u} E)
    (hBlow : CentredBlowDownEntropyStatement.{u} E) :
    CentredSplitStaticLimitStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨F⟩ := hFib hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    h12 h13 h14 h15
  obtain ⟨ρ, hρ, hρδ, hN⟩ := hBlow hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11 h12 h13 h14 h15
  exact ⟨F.withZeroEntropy fun Λ hΛ => centredEntropy_tendsto_zero_of_blowDown hdim X p
    (fun i => (z i).time) δ h1 h6 h7 h8 ρ hρ hρδ hN Λ hΛ⟩

/-- **E2″ in dimension four**, over the two children. -/
theorem centredSplitStaticLimit_four
    (hFib : CentredSplitStaticFiberLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hBlow : CentredBlowDownEntropyStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    CentredSplitStaticLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)) :=
  centredSplitStaticLimit_of_children hFib hBlow

end RicciFlow.Bamler.Structure
