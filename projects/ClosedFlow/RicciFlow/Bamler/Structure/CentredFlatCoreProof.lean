/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredSplitStaticFiberLimitProof
import RicciFlow.Bamler.Structure.CentredBlowDownSubseqEntropyProof
import RicciFlow.Bamler.Structure.CentredForwardExtensionShiftedProof

/-! # The flat core of `Lem_improve_rrm_10`, shared by the past fiber limit and the blow-down

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7148). Two frozen statements rest on this passage:

* `CentredSplitStaticPastFiberLimitStatement` (the fiber limit with past metric convergence
  and almost-Euclidean initial geometry);
* `CentredBlowDownChartsStatement` (charts of the rescaled rows at every scale
  `1 ≤ ρ ≤ R i`, `R i → ∞`).

Both are closed here over three children:

* `CentredFlatCoreStatement` (lines 7101–7148): at unit scale, along a subsequence, charts
  `ψ i : ℝ⁴ → Mᵢ` about the centres in which the time-`zᵢ` metrics converge to the flat
  metric (`EuclideanChartsConverge`), the metrics converge on the past window `[-η, 0]`, and
  the splitting coordinates converge to the last two coordinate projections;
* `FlatFourModelStatement` (line 7146): flat `ℝ⁴` realised in an arbitrary universe, with its
  Ricci-flatness, splitting, fiber completeness and curvature floor (pure geometry);
* `ChartsInitialGeometryStatement` (line 7147, the pseudolocality hypothesis): chart
  convergence to `ℝ⁴` makes the balls about the chart images almost Euclidean.

The assembly proves:

* `centredBlowDownCharts_of_core`: scale invariance (`x ↦ ρ x`, `g ↦ ρ⁻² g`, `y ↦ ρ⁻¹ y`)
  and a diagonal choice of `R i`;
* `centredSplitStaticPastFiberLimit_of_core`: the fiber limit is the flat model, with the
  charts `ψ i ∘ ι`.

No all-`Δ`, `hCharts`, Prop 17.3, Cor 17.2 or kernel-continuity input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Geometry.ModelChange
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## Real-variable scaling -/

section Scaling
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Multiplication by a nonzero scalar, as a continuous linear equivalence. -/
def scaleEquiv (c : ℝ) (hc : c ≠ 0) : V ≃L[ℝ] V where
  toFun v := c • v
  invFun v := c⁻¹ • v
  map_add' := smul_add c
  map_smul' a v := by simp only [RingHom.id_apply]; exact smul_comm c a v
  left_inv v := by simp only [smul_smul, inv_mul_cancel₀ hc, one_smul]
  right_inv v := by simp only [smul_smul, mul_inv_cancel₀ hc, one_smul]
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

@[simp] theorem scaleEquiv_apply (c : ℝ) (hc : c ≠ 0) (v : V) :
    scaleEquiv c hc v = c • v := rfl

theorem norm_scaleEquiv_le (c : ℝ) (hc : c ≠ 0) :
    ‖((scaleEquiv c hc : V ≃L[ℝ] V) : V →L[ℝ] V)‖ ≤ |c| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun v => by
    rw [ContinuousLinearEquiv.coe_coe, scaleEquiv_apply, norm_smul, Real.norm_eq_abs]

/-- Iterated derivatives of `z ↦ f (c z)`, with no smoothness of `f`. -/
theorem norm_iteratedFDeriv_comp_smul_le (f : V → W) {c : ℝ} (hc : c ≠ 0) (x : V) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun z => f (c • z)) x‖ ≤
      |c| ^ m * ‖iteratedFDeriv ℝ m f (c • x)‖ := by
  have h2 := (scaleEquiv c hc : V ≃L[ℝ] V).iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (x := x) (mem_univ _) m
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h2
  have h1 : (fun z => f (c • z)) = f ∘ (scaleEquiv c hc : V ≃L[ℝ] V) := rfl
  rw [h1, h2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hL := norm_scaleEquiv_le (V := V) c hc
  gcongr
  exact le_rfl

/-- Iterated derivatives of `z ↦ c f z`, with no smoothness of `f`. -/
theorem norm_iteratedFDeriv_const_mul_le (f : V → ℝ) {c : ℝ} (hc : c ≠ 0) (x : V) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun z => c * f z) x‖ ≤ |c| * ‖iteratedFDeriv ℝ m f x‖ := by
  have h1 : (fun z => c * f z) = (scaleEquiv c hc : ℝ ≃L[ℝ] ℝ) ∘ f := rfl
  rw [h1, ContinuousLinearEquiv.iteratedFDeriv_comp_left]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  gcongr
  exact norm_scaleEquiv_le (V := ℝ) c hc

/-- `C^p` convergence on `K` from eventual bounds on each derivative separately. -/
theorem mapCPConvergenceOn_of_eventually {K : Set V} {Φ : ℕ → V → W} {Φinf : V → W}
    (h : ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ K, mapDerivNorm m (Φ i) Φinf x ≤ ε)
    (p : ℕ) : MapCPConvergenceOn K p Φ Φinf := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := eventually_atTop.1
    ((Filter.eventually_all (ι := Fin (p + 1))).2 fun r => h r ε hε)
  exact ⟨k0, fun k hk r hr x hx => hk0 k hk ⟨r, by omega⟩ x hx⟩

end Scaling

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The shared children -/

/-- **Child 1: the flat core** (`Lem_improve_rrm_10`, TeX lines 7101–7148, at unit scale).
Same hypotheses as `CentredBlowDownChartsStatement`. Along a subsequence `φ` there are
charts `ψ i : ℝ⁴ → M_{φ i}` on open domains `U i` exhausting `ℝ⁴`, with `ψ i 0 = p (φ i)`,
such that (a) the time-`zᵢ` metrics, and the time-`(zᵢ - τ)` metrics for some
`τ ∈ (0, 1/2]`, converge to the flat metric in the charts (`EuclideanChartsConverge`),
(b) the splitting coordinates `B (y - y(pᵢ, zᵢ))` converge to the
last two coordinate projections, and (c) on every compact set there is `η > 0` such that
the pulled-back metrics converge smoothly on the past window `[-η, 0]`, jointly in time,
space and the two vector slots, to the Euclidean inner product.

*Why true.* `𝔽`-convergence of the rows pointed after the centres (lines 7102–7106), smooth
on `ℛ` (`Cor_RRstar_RR`); the Claim (lines 7111–7119) gives a regular limit `x∞` of the
centres with an unscathed two-sided neighbourhood; change of base (line 7123); the
splitting maps converge smoothly on `ℛ` (lines 7128–7129); `Thm_limit_from_strong_splitting`
with `Prop_eps_reg_codim_2` and `Thm_limit_from_static` (conclusion (1), valid at `Δ = 2`)
give the splitting and `Rm ≡ 0` (lines 7130–7135); the fiber floor gives a complete flat
fiber (lines 7137–7144), `HKThmNLC` gives `N = ℝ⁴` (line 7146) and pseudolocality the
component of `ℛ_{(-3/2,0)}` through `x∞` (line 7147). That component is the constant flow on
`ℝ⁴`, so the smooth convergence on `ℛ` gives charts with (a) and (c) (static limit, time-
independent charts), at the slice `0` and at the slice `-τ` alike (the component is static
on a window containing `[-1/2, 0]`, lines 7141–7146); the limit coordinates are linear
(Hessian zero), orthonormal and vanish at `x∞`, and a rotation of the charts makes them
the last two projections, (b).

*Not a restatement.* There is no scale `ρ`, no diagonal, no fiber structure and no initial
geometry; the limit is concretely `ℝ⁴`. -/
def CentredFlatCoreStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
      (ψ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M),
      EuclideanChartsConverge (fun i => X (φ i)) 4 (fun i => (z (φ i)).time)
        (fun i => p (φ i)) U ψ ∧
      (∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ EuclideanChartsConverge (fun i => X (φ i)) 4
        (fun i => (z (φ i)).time - τ) (fun i => p (φ i)) U ψ) ∧
      SplitCoordinatesConverge (fun i => X (φ i)) 4 (fun i => (z (φ i)).time) ψ
        (fun i => splittingLinearAction (B (φ i))
          (poleShiftedCoordinates (y (φ i)) (z (φ i)).time (p (φ i)))) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
        MapCPConvergenceOn
          (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
          (fun i => rowMetricCoord (X (φ i)).data.S.base.metric (z (φ i)).time (ψ i)
            (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))))
          (fun q : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
              EuclideanSpace ℝ (Fin 4) => inner ℝ q.2.2.1 q.2.2.2)

/-- The last two coordinates of a map to `ℝ⁴`. -/
def flatCoordinate {N : Type*} (ι : N → EuclideanSpace ℝ (Fin 4)) : Fin 2 → N → ℝ :=
  fun a x => ι x ⟨a.1 + 2, by omega⟩

/-- **Flat `ℝ⁴` in the universe `u`**, with a smooth map `ι` to `ℝ⁴` inverting every chart,
the Euclidean metric in every chart, and the geometric facts used for the fiber limit,
with splitting coordinates the last two coordinates of `ι`: Ricci flatness, the local
isometric splitting, completeness of every fiber component and the curvature floor. -/
structure FlatFourModel where
  /-- The carrier. -/
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin 4)) carrier]
  [smooth : IsManifold (𝓡 4) ∞ carrier]
  [t2 : T2Space carrier]
  [sigmaCompact : SigmaCompactSpace carrier]
  /-- The metric. -/
  metric : SmoothRiemannianMetric (𝓡 4) carrier
  /-- The identification with `ℝ⁴`. -/
  toEuclidean : carrier → EuclideanSpace ℝ (Fin 4)
  /-- It is smooth. -/
  toEuclidean_smooth : ContMDiff (𝓡 4) (𝓡 4) ∞ toEuclidean
  /-- A point over the origin. -/
  origin : carrier
  /-- It lies over the origin. -/
  origin_spec : toEuclidean origin = 0
  /-- `ι` inverts every chart. -/
  atlas_symm : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) carrier, ∀ z, toEuclidean (c.symm z) = z
  /-- The metric is Euclidean in every chart. -/
  metric_coord : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) carrier,
    limitMetricCoord metric c =
      fun q : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) => inner ℝ q.2.2.1 q.2.2.2
  /-- Ricci flatness. -/
  ricci_flat : ∀ x : carrier, metricRicciAt metric x = 0
  /-- Local isometric splitting off `ℝ²` along the last two coordinates. -/
  local_split : ∀ x : carrier, ∃ V : Set (EuclideanSpace ℝ (Fin (4 - 2)) ×
      EuclideanSpace ℝ (Fin 2)), IsOpen V ∧
    ∃ ψ : EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2) → carrier,
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) (𝓡 4) ∞
        ψ V ∧ InjOn ψ V ∧ IsOpen (ψ '' V) ∧ x ∈ ψ '' V ∧
      (∀ z ∈ V, Function.Injective (mfderiv
        𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) (𝓡 4) ψ z)) ∧
      (∀ z ∈ V, ∀ a, flatCoordinate toEuclidean a (ψ z) = z.2 a) ∧
      (∀ z ∈ V, ∀ v w : EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2),
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) (𝓡 4)
              ψ z (0, v.2))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) (𝓡 4)
              ψ z (0, w.2)) = inner ℝ v.2 w.2 ∧
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) (𝓡 4)
              ψ z (v.1, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) (𝓡 4)
              ψ z (0, w.2)) = 0) ∧
      (∀ z ∈ V, ∀ z' ∈ V, z.1 = z'.1 →
        ∀ v w : EuclideanSpace ℝ (Fin (4 - 2)),
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) (𝓡 4)
              ψ z (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) (𝓡 4)
              ψ z (w, 0)) =
          metric.inner (ψ z')
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) (𝓡 4)
              ψ z' (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) (𝓡 4)
              ψ z' (w, 0)))
  /-- Every fiber component is complete for the Riemannian distance. -/
  fiber_complete : ∀ b : carrier, ∀ x : ℕ → carrier,
    (∀ j, x j ∈ connectedComponentIn
      {z | ∀ a, flatCoordinate toEuclidean a z = flatCoordinate toEuclidean a b} b) →
    (∀ η : ℝ, 0 < η → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      riemannianEDistOf metric (x i) (x j) < ENNReal.ofReal η) →
    ∃ xlim ∈ connectedComponentIn
      {z | ∀ a, flatCoordinate toEuclidean a z = flatCoordinate toEuclidean a b} b,
      Tendsto x atTop (𝓝 xlim)
  /-- The curvature floor along every fiber component. -/
  fiber_curvature : ∀ b : carrier, ∀ x ∈ connectedComponentIn
      {z | ∀ a, flatCoordinate toEuclidean a z = flatCoordinate toEuclidean a b} b,
    ∀ z, riemannianEDistOf metric x z < ENNReal.ofReal (1 / 2) →
      Real.sqrt (normSq0S metric z 4 (metricRm04At metric z)) ≤ 4

attribute [instance] FlatFourModel.topology FlatFourModel.charts FlatFourModel.smooth
  FlatFourModel.t2 FlatFourModel.sigmaCompact

/-- **Child 2: flat `ℝ⁴` in every universe** (TeX line 7146, the limit component is the
constant flow on `ℝ⁴`).

*Why true.* Take `ULift.{u} ℝ⁴` with `uliftChartedSpace` (`DifferentialGeometry.Topology`,
whose only chart is `ULift.down`, so `c.symm = ULift.up`), the pull-back of the Euclidean
metric and `ι = ULift.down`. In the chart the metric is `⟪v, w⟫` (`mfderiv_ulift_up`), its
curvature vanishes (`euclideanMetric_metricRm04At_eq_zero`, `euclideanMetric_ricciTensor`,
transported by the isometry), `(v, w) ↦ (v, w)` splits it isometrically along the last two
coordinates, a fiber is a closed affine plane, complete for the Euclidean distance, and
`|Rm| = 0 ≤ 4`. Pure geometry: nothing about the rows appears. -/
def FlatFourModelStatement : Prop := Nonempty FlatFourModel.{u}

/-- **Child 3: Cheeger–Gromov charts give almost-Euclidean balls** (TeX line 7147, the
hypothesis of Perelman's pseudolocality, read in the model `ℝ⁴`). If the time-`T i` metrics
of rows converge to the flat metric by charts `ψ i`, then for every defect `δ > 0`, radius
`r > 0` and compact `K ⊆ ℝ⁴`, eventually the balls of radius `r` about the points `ψ i x`,
`x ∈ K`, are `δ`-almost Euclidean with scalar curvature at least `-1/r²`.

*Why true.* For large `i` the domain `U i` contains the closed ball of radius `3r` about `K`,
and the pulled-back metric is `(1 + ε)`-bi-Lipschitz to the Euclidean one there, `C²`-close.
A curve from `ψ i x` leaving `ψ i (B(x, 2r))` has length at least `2r/(1 + ε) > r`, so the
`r`-ball lies in `ψ i (B(x, 2r))`, where volumes and areas are within factors `(1 + ε)^4` of
the Euclidean ones; the sharp Euclidean isoperimetric inequality gives the isoperimetric
inequality with constant `1 - δ` for regular domains in the ball, and the scalar curvature,
a function of the coefficients and their first two derivatives, tends to `0` uniformly.
Pure Riemannian geometry of the time slices: no flow, entropy or splitting appears. -/
def ChartsInitialGeometryStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M),
  EuclideanChartsConverge X 4 T p U ψ →
  ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, 0 < r → ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K →
    ∀ᶠ i in atTop, ∀ x ∈ K,
      RicciFlow.Pseudolocality.InitialGeometry
        (modelChangedMetric ((X i).data.S.base.metric (T i)))
        (ψ i x : ModelChanged E (X i).data.M) r δ

/-- A bilinear form on scaled vectors, divided by the square of the scale. -/
theorem bilin_scale {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Bf : F →L[ℝ] F →L[ℝ] ℝ) (Df : V →L[ℝ] F)
    {ρ : ℝ} (hρ : ρ ≠ 0) (a b : V) :
    (ρ ^ 2)⁻¹ * Bf (Df (ρ • a)) (Df (ρ • b)) = Bf (Df a) (Df b) := by
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp

/-! ## Scale invariance on one row -/

section RowScaling
variable (X : ClosedUnitRicciSource.{u} E) (hn : NeZero (Module.finrank ℝ E)) (T δ : ℝ)
  (hδ : 0 < δ) (hJ : Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular)
  (ρ : ℝ) (hρ : 0 < ρ)

/-- **Metric coefficients under `x ↦ ρ x`.** The coefficients of the rescaled time-`0`
metric in the chart `z ↦ ψ (ρ z)` are those of `g(T)` in `ψ` at `ρ z`, so their `m`-th
derivatives gain the factor `ρ ^ m`. -/
theorem centredBlowDownRow_chart_coeff (ψ : EuclideanSpace ℝ (Fin 4) → X.data.M)
    {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : IsOpen U)
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ∞ ψ U)
    (x : EuclideanSpace ℝ (Fin 4)) (hx : ρ • x ∈ U) (a b : Fin 4) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun z =>
        ((centredBlowDownRow X hn T δ hδ hJ ρ hρ).data.S.base.metric 0).inner (ψ (ρ • z))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (fun z => ψ (ρ • z)) z
            (EuclideanSpace.single a 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (fun z => ψ (ρ • z)) z
            (EuclideanSpace.single b 1)) - if a = b then 1 else 0) x‖ ≤
      ρ ^ m * ‖iteratedFDeriv ℝ m (fun z =>
        (X.data.S.base.metric T).inner (ψ z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ψ z (EuclideanSpace.single a 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ψ z (EuclideanSpace.single b 1)) -
            if a = b then 1 else 0) (ρ • x)‖ := by
  have hev : (fun z =>
        ((centredBlowDownRow X hn T δ hδ hJ ρ hρ).data.S.base.metric 0).inner (ψ (ρ • z))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (fun z => ψ (ρ • z)) z
            (EuclideanSpace.single a 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (fun z => ψ (ρ • z)) z
            (EuclideanSpace.single b 1)) - if a = b then 1 else 0) =ᶠ[𝓝 x]
      (fun z => (fun z =>
        (X.data.S.base.metric T).inner (ψ z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ψ z (EuclideanSpace.single a 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ψ z (EuclideanSpace.single b 1)) -
            if a = b then 1 else 0) (ρ • z)) := by
    filter_upwards [(hU.preimage (continuous_const_smul ρ)).mem_nhds hx] with w hw
    have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ψ (ρ • w) :=
      (hψ.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt (by simp)
    let Lρ : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := scaleEquiv ρ hρ.ne'
    have hc := mfderiv_comp w (f := (Lρ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)))
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (I'' := 𝓘(ℝ, E)) hd Lρ.mdifferentiableAt
    rw [Lρ.mfderiv_eq] at hc
    have hv : ∀ v : EuclideanSpace ℝ (Fin 4),
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (fun z => ψ (ρ • z)) w v =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ψ (ρ • w) (ρ • v) := fun v => by
      have := congrArg (fun f => f v) hc
      exact this
    change (ρ ^ 2)⁻¹ * (X.data.S.base.metric (parabolicTime T (ρ ^ 2)⁻¹ 0)).inner (ψ (ρ • w))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (fun z => ψ (ρ • z)) w
          (EuclideanSpace.single a 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (fun z => ψ (ρ • z)) w
          (EuclideanSpace.single b 1)) - (if a = b then 1 else 0) =
      (X.data.S.base.metric T).inner (ψ (ρ • w))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ψ (ρ • w) (EuclideanSpace.single a 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ψ (ρ • w) (EuclideanSpace.single b 1)) -
          if a = b then 1 else 0
    rw [parabolicTime_zero, hv, hv]
    congr 1
    exact bilin_scale _ _ hρ.ne' _ _
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
  have h := norm_iteratedFDeriv_comp_smul_le (fun z =>
        (X.data.S.base.metric T).inner (ψ z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ψ z (EuclideanSpace.single a 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ψ z (EuclideanSpace.single b 1)) -
            if a = b then 1 else 0) hρ.ne' x m
  rwa [abs_of_pos hρ] at h

end RowScaling

/-- **Splitting coordinates under `x ↦ ρ x`.** The rescaled coordinates in the chart
`z ↦ ψ (ρ z)`, minus the projection, are `ρ⁻¹` times the unit-scale ones at `ρ z`. -/
theorem centredBlowDownCoordinates_chart_bound {M : Type*} (y : Fin 2 → ℝ → M → ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) (q : M) {ρ : ℝ} (hρ : 0 < ρ)
    (ψ : EuclideanSpace ℝ (Fin 4) → M) (j : Fin 2) (m : ℕ) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖iteratedFDeriv ℝ m (fun z => centredBlowDownCoordinates y B T q ρ j 0 (ψ (ρ • z)) -
        z ⟨j.1 + 2, by omega⟩) x‖ ≤
      ρ⁻¹ * (ρ ^ m * ‖iteratedFDeriv ℝ m (fun z =>
        splittingLinearAction B (poleShiftedCoordinates y T q) j T (ψ z) -
          z ⟨j.1 + 2, by omega⟩) (ρ • x)‖) := by
  have e : (fun z => centredBlowDownCoordinates y B T q ρ j 0 (ψ (ρ • z)) -
        z ⟨j.1 + 2, by omega⟩) = fun z => ρ⁻¹ * (fun z =>
        splittingLinearAction B (poleShiftedCoordinates y T q) j T (ψ z) -
          z ⟨j.1 + 2, by omega⟩) (ρ • z) := by
    funext z
    simp only [centredBlowDownCoordinates, rescaledSplittingCoordinates, zero_div, add_zero,
      Real.sqrt_inv, Real.sqrt_sq hρ.le, PiLp.smul_apply, smul_eq_mul]
    field_simp
  rw [e]
  refine (norm_iteratedFDeriv_const_mul_le _ (inv_ne_zero hρ.ne') x m).trans ?_
  rw [abs_of_pos (inv_pos.mpr hρ)]
  gcongr
  have h := norm_iteratedFDeriv_comp_smul_le (fun z =>
        splittingLinearAction B (poleShiftedCoordinates y T q) j T (ψ z) -
          z ⟨j.1 + 2, by omega⟩) hρ.ne' x m
  rwa [abs_of_pos hρ] at h

/-- Bookkeeping for the metric tests. -/
theorem le_of_scaled_bound {A N ρ K t : ℝ} {m : ℕ} (hρ : 0 ≤ ρ) (hρK : ρ ≤ K)
    (hN : 0 ≤ N) (h : A ≤ ρ ^ m * N) (h2 : K ^ m * N ≤ t) : A ≤ t :=
  h.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hρK m) hN).trans h2)

/-- Bookkeeping for the coordinate tests. -/
theorem le_of_scaled_bound' {A N ρ K t : ℝ} {m : ℕ} (hρ : 1 ≤ ρ) (hρK : ρ ≤ K)
    (hN : 0 ≤ N) (h : A ≤ ρ⁻¹ * (ρ ^ m * N)) (h2 : K ^ m * N ≤ t) : A ≤ t := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  have hA : 0 ≤ ρ ^ m * N := mul_nonneg (pow_nonneg hρ0 _) hN
  have h1 : ρ⁻¹ * (ρ ^ m * N) ≤ ρ ^ m * N := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hρ) hA
  exact le_of_scaled_bound hρ0 hρK hN (h.trans h1) h2

/-- From `N ≤ c / K^m` to `K^m N ≤ c`. -/
theorem mul_le_of_le_div_pow {N c K : ℝ} {m : ℕ} (hK : 0 < K) (h : N ≤ c / K ^ m) :
    K ^ m * N ≤ c := by
  rw [le_div_iff₀ (pow_pos hK m)] at h
  linarith [mul_comm (K ^ m) N]

/-! ## The blow-down charts -/

/-- **`CentredBlowDownChartsStatement` over the flat core.** Scale invariance of the unit
charts, and a diagonal choice of `R i` along which the unit-scale convergence holds with
the factor `R ^ m` on balls of radius `R²`. -/
theorem centredBlowDownCharts_of_core (hCore : CentredFlatCoreStatement.{u} E) :
    CentredBlowDownChartsStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨φ, hφ, U, ψ, ⟨hC1, hC2, hC3, hC4⟩, -, hS, -⟩ := hCore hdim hWA A X e y w T₀ L z p B
    δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  let Q : ℕ → ℕ → ℕ → Prop := fun k m i =>
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) (((k : ℝ) + 1) ^ 2),
      (∀ a b : Fin 4, ((k : ℝ) + 1) ^ m * ‖iteratedFDeriv ℝ m (fun v =>
        ((X (φ i)).data.S.base.metric (z (φ i)).time).inner (ψ i v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (ψ i) v (EuclideanSpace.single a 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (ψ i) v (EuclideanSpace.single b 1)) -
            if a = b then 1 else 0) x‖ ≤ 1 / ((k : ℝ) + 1)) ∧
      ∀ j : Fin 2, ((k : ℝ) + 1) ^ m * ‖iteratedFDeriv ℝ m (fun v =>
        splittingLinearAction (B (φ i)) (poleShiftedCoordinates (y (φ i)) (z (φ i)).time
          (p (φ i))) j (z (φ i)).time (ψ i v) - v ⟨j.1 + 2, by omega⟩) x‖ ≤ 1 / ((k : ℝ) + 1)
  let P : ℕ → ℕ → Prop := fun k i =>
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) (((k : ℝ) + 1) ^ 2) ⊆ U i ∧
    ∀ m ≤ k, Q k m i
  have hP : ∀ k, ∀ᶠ i in atTop, P k i := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hK := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) (((k : ℝ) + 1) ^ 2)
    have hm : ∀ m : Fin (k + 1), ∀ᶠ i in atTop, Q k m i := fun m => by
      have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ (m : ℕ) := by positivity
      filter_upwards [hC4 _ hK m _ hε, hS _ hK m _ hε] with i hi hj
      exact fun x hx => ⟨fun a b => mul_le_of_le_div_pow hk (hi x hx a b),
        fun j => mul_le_of_le_div_pow hk (hj x hx j)⟩
    filter_upwards [hC2 _ hK, (Filter.eventually_all (ι := Fin (k + 1))).2 hm] with i hi1 hi2
    exact ⟨hi1, fun m hm x hx => hi2 ⟨m, by omega⟩ x hx⟩
  obtain ⟨κ, hκ, hκP⟩ := exists_diagonal_index P hP
  refine ⟨φ, hφ, fun i => (κ i : ℝ) + 1,
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hκ),
    fun i => le_add_of_nonneg_left (Nat.cast_nonneg _), fun ρ hρ hρR => ?_⟩
  have hρpos : ∀ i, 0 < ρ i := fun i => one_pos.trans_le (hρ i)
  -- Points of a bounded set, scaled by `ρ i`, lie in the diagonal ball.
  have hball : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i : ℕ), ‖x‖ ≤ r →
      ⌈r⌉₊ ≤ κ i → ρ i • x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4))
        (((κ i : ℝ) + 1) ^ 2) := by
    intro r x i hx hr
    have hr' : r ≤ (κ i : ℝ) := (Nat.le_ceil r).trans (by exact_mod_cast hr)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hρpos i)]
    calc ρ i * ‖x‖ ≤ ((κ i : ℝ) + 1) * ((κ i : ℝ) + 1) :=
          mul_le_mul (hρR i) (by linarith) (norm_nonneg _) (by positivity)
      _ = ((κ i : ℝ) + 1) ^ 2 := by ring
  -- The diagonal tolerance is eventually below any `ε`.
  have htol : ∀ ε : ℝ, 0 < ε → ∀ i, ⌈1 / ε⌉₊ ≤ κ i → 1 / ((κ i : ℝ) + 1) ≤ ε := by
    intro ε hε i hi
    have h1 : 1 / ε ≤ (κ i : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hi)
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at h1
    nlinarith
  refine ⟨fun i => (fun v => ρ i • v) ⁻¹' U i, fun i v => ψ i (ρ i • v),
    ⟨fun i => ⟨(hC1 i).1.preimage (continuous_const_smul _), ?_, ?_⟩, ?_, fun i => ⟨?_, ?_, ?_⟩,
      ?_⟩, ?_⟩
  · change ρ i • (0 : EuclideanSpace ℝ (Fin 4)) ∈ U i
    rw [smul_zero]
    exact (hC1 i).2.1
  · change ψ i (ρ i • (0 : EuclideanSpace ℝ (Fin 4))) = p (φ i)
    rw [smul_zero]
    exact (hC1 i).2.2
  · intro K hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [hκP, hκ.eventually_ge_atTop ⌈r⌉₊] with i hi hir x hx
    exact hi.1 (hball r x i (mem_closedBall_zero_iff.1 (hr hx)) hir)
  · exact (hC3 i).1.comp (contDiff_const_smul (ρ i)).contMDiff.contMDiffOn fun v hv => hv
  · intro v hv v' hv' h
    exact smul_right_injective _ (hρpos i).ne' ((hC3 i).2.1 hv hv' h)
  · change IsOpen ((fun v => ψ i (ρ i • v)) '' ((fun v => ρ i • v) ⁻¹' U i))
    have : (fun v => ψ i (ρ i • v)) '' ((fun v => ρ i • v) ⁻¹' U i) = ψ i '' U i := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨(ρ i)⁻¹ • v, ?_, ?_⟩
        · change ρ i • (ρ i)⁻¹ • v ∈ U i
          rwa [smul_smul, mul_inv_cancel₀ (hρpos i).ne', one_smul]
        · change ψ i (ρ i • (ρ i)⁻¹ • v) = ψ i v
          rw [smul_smul, mul_inv_cancel₀ (hρpos i).ne', one_smul]
    rw [this]
    exact (hC3 i).2.2
  · intro K hK m ε hε
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [hκP, hκ.eventually_ge_atTop (max ⌈r⌉₊ (max m ⌈1 / ε⌉₊))] with i hi hik
      x hx a b
    have hxU := hball r x i (mem_closedBall_zero_iff.1 (hr hx)) (le_of_max_le_left hik)
    have hm : m ≤ κ i := le_of_max_le_left (le_of_max_le_right hik)
    have h := centredBlowDownRow_chart_coeff (X (φ i)) (neZero_finrank_of_eq_four hdim)
      (z (φ i)).time (δ (φ i)) (h1 (φ i)) (h6 (φ i)) (ρ i) (one_pos.trans_le (hρ i)) (ψ i)
      (hC1 i).1 (hC3 i).1 x (hi.1 hxU) a b m
    exact (le_of_scaled_bound (hρpos i).le (hρR i) (norm_nonneg _) h
      ((hi.2 m hm _ hxU).1 a b)).trans
      (htol ε hε i (le_of_max_le_right (le_of_max_le_right hik)))
  · intro K hK m ε hε
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [hκP, hκ.eventually_ge_atTop (max ⌈r⌉₊ (max m ⌈1 / ε⌉₊))] with i hi hik
      x hx j
    have hxU := hball r x i (mem_closedBall_zero_iff.1 (hr hx)) (le_of_max_le_left hik)
    have hm : m ≤ κ i := le_of_max_le_left (le_of_max_le_right hik)
    have h := centredBlowDownCoordinates_chart_bound (y (φ i)) (B (φ i)) (z (φ i)).time
      (p (φ i)) (hρpos i) (ψ i) j m x
    exact (le_of_scaled_bound' (hρ i) (hρR i) (norm_nonneg _) h
      ((hi.2 m hm _ hxU).2 j)).trans
      (htol ε hε i (le_of_max_le_right (le_of_max_le_right hik)))

/-! ## The past fiber limit -/

omit [FiniteDimensional ℝ E] in
/-- Pulled-back coordinate metrics depend only on the map read in the chart. -/
theorem rowMetricCoord_congr {m : ℕ} {N N' : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N'] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (t : ℝ) {φ : N → M} {φ' : N' → M}
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m))}
    {c' : OpenPartialHomeomorph N' (EuclideanSpace ℝ (Fin m))}
    (h : φ ∘ c.symm = φ' ∘ c'.symm) :
    rowMetricCoord g t φ c = rowMetricCoord g t φ' c' := by
  funext q
  change (g (t + q.1)).inner ((φ ∘ c.symm) q.2.1)
      (mfderiv (𝓡 m) 𝓘(ℝ, E) (φ ∘ c.symm) q.2.1 q.2.2.1)
      (mfderiv (𝓡 m) 𝓘(ℝ, E) (φ ∘ c.symm) q.2.1 q.2.2.2) =
    (g (t + q.1)).inner ((φ' ∘ c'.symm) q.2.1)
      (mfderiv (𝓡 m) 𝓘(ℝ, E) (φ' ∘ c'.symm) q.2.1 q.2.2.1)
      (mfderiv (𝓡 m) 𝓘(ℝ, E) (φ' ∘ c'.symm) q.2.1 q.2.2.2)
  rw [h]

/-- **`CentredSplitStaticPastFiberLimitStatement''` over the flat core, the flat model and
the chart initial geometry.** The limit is the flat model `L`, with charts `ψ i ∘ ι`; the
past convergence and the coordinate convergence are those of the core read through
`ι ∘ c.symm = id`; the initial geometry at the slices `0` and `-τ` comes from child 3. -/
theorem centredSplitStaticPastFiberLimit''_of_core (hCore : CentredFlatCoreStatement.{u} E)
    (hFlat : FlatFourModelStatement.{u}) (hIG : ChartsInitialGeometryStatement.{u} E) :
    CentredSplitStaticPastFiberLimitStatement''.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨φ, hφ, U, ψ, hC, ⟨τ, hτ, hτ2, hCτ⟩, hS, hPast⟩ := hCore hdim hWA A X e y w T₀ L z p
    B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨FM⟩ := hFlat
  have hcont : Continuous FM.toEuclidean := FM.toEuclidean_smooth.continuous
  refine ⟨{
    subsequence := φ
    strictMono := hφ
    Limit := FM.carrier
    metric := FM.metric
    coordinate := flatCoordinate FM.toEuclidean
    coordinate_smooth := fun a =>
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨a.1 + 2, by omega⟩ : Fin 4)).contMDiff.comp
        FM.toEuclidean_smooth
    basepoint := FM.origin
    domain := fun i => FM.toEuclidean ⁻¹' U i
    domain_open := fun i => (hC.1 i).1.preimage hcont
    exhausts := fun K hK => by
      filter_upwards [hC.2.1 _ (hK.image hcont)] with i hi x hx
      exact hi (mem_image_of_mem _ hx)
    chart := fun i x => ψ i (FM.toEuclidean x)
    chart_smooth := fun i => (hC.2.2.1 i).1.comp FM.toEuclidean_smooth.contMDiffOn
      fun x hx => hx
    lift := fun _ => FM.origin
    lift_spec := Eventually.of_forall fun i => by
      refine ⟨?_, ?_⟩
      · change FM.toEuclidean FM.origin ∈ U i
        rw [FM.origin_spec]
        exact (hC.1 i).2.1
      · change ψ i (FM.toEuclidean FM.origin) = p (φ i)
        rw [FM.origin_spec]
        exact (hC.1 i).2.2
    lift_tendsto := tendsto_const_nhds
    metric_converges_past := ?_
    initial_geometry := ?_
    coordinate_converges := ?_
    ricci_flat := FM.ricci_flat
    local_split := FM.local_split
    fiber_complete := FM.fiber_complete FM.origin
    fiber_curvature := FM.fiber_curvature FM.origin }, ?_⟩
  · intro c hc K _ hK
    obtain ⟨η, hη, h⟩ := hPast K hK
    refine ⟨η, hη, fun q => ?_⟩
    have e : (fun i => rowMetricCoord (X (φ i)).data.S.base.metric (z (φ i)).time
        (fun x => ψ i (FM.toEuclidean x)) c) = fun i =>
        rowMetricCoord (X (φ i)).data.S.base.metric (z (φ i)).time (ψ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) := by
      funext i
      refine rowMetricCoord_congr _ _ (funext fun v => ?_)
      change ψ i (FM.toEuclidean (c.symm v)) = ψ i v
      rw [FM.atlas_symm c hc v]
    change MapCPConvergenceOn _ q (fun i => rowMetricCoord (X (φ i)).data.S.base.metric
      (z (φ i)).time (fun x => ψ i (FM.toEuclidean x)) c) (limitMetricCoord FM.metric c)
    rw [e, FM.metric_coord c hc]
    exact h q
  · intro δ' hδ' r hr K hK
    filter_upwards [hIG hdim (fun i => X (φ i)) (fun i => (z (φ i)).time) (fun i => p (φ i))
      U ψ hC δ' hδ' r hr _ (hK.image hcont)] with i hi x hx
    exact hi _ (mem_image_of_mem _ hx)
  · intro a c hc K hK hKc q
    change MapCPConvergenceOn K q (fun i v => splittingLinearAction (B (φ i))
      (poleShiftedCoordinates (y (φ i)) (z (φ i)).time (p (φ i))) a (z (φ i)).time
        (ψ i (FM.toEuclidean (c.symm v))))
      (fun v => FM.toEuclidean (c.symm v) ⟨a.1 + 2, by omega⟩)
    simp only [FM.atlas_symm c hc]
    refine mapCPConvergenceOn_of_eventually (fun m ε hε => ?_) q
    filter_upwards [hS K hK m ε hε] with i hi x hx
    exact hi x hx a
  · refine ⟨τ, hτ, hτ2, fun δ' hδ' r hr K hK => ?_⟩
    filter_upwards [hIG hdim (fun i => X (φ i)) (fun i => (z (φ i)).time - τ)
      (fun i => p (φ i)) U ψ hCτ δ' hδ' r hr _ (hK.image hcont)] with i hi x hx
    exact hi _ (mem_image_of_mem _ hx)

/-- **`CentredSplitStaticPastFiberLimitStatement` over the flat core, the flat model and the
chart initial geometry.** -/
theorem centredSplitStaticPastFiberLimit_of_core (hCore : CentredFlatCoreStatement.{u} E)
    (hFlat : FlatFourModelStatement.{u}) (hIG : ChartsInitialGeometryStatement.{u} E) :
    CentredSplitStaticPastFiberLimitStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨F, -⟩ := centredSplitStaticPastFiberLimit''_of_core hCore hFlat hIG hdim hWA A X e
    y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact ⟨F⟩

end RicciFlow.Bamler.Structure
