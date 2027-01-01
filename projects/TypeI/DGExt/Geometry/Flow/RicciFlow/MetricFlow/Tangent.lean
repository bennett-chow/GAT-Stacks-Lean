module

public import DGExt.Geometry.Flow.RicciFlow.MetricFlow.Correspondence
public import DGExt.Geometry.Flow.RicciFlow.HeatKernel.Defs
public import DGExt.Geometry.Flow.RicciFlow.Entropy.Nash.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature
public import DifferentialGeometry.Geometry.Metric.AddCircle
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Defs
public import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients

/-!
# Regular part $\mathcal{R}$, smooth convergence set $\mathcal{R}^*$, and spacetime models

This file formalizes Section 9 (`\section{Regular points and smooth convergence}`,
subsections 9.1--9.4) of R. H. Bamler, *Compactness theory of the space of Super Ricci flows*,
Invent. Math. 233 (2023), 1121--1277 (arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`,
lines 4815--5550), together with the interfaces required for Black Boxes 1 and 2
(`the project notes` items 1--2):

* `RiemannianSpaceTimeModel`, `euclideanSpaceTimeModel`: smooth $(n+1)$-dimensional product Ricci
  flow spacetime models $(M \times I, \mathfrak{t}, \partial_{\mathfrak{t}}, g)$ induced by a
  smooth Ricci flow `S : SolutionOn (I := 𝓡 n) (M := M) D` satisfying `IsSolutionOn S`
  (Definition 9.1, `def_RF_spacetime`, arXiv lines 4839--4865), with the concrete $n$-dimensional
  static Euclidean witness `euclideanSpaceTimeModel n D` for every $n \in \mathbb{N}$.
* `RegularPointChart`, `MetricFlow.IsRegularPointOfDim`, `MetricFlow.IsRegularPoint`,
  `MetricFlow.regularPartOfDim`, `MetricFlow.regularPart`, `MetricFlow.singularPart`:
  regular points of local dimension $n$, the regular part $\mathcal{R} \subseteq \mathcal{X}$,
  and the singular part $\mathcal{S} := \mathcal{X} \setminus \mathcal{R}$
  (published Definition 9.1, pp. 1244--1245; arXiv Definition 9.11, `Def_regular_pt`,
  lines 4951--4963), including the genuine Ricci flow equation `IsSolutionOn` and the
  local-isometry condition against `riemannianEDistOf`, together with the proof that
  $\mathcal{R}$ is open in the natural topology $\mathcal{T}$
  (`MetricFlow.isNaturalOpen_regularPart`, Theorem 9.12 opening, line 4970).
* `RegularSpacetimeData`, `RegularSpacetimePairData`: the Ricci flow spacetime structure
  $(\mathcal{R}, \mathfrak{t}, \partial_{\mathfrak{t}}, g)$ and heat kernel $K$ on the regular
  part $\mathcal{R}$ of a metric flow $\mathcal{X}$ (published Theorem 9.2, pp. 1245--1246;
  arXiv Theorem 9.12, `Thm_regular_part_XX`, lines 4969--4990), equipped with a compatible smooth
  Ricci flow chart atlas tying `sliceVolume`, `rmNorm`, `ricNorm`, `scalarCurv`, `survivesTo`,
  `timeFlow`, `heatKernel`, and `HasConjHeatDensity` to the chart metrics and PDE operators.
* `IsSmoothConvergencePoint`, `smoothConvergenceSet`, `HasExhaustionSmoothConvergence`:
  the smooth convergence set $\mathcal{R}^* \subseteq \mathcal{X}^\infty$ defined directly from
  scale $r > 0$, converging points $x_i \xrightarrow{\mathfrak{C}, J} x_\infty$, unscathed
  parabolic balls $P(x_i; r) \subset \mathcal{R}^i$, curvature bound
  $\sup_{P(x_i; r)} |\mathrm{Rm}| \le r^{-2}$, volume lower bound
  $\liminf_{i \to \infty} |B(x_i, r)| > 0$, and the $t_{\max}$ smooth density extension and
  derivative bounds $\limsup_{i \to \infty} \sup_{B(x_i, r)} |\nabla^m v^i| < \infty$
  (published Definition 9.20, p. 1253; arXiv Definition 9.30, `Def_smooth_convergence`,
  lines 5413--5423), and the global exhaustion time-preserving smooth diffeomorphisms
  $\psi_i : U_i \to V_i \subset \mathcal{R}^i$ satisfying the approved Black Box 1 clauses
  Theorem 9.21(a) and (f) (`the project notes` item 1 / Q2; published Theorem 9.21(a),(f), p. 1254;
  arXiv Theorem 9.31(a),(f), `Thm_smooth_convergence`, lines 5430--5439 and 5449--5454).
* `NoncollapsedMetricFlow`, `NoncollapsedMetricFlowAt`, `NoncollapsedMetricFlowPair`,
  `StaticMetricFlow`: Nash-entropy non-collapsed metric flows and static metric flows.
* Concrete static 0D Euclidean and 1D flat circle (`AddCircle (1 : ℝ)`) non-vacuity witnesses
  (`staticEuclideanZeroFlowPair`, `staticEuclideanZeroRegularPointChart`,
  `staticEuclideanZeroSpacetimePairData`, `smoothConvergenceSet_staticEuclideanZero_eq_univ`,
  `smoothConvergenceSet_staticEuclideanZero_nonempty`, `flatCircleSpaceTimeModel`,
  `flatCircleMetricFlow`, `staticFlatCircleFlowPair`, `staticFlatCircleRegularPointChart`,
  `staticFlatCircleSpacetimeData`, `staticFlatCircleSpacetimePairData`,
  `smoothConvergenceSet_staticFlatCircle_eq_univ`,
  `smoothConvergenceSet_staticFlatCircle_nonempty`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set _root_.Bundle
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection (leviCivitaConnection)
open DifferentialGeometry.Integral.Measure
open scoped ENNReal NNReal Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

universe u

/-- Convert a `SeqPairCorrespondence P P_lim` between metric flow pairs into a
`SeqCorrespondence (fun i => (P i).X) P_lim.X` between their underlying metric flows. -/
def SeqPairCorrespondence.toSeqCorrespondence
    {P : ℕ → MetricFlowPair.{u}} {P_lim : MetricFlowPair.{u}}
    (C : SeqPairCorrespondence P P_lim) :
    SeqCorrespondence (fun i => (P i).X) P_lim.X where
  I'' := C.I''
  Z := C.Z
  metric := C.metric
  measurable := C.measurable
  borel := C.borel
  complete := C.complete
  separable := C.separable
  I''_i := C.I''_i
  subset_I'' := fun idx _ ht => by
    cases idx <;> exact C.subset_I'' _ ht
  phi := fun idx t ht => by
    cases idx <;> exact C.phi _ t ht
  isometry_phi := fun idx t ht => by
    cases idx <;> exact C.isometry_phi _ t ht

/-- Sanity lemma: a constant sequence of points $x_i = x$ in a constant metric flow pair sequence
$P_i = P$ converges to $x$ within `(SeqPairCorrespondence.reflOver P).toSeqCorrespondence`
(with $J = \emptyset$). -/
theorem pointConvergesWithin_pairReflOver (P : MetricFlowPair.{u}) (x : P.X.X) :
    PointConvergesWithin (SeqPairCorrespondence.reflOver P).toSeqCorrespondence ∅
      (fun _ : ℕ => x) x where
  tendsto_tf := tendsto_const_nhds
  conjHeatKernel_converges := by
    let C := (SeqPairCorrespondence.reflOver P).toSeqCorrespondence
    refine ⟨fun _ => P.X.isConjHeatFlow_pastConjHeatKernelFlow x,
      P.X.isConjHeatFlow_pastConjHeatKernelFlow x, fun a b _ hsub => ?_⟩
    refine ⟨Eventually.of_forall fun _ => by simp, fun ε _ => Eventually.of_forall fun i => ?_⟩
    have hIcc_I : Icc a b ⊆ P.X.I := fun t ht => (hsub ht).1
    have hIcc_P : Icc a b ⊆ P.I := hIcc_I.trans P.subset_I
    have hinter_eq : C.I'' ∩ Icc a b = Icc a b := inter_eq_right.mpr hIcc_P
    refine ⟨∅, MeasurableSet.empty, empty_subset _, by simp, by simp, ?_, ?_⟩
    · rw [hinter_eq, sdiff_empty, sdiff_empty, inter_eq_right.mpr hsub]
    · have h₁ : (C.I'' ∩ Icc a b) \ ∅ ⊆ P.X.I := by
        rw [hinter_eq, sdiff_empty]; exact hIcc_I
      have h₂ : (C.I'' ∩ Icc a b) \ ∅ ⊆ P.X.I ∩ Iio (P.X.tf x) := by
        rw [hinter_eq, sdiff_empty]; exact hsub
      refine ⟨h₁, h₁, h₂, h₂, fun t ht => ?_⟩
      have heq :
          C.pushProba (i : WithTop ℕ) t (h₁ ht) (P.X.pastConjHeatKernelFlow x t (h₂ ht)) =
          C.pushProba ⊤ t (h₁ ht) (P.X.pastConjHeatKernelFlow x t (h₂ ht)) := rfl
      rw [heq, wassersteinOne_self]
      exact zero_le

/-! ### Curvature tensor norms and smooth Riemannian spacetime models (BamCompact §9.1) -/

/-- Pointwise full Riemann curvature tensor norm $|\mathrm{Rm}_g|(x)$ of a smooth Riemannian metric
$g$ on a manifold $M$ modeled on $I$. -/
def riemannianRmNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (I := I) (M := M) g x 4
    (metricRm04At (I := I) (M := M) g x))

/-- Pointwise Ricci tensor norm $|\mathrm{Ric}_g|(x)$ of a smooth Riemannian metric $g$ on a
manifold $M$ modeled on $I$. -/
def riemannianRicNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (I := I) (M := M) g x 2
    (metricRicciAt (I := I) (M := M) g x))

theorem riemannianRmNorm_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (x : M) :
    0 ≤ riemannianRmNorm (I := I) g x :=
  Real.sqrt_nonneg _

theorem riemannianRicNorm_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (x : M) :
    0 ≤ riemannianRicNorm (I := I) g x :=
  Real.sqrt_nonneg _

/-- A smooth $n$-dimensional product Ricci flow spacetime model
$(\mathcal{M} = M \times D.\mathrm{carrier}, \mathfrak{t}, \partial_{\mathfrak{t}}, g)$ over a time
interval $D : \mathrm{RealTimeInterval}$ (Bamler, Invent. Math. 233 (2023), Section 9.1, p. 1243;
arXiv:2008.09298v2, Definition 9.1, `def_RF_spacetime`, lines 4839--4865):
$M$ is a smooth boundaryless $n$-dimensional manifold modeled on an $n$-dimensional real inner
product space $E$ (`Module.finrank ℝ E = n`) with model with corners `𝓘(ℝ, E)` and $S$ is a smooth
Ricci flow solution on $M \times D$ satisfying $\partial_t g_t = -2 \operatorname{Ric}_{g_t}$
(`IsSolutionOn S`). -/
structure RiemannianSpaceTimeModel (n : ℕ) where
  /-- The $n$-dimensional model Euclidean vector space $E$. -/
  E : Type
  /-- Normed additive group structure on $E$. -/
  [normedAddCommGroupE : NormedAddCommGroup E]
  /-- Real inner product space structure on $E$. -/
  [innerProductSpaceE : InnerProductSpace ℝ E]
  /-- Finite-dimensionality of $E$. -/
  [finiteDimensionalE : FiniteDimensional ℝ E]
  /-- $\dim_{\mathbb{R}} E = n$. -/
  finrank_E : Module.finrank ℝ E = n
  /-- The underlying $n$-dimensional spatial manifold $M$. -/
  M : Type u
  /-- Topology on $M$. -/
  [top : TopologicalSpace M]
  /-- Charted space structure on $M$ modeled on $E$. -/
  [chart : ChartedSpace E M]
  /-- $C^\infty$ manifold structure on $M$. -/
  [smooth : IsManifold 𝓘(ℝ, E) ∞ M]
  /-- $C^1$ manifold structure on $M$. -/
  [smoothOne : IsManifold 𝓘(ℝ, E) 1 M]
  /-- Hausdorff separation on $M$. -/
  [t2 : T2Space M]
  /-- $\sigma$-compactness of $M$. -/
  [sigmaCompact : SigmaCompactSpace M]
  /-- $M$ is boundaryless. -/
  [boundaryless : BoundarylessManifold 𝓘(ℝ, E) M]
  /-- The time interval $D$. -/
  D : RealTimeInterval
  /-- The smooth family of Riemannian metrics $(g_t)_{t \in D}$ on $M$. -/
  S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D
  /-- The family $(g_t)_{t \in D}$ satisfies the Ricci flow PDE
  $\partial_t g_t = -2 \operatorname{Ric}_{g_t}$. -/
  isSolution : IsSolutionOn (I := 𝓘(ℝ, E)) S

attribute [instance] RiemannianSpaceTimeModel.normedAddCommGroupE
  RiemannianSpaceTimeModel.innerProductSpaceE RiemannianSpaceTimeModel.finiteDimensionalE
  RiemannianSpaceTimeModel.top RiemannianSpaceTimeModel.chart
  RiemannianSpaceTimeModel.smooth RiemannianSpaceTimeModel.smoothOne
  RiemannianSpaceTimeModel.t2 RiemannianSpaceTimeModel.sigmaCompact
  RiemannianSpaceTimeModel.boundaryless

/-- The model with corners `𝓘(ℝ, M_st.E)` of a `RiemannianSpaceTimeModel`. -/
abbrev RiemannianSpaceTimeModel.I {n : ℕ} (M_st : RiemannianSpaceTimeModel.{u} n) :
    ModelWithCorners ℝ M_st.E M_st.E :=
  𝓘(ℝ, M_st.E)

instance instMeasurableSpaceRiemannianSpaceTimeModel {n : ℕ}
    (M_st : RiemannianSpaceTimeModel.{u} n) : MeasurableSpace M_st.M :=
  borel M_st.M

instance instBorelSpaceRiemannianSpaceTimeModel {n : ℕ}
    (M_st : RiemannianSpaceTimeModel.{u} n) : BorelSpace M_st.M :=
  ⟨rfl⟩

/-- The time-$t$ Riemannian volume measure $dg_t$ on the spatial manifold $M$ of a
`RiemannianSpaceTimeModel`. -/
def RiemannianSpaceTimeModel.volumeMeasure {n : ℕ}
    (M_st : RiemannianSpaceTimeModel.{u} n) (t : ℝ) : Measure M_st.M :=
  riemannianVolumeMeasure (I := M_st.I) (M := M_st.M) (M_st.S.base.metric t)

/-- The entire real line $\mathbb{R}$ as a `RealTimeInterval` with `carrier = univ`,
`regular = univ`, and `initial = 0`. -/
abbrev RealTimeInterval.all : RealTimeInterval where
  carrier := univ
  regular := univ
  initial := 0
  initial_mem := mem_univ 0
  regular_subset := Subset.rfl
  regular_isOpen := isOpen_univ
  regular_mem_nhds := fun _ => univ_mem

/-- For every dimension $n \in \mathbb{N}$ and every `D : RealTimeInterval`, the constant
Euclidean metric on $\mathbb{R}^n = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ is a
smooth Ricci flow solution (`IsSolutionOn`). -/
theorem isSolutionOn_const_euclideanSpace (n : ℕ) (D : RealTimeInterval) :
    IsSolutionOn (I := 𝓡 n)
      (SolutionOn.const (I := 𝓡 n)
        (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) D) :=
  isSolutionOn_const_of_ricciTensor_eq_zero
    (euclideanMetric (E := EuclideanSpace ℝ (Fin n)))
    DifferentialGeometry.Geometry.euclideanMetric_ricciTensor D

/-- The $n$-dimensional static Euclidean Ricci flow spacetime model
$(\mathbb{R}^n \times D.\mathrm{carrier}, \mathfrak{t}, \partial_{\mathfrak{t}}, g_{\mathrm{eucl}})$
for any $n \in \mathbb{N}$ and any `D : RealTimeInterval` (Bamler, Invent. Math. 233 (2023),
Example 3.48, p. 1159; arXiv:2008.09298v2, `Ex_Rn_Gaussian`, line 1740, and lines 4861--4862). -/
abbrev euclideanSpaceTimeModel (n : ℕ) (D : RealTimeInterval) :
    RiemannianSpaceTimeModel.{0} n where
  E := EuclideanSpace ℝ (Fin n)
  finrank_E := finrank_euclideanSpace_fin
  M := EuclideanSpace ℝ (Fin n)
  D := D
  S := SolutionOn.const (I := 𝓡 n) (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) D
  isSolution := isSolutionOn_const_euclideanSpace n D

@[simp]
theorem euclideanSpaceTimeModel_rm04_zero (n : ℕ) (D : RealTimeInterval) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    metricRm04At (I := 𝓡 n) ((euclideanSpaceTimeModel n D).S.base.metric t) x = 0 :=
  DifferentialGeometry.Geometry.euclideanMetric_metricRm04At_eq_zero x

@[simp]
theorem euclideanSpaceTimeModel_ricci_zero (n : ℕ) (D : RealTimeInterval) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (v w : TangentSpace (𝓡 n) x) :
    ricciTensor (I := 𝓡 n) ((euclideanSpaceTimeModel n D).S.base.metric t) x v w = 0 :=
  DifferentialGeometry.Geometry.euclideanMetric_ricciTensor x v w

@[simp]
theorem euclideanSpaceTimeModel_scalar_zero (n : ℕ) (D : RealTimeInterval) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (euclideanSpaceTimeModel n D).S.scalar t x = 0 :=
  DifferentialGeometry.Geometry.euclideanMetric_scalarCurvature x

@[simp]
theorem euclideanSpaceTimeModel_rmNorm_zero (n : ℕ) (D : RealTimeInterval) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    riemannianRmNorm (I := 𝓡 n) ((euclideanSpaceTimeModel n D).S.base.metric t) x = 0 := by
  unfold riemannianRmNorm
  rw [euclideanSpaceTimeModel_rm04_zero]
  have hz : Tensor0SBundle.normSq0S (I := 𝓡 n)
      ((euclideanSpaceTimeModel n D).S.base.metric t) x 4 0 = 0 :=
    (Tensor0SBundle.normSq0S_eq_zero_iff _ _ _ _).mpr rfl
  rw [hz, Real.sqrt_zero]

@[simp]
theorem euclideanSpaceTimeModel_ricNorm_zero (n : ℕ) (D : RealTimeInterval) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    riemannianRicNorm (I := 𝓡 n) ((euclideanSpaceTimeModel n D).S.base.metric t) x = 0 := by
  unfold riemannianRicNorm
  have hric0 : metricRicciAt (I := 𝓡 n)
      ((euclideanSpaceTimeModel n D).S.base.metric t) x = 0 := by
    ext v
    have hv : v = vec2 (I := 𝓡 n) (v 0) (v 1) := by
      ext i; fin_cases i <;> rfl
    rw [hv, metricRicciAt_apply_eq_ricciTensor]
    exact euclideanSpaceTimeModel_ricci_zero n D t x (v 0) (v 1)
  rw [hric0]
  have hz : Tensor0SBundle.normSq0S (I := 𝓡 n)
      ((euclideanSpaceTimeModel n D).S.base.metric t) x 2 0 = 0 :=
    (Tensor0SBundle.normSq0S_eq_zero_iff _ _ _ _).mpr rfl
  rw [hz, Real.sqrt_zero]

/-! ### Regular points, $\mathcal{R}$, and $\mathcal{S}$ (BamCompact §9.2, Definition 9.11) -/

/-- A regular point chart at $x_0 \in \mathcal{X}$ of local dimension $n \in \mathbb{N}$ for a
metric flow $\mathcal{X}$ over $I$ (Bamler, Invent. Math. 233 (2023), Definition 9.1,
pp. 1244--1245; arXiv:2008.09298v2, Definition 9.11, `Def_regular_pt`, lines 4951--4963):
there is an $n$-dimensional smooth manifold $M'$, a subinterval $I' := D.\mathrm{carrier} \subseteq
I$ that is an open neighborhood of $\mathfrak{t}(x_0)$ in $I$, a smooth Ricci flow
$(M', (g'_t)_{t \in I'})$ (`model : RiemannianSpaceTimeModel n` with `IsSolutionOn model.S`), and a
map $\phi : M' \times I' \to \mathcal{X}$ such that:
1. (`Def_regular_pt_1`, line 4954): $x_0 \in U := \phi(M' \times I')$;
2. (`Def_regular_pt_2`, lines 4955--4956): $\phi$ is a homeomorphism from $M' \times I'$ onto its
   image $U$ (with respect to `X.naturalTopology`) and $U$ is open in $(\mathcal{X}, \mathcal{T})$;
3. (`Def_regular_pt_3`, line 4957): for any $t \in I'$, $\phi_t(M') := \phi(M' \times \{t\})
   \subseteq \mathcal{X}_t$ and $\phi_t : (M', d_{g'_t}) \to (\mathcal{X}_t, d_t)$ is a local
   isometry (`riemannianEDistOf (model.S.base.metric t)`).
The forward and backward heat equations on the heat kernel $K(x; y)$ and conjugate heat density $v$
are carried by `RegularSpacetimeData` and `RegularSpacetimePairData` (Theorem 9.12(d),(f)). -/
structure RegularPointChart (X : MetricFlow.{u}) (n : ℕ) (x₀ : X.X) where
  /-- The underlying $n$-dimensional Ricci flow spacetime model $(M', I', (g'_t)_{t \in I'})$. -/
  model : RiemannianSpaceTimeModel.{u} n
  /-- $I' := \mathrm{model}.D.\mathrm{carrier} \subseteq I$. -/
  subinterval_I : model.D.carrier ⊆ X.I
  /-- $I'$ is relatively open in $I$ (and in particular a neighborhood in $I$ of $\mathfrak{t}(x)$
  for every $x \in \phi(M' \times I')$). -/
  isOpenIn_I : ∃ V : Set ℝ, IsOpen V ∧ model.D.carrier = X.I ∩ V
  /-- Every time of the chart carrier lies in the closure of the chart's regular times.  This
  permits a chart to include a one-sided endpoint of `X.I` (where `model.D.regular` is the
  interior) while preventing the degenerate case `model.D.regular = ∅`. -/
  regular_dense : model.D.carrier ⊆ closure model.D.regular
  /-- The chart map $\phi : M' \to \mathbb{R} \to \mathcal{X}$ (representing
  $\phi : M' \times I' \to \mathcal{X}$). -/
  phi : model.M → ℝ → X.X
  /-- The inverse chart map $\phi^{-1} : \mathcal{X} \to M' \times \mathbb{R}$ on $U$. -/
  phiInv : X.X → model.M × ℝ
  /-- The image open set $U := \phi(M' \times I') \subseteq \mathcal{X}$. -/
  U : Set X.X
  /-- $U = \phi(M' \times I')$. -/
  U_eq : U = {x : X.X | ∃ p : model.M, ∃ t ∈ model.D.carrier, phi p t = x}
  /-- (1) Spatial coordinate $p_0 \in M'$ of $x_0$. -/
  p₀ : model.M
  /-- (1) Time coordinate $t_0 \in I'$ of $x_0$. -/
  t₀ : ℝ
  /-- (1) $t_0 \in I'$. -/
  ht₀ : t₀ ∈ model.D.carrier
  /-- (1) $\phi(p_0, t_0) = x_0$, so $x_0 \in \phi(M' \times I') = U$. -/
  phi_base : phi p₀ t₀ = x₀
  /-- (2) $U$ is open in $(\mathcal{X}, \mathcal{T})$. -/
  isNaturalOpen_U : X.IsNaturalOpen U
  /-- (2) Left inverse on $M' \times I'$: $\phi^{-1}(\phi(p, t)) = (p, t)$ for all $t \in I'$. -/
  left_inv : ∀ (p : model.M) (t : ℝ), t ∈ model.D.carrier → phiInv (phi p t) = (p, t)
  /-- (2) Right inverse on $U$: for every $x \in U$, $(\phi^{-1}(x)).2 \in I'$ and
  $\phi((\phi^{-1}(x)).1, (\phi^{-1}(x)).2) = x$. -/
  right_inv : ∀ x ∈ U, (phiInv x).2 ∈ model.D.carrier ∧ phi (phiInv x).1 (phiInv x).2 = x
  /-- (2) Continuity of $\mathfrak{t} = (\phi^{-1}(\cdot)).2$ on $(U, \mathcal{T}|_U)$ (i.e. every
  open time-slab in $U$ is natural-open in $\mathcal{X}$, while spatial openness of $\phi_t$ on
  each time-slice is given by `local_isometry`). -/
  naturalOpen_time_image : ∀ O : Set ℝ,
    IsOpen O → X.IsNaturalOpen {x : X.X | x ∈ U ∧ (phiInv x).2 ∈ O}
  /-- (2) Continuity of $\phi$ into $(U, \mathcal{T}|_U)$: the preimage in $M' \times I'$ of any
  natural-open subset $W \subseteq \mathcal{X}$ is open in $M' \times I'$. -/
  isOpen_preimage : ∀ W : Set X.X, X.IsNaturalOpen W →
    ∃ O : Set (model.M × ℝ), IsOpen O ∧
      ∀ (p : model.M) (t : ℝ), t ∈ model.D.carrier → (phi p t ∈ W ↔ (p, t) ∈ O)
  /-- (3) Time-preservation: $\mathfrak{t}(\phi(p, t)) = t$ for all $p \in M'$ and $t \in I'$, so
  $\phi_t(M') \subseteq \mathcal{X}_t$. -/
  time_preserving : ∀ (p : model.M) (t : ℝ), t ∈ model.D.carrier → X.tf (phi p t) = t
  /-- (3) Local isometry of $\phi_t : (M', d_{g'_t}) \to (\mathcal{X}_t, d_t)$ for every $t \in I'$
  (arXiv:2008.09298v2, `Def_regular_pt_3`, line 4957): around every $p \in M'$ there is an open
  neighborhood $W \subseteq M'$ of $p$ whose image in $\mathcal{X}_t$ is open and on which the
  slice distance $d_t(\phi_t(q_1), \phi_t(q_2))$ equals the Riemannian distance
  $d_{g'_t}(q_1, q_2)$ (`riemannianEDistOf (model.S.base.metric t)`). -/
  local_isometry : ∀ (t : ℝ) (ht : t ∈ model.D.carrier) (p : model.M),
    ∃ W : Set model.M,
      IsOpen W ∧ p ∈ W ∧
      @IsOpen (X.Slice t) (X.metric t).toUniformSpace.toTopologicalSpace
        ((fun q : model.M => (⟨phi q t, time_preserving q t ht⟩ : X.Slice t)) '' W) ∧
      ∀ q₁ ∈ W, ∀ q₂ ∈ W,
        ENNReal.ofReal
          (@dist (X.Slice t) (X.metric t).toDist
            ⟨phi q₁ t, time_preserving q₁ t ht⟩
            ⟨phi q₂ t, time_preserving q₂ t ht⟩) =
          riemannianEDistOf (I := model.I) (model.S.base.metric t) q₁ q₂

namespace RegularPointChart

variable {X : MetricFlow.{u}} {n : ℕ} {x₀ : X.X} (C : RegularPointChart X n x₀)

/-- The basepoint $x_0$ lies in the chart domain $U = \phi(M' \times I')$. -/
theorem mem_U : x₀ ∈ C.U := by
  rw [C.U_eq]
  exact ⟨C.p₀, C.t₀, C.ht₀, C.phi_base⟩

/-- The slice embedding $\phi_t : M' \to \mathcal{X}_t$ at time $t \in I'$. -/
def phiSlice (t : ℝ) (ht : t ∈ C.model.D.carrier) (p : C.model.M) : X.Slice t :=
  ⟨C.phi p t, C.time_preserving p t ht⟩

/-- Every image point $\phi(p, t)$ with $t \in I'$ belongs to $C.U$. -/
theorem phi_mem_U (p : C.model.M) {t : ℝ} (ht : t ∈ C.model.D.carrier) :
    C.phi p t ∈ C.U := by
  rw [C.U_eq]
  exact ⟨p, t, ht, rfl⟩

/-- Recentering a `RegularPointChart` at any point $x \in C.U$. -/
def recenter {x : X.X} (hx : x ∈ C.U) : RegularPointChart X n x where
  model := C.model
  subinterval_I := C.subinterval_I
  isOpenIn_I := C.isOpenIn_I
  regular_dense := C.regular_dense
  phi := C.phi
  phiInv := C.phiInv
  U := C.U
  U_eq := C.U_eq
  p₀ := (C.phiInv x).1
  t₀ := (C.phiInv x).2
  ht₀ := (C.right_inv x hx).1
  phi_base := (C.right_inv x hx).2
  isNaturalOpen_U := C.isNaturalOpen_U
  left_inv := C.left_inv
  right_inv := C.right_inv
  naturalOpen_time_image := C.naturalOpen_time_image
  isOpen_preimage := C.isOpen_preimage
  time_preserving := C.time_preserving
  local_isometry := C.local_isometry

end RegularPointChart

namespace MetricFlow

variable (X : MetricFlow.{u})

/-- A point $x_0 \in \mathcal{X}$ is a **regular point of local dimension $n$** if it admits a
`RegularPointChart X n x₀` (Bamler, Invent. Math. 233 (2023), Definition 9.1, p. 1244;
arXiv:2008.09298v2, Definition 9.11, `Def_regular_pt`, lines 4951--4963). -/
def IsRegularPointOfDim (n : ℕ) (x₀ : X.X) : Prop :=
  Nonempty (RegularPointChart X n x₀)

/-- A point $x_0 \in \mathcal{X}$ is a **regular point** if it is a regular point of some local
dimension $n \in \mathbb{N}$ (Bamler, Invent. Math. 233 (2023), Definition 9.1, p. 1244;
arXiv:2008.09298v2, Definition 9.11, `Def_regular_pt`, lines 4951--4963). -/
def IsRegularPoint (x₀ : X.X) : Prop :=
  ∃ n : ℕ, X.IsRegularPointOfDim n x₀

/-- The set $\mathcal{R}_{(n)} \subseteq \mathcal{X}$ of regular points of local dimension $n$. -/
def regularPartOfDim (n : ℕ) : Set X.X :=
  {x : X.X | X.IsRegularPointOfDim n x}

/-- The **regular part** $\mathcal{R} \subseteq \mathcal{X}$ of a metric flow $\mathcal{X}$
(Bamler, Invent. Math. 233 (2023), Definition 9.3, p. 1246; arXiv:2008.09298v2, Definition 9.13,
lines 4994--4998). -/
def regularPart : Set X.X :=
  {x : X.X | X.IsRegularPoint x}

/-- The **singular part** $\mathcal{S} := \mathcal{X} \setminus \mathcal{R}$ of a metric flow
$\mathcal{X}$ (Bamler, Invent. Math. 233 (2023), Definition 9.3, p. 1246;
arXiv:2008.09298v2, Definition 9.13, line 4997). -/
def singularPart : Set X.X :=
  X.regularPartᶜ

/-- The regular time-$t$ slice $\mathcal{R}_t := \mathcal{R} \cap \mathcal{X}_t$
(arXiv:2008.09298v2, line 4975). -/
def regularSlice (t : ℝ) : Set (X.Slice t) :=
  {x : X.Slice t | x.1 ∈ X.regularPart}

/-- The singular time-$t$ slice $\mathcal{S}_t := \mathcal{S} \cap \mathcal{X}_t$. -/
def singularSlice (t : ℝ) : Set (X.Slice t) :=
  {x : X.Slice t | x.1 ∈ X.singularPart}

@[simp]
theorem mem_regularPartOfDim_iff {n : ℕ} {x : X.X} :
    x ∈ X.regularPartOfDim n ↔ X.IsRegularPointOfDim n x :=
  Iff.rfl

@[simp]
theorem mem_regularPart_iff {x : X.X} :
    x ∈ X.regularPart ↔ X.IsRegularPoint x :=
  Iff.rfl

@[simp]
theorem mem_singularPart_iff {x : X.X} :
    x ∈ X.singularPart ↔ x ∉ X.regularPart :=
  Iff.rfl

theorem regularPart_eq_iUnion :
    X.regularPart = ⋃ n : ℕ, X.regularPartOfDim n := by
  ext x
  simp [regularPart, regularPartOfDim, IsRegularPoint]

@[simp]
theorem regularPart_union_singularPart :
    X.regularPart ∪ X.singularPart = univ :=
  union_compl_self X.regularPart

@[simp]
theorem regularPart_inter_singularPart :
    X.regularPart ∩ X.singularPart = ∅ :=
  inter_compl_self X.regularPart

/-- The set $\mathcal{R}_{(n)}$ of $n$-dimensional regular points is open in the natural topology
$\mathcal{T}$ on $\mathcal{X}$ (Bamler, Invent. Math. 233 (2023), Theorem 9.2, p. 1245;
arXiv:2008.09298v2, Theorem 9.12, `Thm_regular_part_XX`, line 4970). -/
theorem isNaturalOpen_regularPartOfDim (n : ℕ) :
    X.IsNaturalOpen (X.regularPartOfDim n) := by
  have heq : X.regularPartOfDim n =
      ⋃ (x₀ : X.X) (C : RegularPointChart X n x₀), C.U := by
    ext x
    simp only [mem_regularPartOfDim_iff, IsRegularPointOfDim, mem_iUnion]
    constructor
    · rintro ⟨C⟩
      exact ⟨x, C, C.mem_U⟩
    · rintro ⟨x₀, C, hxU⟩
      exact ⟨C.recenter hxU⟩
  rw [heq]
  exact X.isNaturalOpen_iUnion fun x₀ =>
    X.isNaturalOpen_iUnion fun C => C.isNaturalOpen_U

/-- The regular part $\mathcal{R} \subseteq \mathcal{X}$ is open in the natural topology
$\mathcal{T}$ on $\mathcal{X}$ (Bamler, Invent. Math. 233 (2023), Theorem 9.2, p. 1245;
arXiv:2008.09298v2, Theorem 9.12, `Thm_regular_part_XX`, line 4970). -/
theorem isNaturalOpen_regularPart :
    X.IsNaturalOpen X.regularPart := by
  rw [X.regularPart_eq_iUnion]
  exact X.isNaturalOpen_iUnion X.isNaturalOpen_regularPartOfDim

end MetricFlow

/-! ### Ricci flow spacetime structure on $\mathcal{R}$ (BamCompact §9.2, Theorem 9.12) -/

/-- The smooth $(n+1)$-dimensional Ricci flow spacetime structure
$(\mathcal{R}, \mathfrak{t}, \partial_{\mathfrak{t}}, g)$ and heat kernel $K$ on the regular part
$\mathcal{R} \subseteq \mathcal{X}$ of a metric flow $\mathcal{X}$
(Bamler, Invent. Math. 233 (2023), Theorem 9.2, pp. 1245--1246; arXiv:2008.09298v2,
Theorem 9.12, `Thm_regular_part_XX`, lines 4969--4990):
* `regSet` is covered by a compatible smooth Ricci flow atlas
  `chartAt : ∀ x₀ ∈ regSet, RegularPointChart X n x₀` with `(chartAt x₀ hx₀).U ⊆ regSet`, so every
  point of `regSet` is an $n$-dimensional regular point in `X.regularPartOfDim n` and `regSet` is
  open in `X.naturalTopology`;
* on every chart $C = \mathrm{chartAt}\,x_0\,hx_0$, `sliceVolume` agrees with the pushforward of
  `riemannianVolumeMeasure (C.model.S.base.metric t)`, the curvature quantities `rmNorm`,
  `ricNorm`, `scalarCurv` agree with `riemannianRmNorm`, `riemannianRicNorm`, and
  `C.model.S.scalar` of `C.model.S.base.metric t`, and the trajectories `timeFlow` of
  $\partial_{\mathfrak{t}}$ agree with the product time-lines $s \mapsto C.\mathrm{phi}\,p\,s$;
* Theorem 9.12(f) (`Thm_regular_part_XX_f`, lines 4982--4988): the heat kernel
  $K(x; y) > 0$ on $\{(x; y) \in \mathcal{X} \times \mathcal{R} : \mathfrak{t}(x) >
  \mathfrak{t}(y)\}$ represents $\nu_{x; s}|_{\mathcal{R}_s} = K(x; \cdot) \, dg_s$, solves the
  conjugate heat equation $\square^*_y K(x; \cdot) = 0$ on $\mathcal{R}_{< \mathfrak{t}(x)}$ in
  every chart, and solves the forward heat equation $\square_x K(\cdot; y) = 0$ on
  $\mathcal{R}_{> \mathfrak{t}(y)}$ in every chart. -/
structure RegularSpacetimeData (X : MetricFlow.{u}) (n : ℕ) where
  /-- The open regular subset $\mathcal{R} \subseteq \mathcal{X}$ of local dimension $n$. -/
  regSet : Set X.X
  /-- `regSet` is the $n$-dimensional regular part `X.regularPartOfDim n`
  (Bamler, `synthflow31-arxiv-2.tex` lines 4994--4998 and 5411). -/
  regSet_eq : regSet = X.regularPartOfDim n
  /-- Smooth Ricci flow spacetime chart centered at each regular point $x_0 \in \mathcal{R}$. -/
  chartAt : ∀ (x₀ : X.X), x₀ ∈ regSet → RegularPointChart X n x₀
  /-- Each chart domain $(C.\mathrm{U})$ is contained in `regSet`. -/
  chartAt_U_subset : ∀ (x₀ : X.X) (hx₀ : x₀ ∈ regSet), (chartAt x₀ hx₀).U ⊆ regSet
  /-- The Riemannian volume measure $dg_t$ on $\mathcal{X}_t$ (supported on $\mathcal{R}_t$). -/
  sliceVolume : ∀ t : ℝ, t ∈ X.I → Measure (X.Slice t)
  /-- Compatibility of `sliceVolume` with the Riemannian volume measure
  `riemannianVolumeMeasure (C.model.S.base.metric t)` in every chart
  $C = \mathrm{chartAt}\,x_0\,hx_0$. -/
  sliceVolume_chart :
    ∀ (x₀ : X.X) (hx₀ : x₀ ∈ regSet)
      (t : ℝ) (ht : t ∈ (chartAt x₀ hx₀).model.D.carrier)
      (A : Set (chartAt x₀ hx₀).model.M),
      MeasurableSet A →
      sliceVolume t ((chartAt x₀ hx₀).subinterval_I ht)
        (((chartAt x₀ hx₀).phiSlice t ht) '' A) =
      (chartAt x₀ hx₀).model.volumeMeasure t A
  /-- Pointwise Riemann curvature norm $|\mathrm{Rm}|(x)$ on $\mathcal{X}$. -/
  rmNorm : X.X → ℝ
  /-- In every chart $C = \mathrm{chartAt}\,x_0\,hx_0$, $|\mathrm{Rm}|(\phi(p, t))$ equals the
  Riemann curvature tensor norm `riemannianRmNorm (C.model.S.base.metric t) p`. -/
  rmNorm_chart :
    ∀ (x₀ : X.X) (hx₀ : x₀ ∈ regSet)
      (p : (chartAt x₀ hx₀).model.M) (t : ℝ),
      t ∈ (chartAt x₀ hx₀).model.D.carrier →
      rmNorm ((chartAt x₀ hx₀).phi p t) =
        riemannianRmNorm (I := (chartAt x₀ hx₀).model.I)
          ((chartAt x₀ hx₀).model.S.base.metric t) p
  /-- Pointwise Ricci curvature norm $|\mathrm{Ric}|(x)$ on $\mathcal{X}$. -/
  ricNorm : X.X → ℝ
  /-- In every chart $C = \mathrm{chartAt}\,x_0\,hx_0$, $|\mathrm{Ric}|(\phi(p, t))$ equals the
  Ricci tensor norm `riemannianRicNorm (C.model.S.base.metric t) p`. -/
  ricNorm_chart :
    ∀ (x₀ : X.X) (hx₀ : x₀ ∈ regSet)
      (p : (chartAt x₀ hx₀).model.M) (t : ℝ),
      t ∈ (chartAt x₀ hx₀).model.D.carrier →
      ricNorm ((chartAt x₀ hx₀).phi p t) =
        riemannianRicNorm (I := (chartAt x₀ hx₀).model.I)
          ((chartAt x₀ hx₀).model.S.base.metric t) p
  /-- Pointwise scalar curvature $R(x)$ on $\mathcal{X}$. -/
  scalarCurv : X.X → ℝ
  /-- In every chart $C = \mathrm{chartAt}\,x_0\,hx_0$, $R(\phi(p, t))$ equals the scalar curvature
  `C.model.S.scalar t p` of `C.model.S.base.metric t`. -/
  scalarCurv_chart :
    ∀ (x₀ : X.X) (hx₀ : x₀ ∈ regSet)
      (p : (chartAt x₀ hx₀).model.M) (t : ℝ),
      t ∈ (chartAt x₀ hx₀).model.D.carrier →
      scalarCurv ((chartAt x₀ hx₀).phi p t) =
        (chartAt x₀ hx₀).model.S.scalar t p
  /-- Survival predicate `survivesTo x s` along the trajectories of the time vector field
  $\partial_{\mathfrak{t}}$ (Definition 9.3, `def_points_in_RF_spacetimes`, lines 4877--4884). -/
  survivesTo : X.X → ℝ → Prop
  /-- Trajectory map $x(s) := \gamma_x(s)$ of the time vector field $\partial_{\mathfrak{t}}$
  (Definition 9.3, line 4882). -/
  timeFlow : X.X → ℝ → X.X
  /-- Every $x \in \mathcal{R}$ survives to its own time $\mathfrak{t}(x)$ with
  $x(\mathfrak{t}(x)) = x$. -/
  survivesTo_self : ∀ x ∈ regSet, survivesTo x (X.tf x) ∧ timeFlow x (X.tf x) = x
  /-- Whenever $x \in \mathcal{R}$ survives to $s \in I$, $x(s) \in \mathcal{R}$ and
  $\mathfrak{t}(x(s)) = s$. -/
  timeFlow_mem_and_tf : ∀ x ∈ regSet, ∀ s ∈ X.I, survivesTo x s →
    timeFlow x s ∈ regSet ∧ X.tf (timeFlow x s) = s
  /-- In every chart $C = \mathrm{chartAt}\,x_0\,hx_0$, the trajectory of $\partial_{\mathfrak{t}}$
  through $\phi(p, t)$ is given by $s \mapsto \phi(p, s)$ for all
  $t, s \in C.\mathrm{model}.D.\mathrm{carrier}$. -/
  timeFlow_chart :
    ∀ (x₀ : X.X) (hx₀ : x₀ ∈ regSet)
      (p : (chartAt x₀ hx₀).model.M) (t s : ℝ),
      t ∈ (chartAt x₀ hx₀).model.D.carrier →
      s ∈ (chartAt x₀ hx₀).model.D.carrier →
      survivesTo ((chartAt x₀ hx₀).phi p t) s ∧
      timeFlow ((chartAt x₀ hx₀).phi p t) s = (chartAt x₀ hx₀).phi p s
  /-- The heat kernel $K(x; y)$ on $\mathcal{X} \times \mathcal{R}$ for $\mathfrak{t}(x) >
  \mathfrak{t}(y)$ (Theorem 9.12(f) and Definition 9.14, lines 4982--4988, 5000--5002). -/
  heatKernel : X.X → X.X → ℝ
  /-- Strict positivity $K(x; y) > 0$ for $x \in \mathcal{X}$ and $y \in \mathcal{R}$ with
  $\mathfrak{t}(y) < \mathfrak{t}(x)$ (Theorem 9.12(f), line 4983). -/
  heatKernel_pos : ∀ (x : X.X) (y : X.X), y ∈ regSet → X.tf y < X.tf x → 0 < heatKernel x y
  /-- Representation $d\nu_{x; s} = K(x; \cdot) \, dg_s$ on $\mathcal{R}_s$ for all
  $x \in \mathcal{X}$ and $s \in I$ with $s < \mathfrak{t}(x)$ (Theorem 9.12(f), line 4984). -/
  nu_restrict_eq_withDensity :
    ∀ (x : X.X) (s : ℝ) (hs : s ∈ X.I) (hst : s < X.tf x),
      ((X.nu x s hs hst.le : Measure (X.Slice s)).restrict {y : X.Slice s | y.1 ∈ regSet}) =
        ((sliceVolume s hs).restrict {y : X.Slice s | y.1 ∈ regSet}).withDensity
          (fun y : X.Slice s => ENNReal.ofReal (heatKernel x y.1))
  /-- For every $x \in \mathcal{X}$ and $s \in I$ with $s < \mathfrak{t}(x)$, the conjugate heat
  kernel measure $\nu_{x; s}$ puts zero mass on the singular slice $\mathcal{X}_s \setminus
  \mathcal{R}_s$. -/
  nu_compl_regSlice_zero :
    ∀ (x : X.X) (s : ℝ) (hs : s ∈ X.I) (hst : s < X.tf x),
      ((X.nu x s hs hst.le : Measure (X.Slice s)) {y : X.Slice s | y.1 ∉ regSet}) = 0
  /-- For every $x \in \mathcal{X}$ and every chart $C = \mathrm{chartAt}\,y_0\,hy_0$, the pullback
  $(q, s) \mapsto K(x; C.\mathrm{phi}\,q\,s)$ is smooth on $C.\mathrm{model}.M$ and solves the
  conjugate heat equation $\square^*_y K(x; \cdot) = 0$ for
  $s \in C.\mathrm{model}.D.\mathrm{carrier}$ with $s < \mathfrak{t}(x)$
  (Theorem 9.12(f), lines 4985--4986). -/
  heatKernel_conj_heat_eq :
    ∀ (x : X.X) (y₀ : X.X) (hy₀ : y₀ ∈ regSet)
      (s : ℝ), s ∈ (chartAt y₀ hy₀).model.D.carrier → s < X.tf x →
      let C := chartAt y₀ hy₀
      ContMDiff C.model.I 𝓘(ℝ, ℝ) ∞ (fun q : C.model.M => heatKernel x (C.phi q s)) ∧
      ∀ q : C.model.M,
        HasDerivWithinAt (fun s' : ℝ => heatKernel x (C.phi q s'))
          (-laplacianAt (I := C.model.I) (flowG (I := C.model.I) C.model.S) s
              (fun q' : C.model.M => heatKernel x (C.phi q' s)) q +
            C.model.S.scalar s q * heatKernel x (C.phi q s))
          C.model.D.carrier s
  /-- For every $y \in \mathcal{R}$ and every chart $C = \mathrm{chartAt}\,x_0\,hx_0$, the pullback
  $(p, t) \mapsto K(C.\mathrm{phi}\,p\,t; y)$ is smooth on $C.\mathrm{model}.M$ and solves the
  forward heat equation $\square_x K(\cdot; y) = 0$ for $t \in C.\mathrm{model}.D.\mathrm{carrier}$
  with $\mathfrak{t}(y) < t$ (Theorem 9.12(f), line 4987). -/
  heatKernel_forward_heat_eq :
    ∀ (y : X.X), y ∈ regSet →
      ∀ (x₀ : X.X) (hx₀ : x₀ ∈ regSet)
        (t : ℝ), t ∈ (chartAt x₀ hx₀).model.D.carrier → X.tf y < t →
        let C := chartAt x₀ hx₀
        ContMDiff C.model.I 𝓘(ℝ, ℝ) ∞ (fun p : C.model.M => heatKernel (C.phi p t) y) ∧
        ∀ p : C.model.M,
          HasDerivWithinAt (fun t' : ℝ => heatKernel (C.phi p t') y)
            (laplacianAt (I := C.model.I) (flowG (I := C.model.I) C.model.S) t
              (fun p' : C.model.M => heatKernel (C.phi p' t) y) p)
            C.model.D.carrier t

namespace RegularSpacetimeData

variable {X : MetricFlow.{u}} {n : ℕ} (R : RegularSpacetimeData X n)

/-- Every point of `R.regSet` is an $n$-dimensional regular point of $\mathcal{X}$. -/
theorem subset_regularPartOfDim : R.regSet ⊆ X.regularPartOfDim n :=
  fun x hx => ⟨R.chartAt x hx⟩

/-- `R.regSet` is open in the natural topology $\mathcal{T}$ on $\mathcal{X}$. -/
theorem isNaturalOpen_regSet : X.IsNaturalOpen R.regSet := by
  have heq : R.regSet = ⋃ (x₀ : X.X) (hx₀ : x₀ ∈ R.regSet), (R.chartAt x₀ hx₀).U := by
    ext x
    simp only [mem_iUnion]
    constructor
    · intro hx
      exact ⟨x, hx, (R.chartAt x hx).mem_U⟩
    · rintro ⟨x₀, hx₀, hxU⟩
      exact R.chartAt_U_subset x₀ hx₀ hxU
  rw [heq]
  exact X.isNaturalOpen_iUnion fun x₀ =>
    X.isNaturalOpen_iUnion fun hx₀ => (R.chartAt x₀ hx₀).isNaturalOpen_U

/-- $|\mathrm{Rm}|(x) \ge 0$ on `R.regSet`. -/
theorem rmNorm_nonneg {x : X.X} (hx : x ∈ R.regSet) : 0 ≤ R.rmNorm x := by
  let C := R.chartAt x hx
  have h := R.rmNorm_chart x hx C.p₀ C.t₀ C.ht₀
  rw [C.phi_base] at h
  rw [h]
  exact riemannianRmNorm_nonneg _ _

/-- $|\mathrm{Ric}|(x) \ge 0$ on `R.regSet`. -/
theorem ricNorm_nonneg {x : X.X} (hx : x ∈ R.regSet) : 0 ≤ R.ricNorm x := by
  let C := R.chartAt x hx
  have h := R.ricNorm_chart x hx C.p₀ C.t₀ C.ht₀
  rw [C.phi_base] at h
  rw [h]
  exact riemannianRicNorm_nonneg _ _

/-- The regular slice $\mathcal{R}_t := \{y \in \mathcal{X}_t \mid y \in \mathcal{R}\}$. -/
def regSlice (t : ℝ) : Set (X.Slice t) :=
  {y : X.Slice t | y.1 ∈ R.regSet}

/-- The Riemannian volume $|B(x_0, r)|_{g_{t_0}}$ of the distance ball $B(x_0, r) \subseteq
\mathcal{X}_{t_0}$ ($t_0 = \mathfrak{t}(x_0)$). -/
def ballVolume (x₀ : X.X) (r : ℝ) : ℝ≥0∞ :=
  R.sliceVolume (X.tf x₀) (X.tf_mem x₀)
    (@Metric.ball (X.Slice (X.tf x₀)) (X.metric (X.tf x₀)).toPseudoMetricSpace ⟨x₀, rfl⟩ r)

/-- The parabolic neighborhood $P(x_0; A, -T^-, T^+) \subseteq \mathcal{X}$
(Bamler, Invent. Math. 233 (2023), Definition 9.6, p. 1246; arXiv:2008.09298v2,
lines 4901--4908). -/
def parabolicNbhd (x₀ : X.X) (A T_minus T_plus : ℝ) : Set X.X :=
  {y : X.X | ∃ z : X.Slice (X.tf x₀),
    z.1 ∈ R.regSet ∧
    @dist (X.Slice (X.tf x₀)) (X.metric (X.tf x₀)).toDist z ⟨x₀, rfl⟩ < A ∧
    X.tf y ∈ Icc (X.tf x₀ - T_minus) (X.tf x₀ + T_plus) ∧
    R.survivesTo z.1 (X.tf y) ∧
    R.timeFlow z.1 (X.tf y) = y}

/-- The two-sided parabolic ball $P(x_0; r) := P(x_0; r, -r^2, r^2)$
(Bamler, Invent. Math. 233 (2023), Definition 9.6, p. 1246; arXiv:2008.09298v2, line 4910). -/
def parabolicBall (x₀ : X.X) (r : ℝ) : Set X.X :=
  R.parabolicNbhd x₀ r (r ^ 2) (r ^ 2)

/-- The parabolic neighborhood $P(x_0; A, -T^-, T^+)$ is **unscathed** if $x_0 \in \mathcal{R}$ and
every $z \in B(x_0, A) \subseteq \mathcal{X}_{\mathfrak{t}(x_0)}$ lies in $\mathcal{R}$ and
survives throughout $[\mathfrak{t}(x_0) - T^-, \mathfrak{t}(x_0) + T^+] \cap I$
(Bamler, Invent. Math. 233 (2023), Definition 9.6, p. 1246; arXiv:2008.09298v2, line 4907). -/
def IsUnscathedParabolicNbhd (x₀ : X.X) (A T_minus T_plus : ℝ) : Prop :=
  0 < A ∧ 0 ≤ T_minus ∧ 0 ≤ T_plus ∧
  x₀ ∈ R.regSet ∧
  ∀ z : X.Slice (X.tf x₀),
    @dist (X.Slice (X.tf x₀)) (X.metric (X.tf x₀)).toDist z ⟨x₀, rfl⟩ < A →
      z.1 ∈ R.regSet ∧
      ∀ t ∈ X.I ∩ Icc (X.tf x₀ - T_minus) (X.tf x₀ + T_plus), R.survivesTo z.1 t

/-- The two-sided parabolic ball $P(x_0; r)$ is **unscathed**
(Bamler, Invent. Math. 233 (2023), Definition 9.6, p. 1246; arXiv:2008.09298v2,
lines 4907--4913). -/
def IsUnscathedParabolicBall (x₀ : X.X) (r : ℝ) : Prop :=
  R.IsUnscathedParabolicNbhd x₀ r (r ^ 2) (r ^ 2)

/-- Theorem 9.12(d) (`Thm_regular_part_XX_d`, lines 4979--4980): a conjugate heat flow
$(\mu_t)_{t \in I_*}$ on $\mathcal{X}$ over $I_* \subseteq I$ is represented by a smooth density
$v : \mathcal{X} \to \mathbb{R}$ on $\mathcal{R}_{I_*}$ if:
1. $v(x) > 0$ for all $x \in \mathcal{R}_{I_*}$;
2. $d\mu_t|_{\mathcal{R}_t} = v \, dg_t$ for all $t \in I_*$;
3. in every chart $C = \mathrm{chartAt}\,x_0\,hx_0$, the pullback
   $(p, t) \mapsto v(C.\mathrm{phi}\,p\,t)$ is $C^\infty$ on $C.\mathrm{model}.M$ at each
   $t \in I_* \cap C.\mathrm{model}.D.\mathrm{carrier}$ and satisfies the conjugate heat equation
   $\square^* (v \circ C.\mathrm{phi}) = (-\partial_t - \Delta_{g'_t} + R_{g'_t})(v \circ
   C.\mathrm{phi}) = 0$ on $I_* \cap C.\mathrm{model}.D.\mathrm{carrier}$. -/
def HasConjHeatDensityOn (I_star : Set ℝ) (hI_star : I_star ⊆ X.I)
    (μ : ∀ t : ℝ, t ∈ I_star → ProbabilityMeasure (X.Slice t))
    (v : X.X → ℝ) : Prop :=
  (∀ x ∈ R.regSet, X.tf x ∈ I_star → 0 < v x) ∧
  (∀ (t : ℝ) (ht : t ∈ I_star),
    (R.regSlice t).Nonempty →
    ((μ t ht : Measure (X.Slice t)) (R.regSlice t)ᶜ) = 0) ∧
  (∀ (t : ℝ) (ht : t ∈ I_star),
    ((μ t ht : Measure (X.Slice t)).restrict (R.regSlice t)) =
      ((R.sliceVolume t (hI_star ht)).restrict (R.regSlice t)).withDensity
        (fun y : X.Slice t => ENNReal.ofReal (v y.1))) ∧
  (∀ (x₀ : X.X) (hx₀ : x₀ ∈ R.regSet)
    (t : ℝ), t ∈ I_star ∩ (R.chartAt x₀ hx₀).model.D.carrier →
    let C := R.chartAt x₀ hx₀
    ContMDiff C.model.I 𝓘(ℝ, ℝ) ∞ (fun p : C.model.M => v (C.phi p t)) ∧
    ∀ p : C.model.M,
      HasDerivWithinAt (fun s : ℝ => v (C.phi p s))
        (-laplacianAt (I := C.model.I) (flowG (I := C.model.I) C.model.S) t
            (fun q : C.model.M => v (C.phi q t)) p +
          C.model.S.scalar t p * v (C.phi p t))
        (I_star ∩ C.model.D.carrier) t)

/-- Specialization of `HasConjHeatDensityOn` to the entire time domain $I_* = X.I$. -/
def HasConjHeatDensity (μ : ∀ t : ℝ, t ∈ X.I → ProbabilityMeasure (X.Slice t))
    (v : X.X → ℝ) : Prop :=
  R.HasConjHeatDensityOn X.I Subset.rfl μ v

/-- Localized version of `HasConjHeatDensityOn` on a subset $S \subseteq \mathcal{X}$ (such as the
two-sided parabolic ball $P(x_i; r)$ in Definition 9.30, `synthflow31-arxiv-2.tex` line 5419):
1. $v(x) > 0$ for all $x \in S \cap \mathcal{R}_{I_*}$;
2. $d\mu_t|_{S_t \cap \mathcal{R}_t} = v \, dg_t|_{S_t \cap \mathcal{R}_t}$ for all $t \in I_*$,
   where $S_t := \{y \in \mathcal{X}_t \mid y \in S\}$;
3. in every chart $C = \mathrm{chartAt}\,x_0\,hx_0$ with $x_0 \in S \cap \mathcal{R}$, for each
   $t \in I_* \cap C.\mathrm{model}.D.\mathrm{carrier}$ and $p \in C.\mathrm{model}.M$ with
   $C.\mathrm{phi}\,p\,t \in S$, $(q, s) \mapsto v(C.\mathrm{phi}\,q\,s)$ is $C^\infty$ at $p$ and
   satisfies the conjugate heat equation $\square^* (v \circ C.\mathrm{phi}) = 0$ at $(p, t)$. -/
def HasConjHeatDensityOnSet (S : Set X.X) (I_star : Set ℝ) (hI_star : I_star ⊆ X.I)
    (μ : ∀ t : ℝ, t ∈ I_star → ProbabilityMeasure (X.Slice t))
    (v : X.X → ℝ) : Prop :=
  (∀ x ∈ S, x ∈ R.regSet → X.tf x ∈ I_star → 0 < v x) ∧
  (∀ (t : ℝ) (ht : t ∈ I_star),
    let S_t : Set (X.Slice t) := {y : X.Slice t | y.1 ∈ S ∧ y.1 ∈ R.regSet}
    ((μ t ht : Measure (X.Slice t)).restrict S_t) =
      ((R.sliceVolume t (hI_star ht)).restrict S_t).withDensity
        (fun y : X.Slice t => ENNReal.ofReal (v y.1))) ∧
  (∀ (x₀ : X.X) (hx₀ : x₀ ∈ R.regSet), x₀ ∈ S →
    ∀ (t : ℝ), t ∈ I_star ∩ (R.chartAt x₀ hx₀).model.D.carrier →
      let C := R.chartAt x₀ hx₀
      ∀ p : C.model.M, C.phi p t ∈ S →
        ContMDiffAt C.model.I 𝓘(ℝ, ℝ) ∞ (fun q : C.model.M => v (C.phi q t)) p ∧
        HasDerivWithinAt (fun s : ℝ => v (C.phi p s))
          (-laplacianAt (I := C.model.I) (flowG (I := C.model.I) C.model.S) t
              (fun q : C.model.M => v (C.phi q t)) p +
            C.model.S.scalar t p * v (C.phi p t))
          (I_star ∩ C.model.D.carrier) t)

end RegularSpacetimeData

/-- A metric flow pair $P = (\mathcal{X}, (\mu_t)_{t \in I'})$ equipped with an $n$-dimensional
Ricci flow spacetime structure on its regular part $\mathcal{R}$ and a smooth positive conjugate
heat density $v : \mathcal{X} \to \mathbb{R}$ solving $\square^* v = 0$ and representing $\mu_t$
on $\mathcal{R}_t$ (Theorem 9.12(d), lines 4979--4980). -/
structure RegularSpacetimePairData (P : MetricFlowPair.{u}) (n : ℕ)
    extends RegularSpacetimeData P.X n where
  /-- The smooth positive conjugate heat density $v : \mathcal{X} \to \mathbb{R}$ on
  $\mathcal{R}$. -/
  conjHeatDensity : P.X.X → ℝ
  /-- $v$ is positive, smooth in every chart, solves $\square^* v = 0$, and satisfies
  $d\mu_t|_{\mathcal{R}_t} = v \, dg_t$. -/
  hasConjHeatDensity : toRegularSpacetimeData.HasConjHeatDensity P.mu conjHeatDensity

/-! ### Standing hypotheses of BamCompact §9.4 and Smooth convergence set $\mathcal{R}^*$ -/

/-- A subset $I \subseteq \mathbb{R}$ is a **left-open interval** if it is order-connected (an
interval) and has no minimum element: for every $t \in I$, there exists $s \in I$ with $s < t$
(Bamler, Invent. Math. 233 (2023), Section 9.4, p. 1253; arXiv:2008.09298v2,
`synthflow31-arxiv-2.tex` lines 1404, 4948, 5399, 5792). -/
def IsLeftOpenInterval (I : Set ℝ) : Prop :=
  I.OrdConnected ∧ ∀ t ∈ I, ∃ s ∈ I, s < t

/-- The entire real line $\mathbb{R}$ (`univ`) is a left-open interval. -/
theorem isLeftOpenInterval_univ : IsLeftOpenInterval univ :=
  ⟨ordConnected_univ, fun t _ => ⟨t - 1, mem_univ _, by linarith⟩⟩

/-- A metric flow $\mathcal{X}$ is **intrinsic at time $t$** if the time-slice
$(\mathcal{X}_t, d_t)$ is a length metric space: for any $a, b \in \mathcal{X}_t$ and
$\varepsilon > 0$, there is a continuous curve $\gamma : [0, 1] \to \mathcal{X}_t$ connecting $a$
and $b$ of metric length $\mathrm{eVariationOn}\,\gamma\,[0, 1] < d_t(a, b) + \varepsilon$
(Bamler, Invent. Math. 233 (2023), Definition 8.1, p. 1236; arXiv:2008.09298v2,
`synthflow31-arxiv-2.tex` line 4708). -/
def MetricFlow.IsIntrinsicAt (X : MetricFlow.{u}) (t : ℝ) : Prop :=
  ∀ (a b : X.Slice t) (ε : ℝ), 0 < ε →
    ∃ γ : ℝ → X.Slice t,
      ContinuousOn γ (Icc (0 : ℝ) 1) ∧
      γ 0 = a ∧ γ 1 = b ∧
      eVariationOn γ (Icc (0 : ℝ) 1) < ENNReal.ofReal (dist a b + ε)

/-- A metric flow $\mathcal{X}$ over $I$ is **intrinsic** if it is intrinsic at every time
$t \in I$ (Bamler, `synthflow31-arxiv-2.tex` line 4709). -/
def MetricFlow.IsIntrinsic (X : MetricFlow.{u}) : Prop :=
  ∀ t ∈ X.I, X.IsIntrinsicAt t

/-- A metric flow $\mathcal{X}$ over $I$ is **almost always intrinsic** if it is intrinsic for
almost all $t \in I$ with respect to Lebesgue measure (Bamler, `synthflow31-arxiv-2.tex`
line 4709). -/
def MetricFlow.IsAlmostAlwaysIntrinsic (X : MetricFlow.{u}) : Prop :=
  volume {t ∈ X.I | ¬ X.IsIntrinsicAt t} = 0

/-- Standing hypotheses of Section 9.4 (`\subsection{Smooth convergence on the regular part}`) of
R. H. Bamler, *Compactness theory of the space of Super Ricci flows*, Invent. Math. 233 (2023),
p. 1253 (= arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`, lines 5397--5411):
1. each $P_i$ ($i \in \mathbb{N}$) and $P_\infty$ is fully defined over its left-open time interval
   $I^i$ / $I^\infty$ (lines 5397, 5399);
2. $\mathcal{X}^i$ is almost always intrinsic for all $i \in \mathbb{N}$ (line 5398; and hence
   $\mathcal{X}^\infty$ is almost always intrinsic by Theorem 8.3, line 5410);
3. $\mathcal{X}^i$ ($i \in \mathbb{N}$) and $\mathcal{X}^\infty$ are $H$-concentrated for some
   uniform $H < \infty$ (line 5398);
4. $(P_i)$ $\mathbb{F}$-converges on compact time-intervals to $P_\infty$ within $\mathfrak{C}$,
   uniform over $J$ (eq. (9.1), `eq_XXimui_convergence_in_smooth_sec`, lines 5400--5406);
5. if $t_{\max} := \max I^\infty$ exists (`IsGreatest P_lim.I t_max`), then all flows
   $\mathcal{X}^i$ ($i \in \mathbb{N}$) and $\mathcal{X}^\infty$ are intrinsic at time $t_{\max}$
   and the $\mathbb{F}$-convergence is time-wise at time $t_{\max}$ (`t_max ∈ J`, line 5407);
6. $\mathcal{R}^i = (R_{\mathrm{seq}}\,i).\mathrm{regSet} = (P\,i).X.\mathrm{regularPartOfDim}\,n$
   for all $i \in \mathbb{N}$ and $\mathcal{R}^\infty = R_{\lim}.\mathrm{regSet} =
   P_{\lim}.X.\mathrm{regularPartOfDim}\,n$ (line 5411). -/
structure BamCompactSec9_4Hypotheses (n : ℕ)
    (P : ℕ → MetricFlowPair.{u}) (P_lim : MetricFlowPair.{u})
    (C : SeqPairCorrespondence P P_lim) (J : Set ℝ)
    (R_seq : ∀ i : ℕ, RegularSpacetimePairData (P i) n)
    (R_lim : RegularSpacetimePairData P_lim n) : Prop where
  /-- Each $P_i$ ($i \in \mathbb{N}$) is fully defined over its interval $I^i$ (line 5397). -/
  fullyDefined_seq : ∀ i : ℕ, (P i).X.I = (P i).I
  /-- $P_\infty$ is fully defined over its interval $I^\infty$ (line 5397). -/
  fullyDefined_lim : P_lim.X.I = P_lim.I
  /-- Each interval $I^i$ ($i \in \mathbb{N}$) is left-open (line 5399). -/
  leftOpen_seq : ∀ i : ℕ, IsLeftOpenInterval (P i).I
  /-- The limit interval $I^\infty$ is left-open (line 5399). -/
  leftOpen_lim : IsLeftOpenInterval P_lim.I
  /-- Each $\mathcal{X}^i$ ($i \in \mathbb{N}$) is almost always intrinsic (line 5398). -/
  almostAlwaysIntrinsic_seq : ∀ i : ℕ, (P i).X.IsAlmostAlwaysIntrinsic
  /-- Uniform $H$-concentration for all $i \in \mathbb{N} \cup \{\infty\}$ for some $H < \infty$
  (line 5398). -/
  uniform_hConcentrated :
    ∃ H : ℝ, 0 ≤ H ∧ (∀ i : ℕ, (P i).X.IsHConcentrated H) ∧ P_lim.X.IsHConcentrated H
  /-- $\mathbb{F}$-convergence on compact time-intervals within $\mathfrak{C}$, uniform over $J$
  (lines 5400--5406). -/
  fConverges : FConvergesOnCompactIntervalsWithin P P_lim C J
  /-- If $t_{\max} = \max I^\infty$ exists, then all flows $\mathcal{X}^i$ ($i \in \mathbb{N} \cup
  \{\infty\}$) are intrinsic at $t_{\max}$ and the convergence is time-wise at $t_{\max}$
  (line 5407). -/
  at_tmax :
    ∀ t_max : ℝ, IsGreatest P_lim.I t_max →
      (∀ i : ℕ, (P i).X.IsIntrinsicAt t_max) ∧
      P_lim.X.IsIntrinsicAt t_max ∧
      t_max ∈ J
  /-- $(R_{\mathrm{seq}}\,i).\mathrm{regSet} = (P\,i).X.\mathrm{regularPartOfDim}\,n$ for each
  $i \in \mathbb{N}$ (line 5411). -/
  regSet_seq_eq : ∀ i : ℕ, (R_seq i).regSet = (P i).X.regularPartOfDim n
  /-- $R_{\lim}.\mathrm{regSet} = P_{\lim}.X.\mathrm{regularPartOfDim}\,n$ (line 5411). -/
  regSet_lim_eq : R_lim.regSet = P_lim.X.regularPartOfDim n

/-- **Definition 9.30 (`Def_smooth_convergence`)** of R. H. Bamler, *Compactness theory of the
space of Super Ricci flows*, arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`, lines 5413--5423
(published as Definition 9.20, Invent. Math. 233 (2023), p. 1253):

For a sequence of metric flow pairs $(P_i)_{i \in \mathbb{N}}$ $\mathbb{F}$-converging to $P_\infty$
within a correspondence $\mathfrak{C}$ (uniform over $J$), the convergence is **smooth at a point
$x_\infty \in \mathcal{X}^\infty$** if:
1. there exist a scale $r > 0$ and points $x_i \in \mathcal{X}^i$ such that
   $x_i \xrightarrow[i \to \infty]{\mathfrak{C}, J} x_\infty$ (`PointConvergesWithin`);
2. for large $i$ (`∀ᶠ i in atTop`), $x_i \in \mathcal{R}^i$, the two-sided parabolic ball
   $P(x_i; r) \subset \mathcal{R}^i$ is unscathed (`IsUnscathedParabolicBall (x i) r`), and
   $$\sup_{P(x_i; r)} |\mathrm{Rm}^i| \le r^{-2};$$
3. $\liminf_{i \to \infty} |B(x_i, r)|_{g^i_{\mathfrak{t}_i(x_i)}} > 0$ (i.e. there exists
   $v_0 > 0$ such that $|B(x_i, r)| \ge v_0$ for large $i$);
4. if $\mathfrak{t}_\infty(x_\infty) = t_{\max} = \max I^\infty$ (`IsGreatest P_lim.I`), then in
   addition for large $i$ the density $v^i$ satisfies $d\mu^i = v^i \, dg^i$ on $P(x_i; r)$ with
   uniformly bounded spatial derivatives on $B(x_i, r)$, and there is no $r' \in (0, r)$ and
   sequence $x'_i \in B(x_i, r)$ with $B(x'_i, r') \subset B(x_i, r)$ and
   $\liminf_{i \to \infty} \mu^i_{\mathfrak{t}_i(x_i)}(B(x'_i, r')) = 0$. -/
def IsSmoothConvergencePoint {n : ℕ}
    {P : ℕ → MetricFlowPair.{u}} {P_lim : MetricFlowPair.{u}}
    (C : SeqPairCorrespondence P P_lim) (J : Set ℝ)
    (R_seq : ∀ i : ℕ, RegularSpacetimePairData (P i) n)
    (_R_lim : RegularSpacetimePairData P_lim n)
    (x_lim : P_lim.X.X) : Prop :=
  ∃ (r : ℝ) (x : ∀ i : ℕ, (P i).X.X),
    0 < r ∧
    PointConvergesWithin C.toSeqCorrespondence J x x_lim ∧
    (∀ᶠ i : ℕ in atTop,
      x i ∈ (R_seq i).regSet ∧
      (R_seq i).IsUnscathedParabolicBall (x i) r ∧
      (∀ y ∈ (R_seq i).parabolicBall (x i) r, (R_seq i).rmNorm y ≤ r ^ (-2 : ℤ))) ∧
    (∃ v₀ : ℝ, 0 < v₀ ∧
      ∀ᶠ i : ℕ in atTop,
        ENNReal.ofReal v₀ ≤ (R_seq i).ballVolume (x i) r) ∧
    (IsGreatest P_lim.I (P_lim.X.tf x_lim) →
      -- (4a) Smooth extension of v^i onto P(x_i; r) with d\mu^i = v^i dg^i on P(x_i; r)
      -- for large i (`synthflow31-arxiv-2.tex` line 5419)
      (∀ᶠ i : ℕ in atTop,
        (R_seq i).HasConjHeatDensityOnSet
          ((R_seq i).parabolicBall (x i) r)
          ((P i).X.I ∩ Icc ((P i).X.tf (x i) - r ^ 2) ((P i).X.tf (x i) + r ^ 2))
          inter_subset_left
          (fun t ht => (P i).mu t ht.1)
          (R_seq i).conjHeatDensity) ∧
      -- (4b) For all m >= 1, \limsup_{i \to \infty} \sup_{B(x_i, r)} |\nabla^m v^i| < \infty
      -- on the time-\tf(x_i) slice ball B(x_i, r) (`synthflow31-arxiv-2.tex` line 5420)
      (∀ m : ℕ, 1 ≤ m →
        ∃ C_m : ℝ, 0 ≤ C_m ∧
          ∀ᶠ i : ℕ in atTop,
            let t_i := (P i).X.tf (x i)
            ∀ y : (P i).X.Slice t_i,
              y ∈ @Metric.ball ((P i).X.Slice t_i)
                ((P i).X.metric t_i).toPseudoMetricSpace ⟨x i, rfl⟩ r →
              ∀ (hy : y.1 ∈ (R_seq i).regSet),
                let C_i := (R_seq i).chartAt y.1 hy
                let e := extChartAt C_i.model.I C_i.p₀
                CheegerGromovCompactness.mapDerivNorm m
                  (fun z : C_i.model.E =>
                    (R_seq i).conjHeatDensity (C_i.phi (e.symm z) t_i))
                  (fun _ : C_i.model.E => (0 : ℝ))
                  (e C_i.p₀) ≤ C_m) ∧
      -- (4c) Non-vanishing ball measure for subballs B(x'_i, r') \subset B(x_i, r)
      -- (`synthflow31-arxiv-2.tex` line 5420)
      (∀ r' ∈ Ioo 0 r,
        ∃ μ₀ : ℝ, 0 < μ₀ ∧
          ∀ᶠ i : ℕ in atTop,
            ∀ x' : (P i).X.Slice ((P i).X.tf (x i)),
              @Metric.ball ((P i).X.Slice ((P i).X.tf (x i)))
                ((P i).X.metric ((P i).X.tf (x i))).toPseudoMetricSpace x' r' ⊆
              @Metric.ball ((P i).X.Slice ((P i).X.tf (x i)))
                ((P i).X.metric ((P i).X.tf (x i))).toPseudoMetricSpace ⟨x i, rfl⟩ r →
              ENNReal.ofReal μ₀ ≤
                (((P i).mu ((P i).X.tf (x i)) ((P i).X.tf_mem (x i)) :
                  Measure ((P i).X.Slice ((P i).X.tf (x i)))))
                  (@Metric.ball ((P i).X.Slice ((P i).X.tf (x i)))
                    ((P i).X.metric ((P i).X.tf (x i))).toPseudoMetricSpace x' r')))

/-- The **smooth convergence set** $\mathcal{R}^* \subseteq \mathcal{X}^\infty$ of points at which
the $\mathbb{F}$-convergence $P_i \xrightarrow{\mathbb{F}, \mathfrak{C}} P_\infty$ is smooth
(Bamler, Invent. Math. 233 (2023), Definition 9.20, p. 1253; arXiv:2008.09298v2, Definition 9.30,
`Def_smooth_convergence`, line 5423). -/
def smoothConvergenceSet {n : ℕ}
    {P : ℕ → MetricFlowPair.{u}} {P_lim : MetricFlowPair.{u}}
    (C : SeqPairCorrespondence P P_lim) (J : Set ℝ)
    (R_seq : ∀ i : ℕ, RegularSpacetimePairData (P i) n)
    (R_lim : RegularSpacetimePairData P_lim n) : Set P_lim.X.X :=
  {x_lim : P_lim.X.X | IsSmoothConvergencePoint C J R_seq R_lim x_lim}

@[simp]
theorem mem_smoothConvergenceSet_iff {n : ℕ}
    {P : ℕ → MetricFlowPair.{u}} {P_lim : MetricFlowPair.{u}}
    {C : SeqPairCorrespondence P P_lim} {J : Set ℝ}
    {R_seq : ∀ i : ℕ, RegularSpacetimePairData (P i) n}
    {R_lim : RegularSpacetimePairData P_lim n} {x_lim : P_lim.X.X} :
    x_lim ∈ smoothConvergenceSet C J R_seq R_lim ↔
      IsSmoothConvergencePoint C J R_seq R_lim x_lim :=
  Iff.rfl

namespace RegularPointChart

variable {X X_i : MetricFlow.{u}} {n : ℕ} {x_lim : X.X} {x_i : X_i.X}

/-- **Forward chart-overlap** of the chart `C_lim` at `x_lim` with the chart `C_i` at `ψ_i x_lim`
on the time slice `t` (Theorem 9.31(a), `synthflow31-arxiv-2.tex` lines 5434--5439): the points
`p` of the limit chart whose image `C_lim.phi p t` lies in the domain `U_i` of the exhaustion map
and whose image under `ψ_i` lies in the target chart `C_i.U`.  All forward chart-coordinate
expressions are evaluated only on this set. -/
def forwardOverlap (C_lim : RegularPointChart X n x_lim)
    (C_i : RegularPointChart X_i n x_i) (U_i : Set X.X) (psi_i : X.X → X_i.X)
    (t : ℝ) : Set C_lim.model.M :=
  {p | C_lim.phi p t ∈ U_i ∧ psi_i (C_lim.phi p t) ∈ C_i.U}

/-- **Inverse chart-overlap** of the chart `C_i` at `ψ_i x_lim` with the chart `C_lim` at `x_lim`
on the time slice `t` (Theorem 9.31(a), `synthflow31-arxiv-2.tex` lines 5434--5439): the points
`q` of the target chart whose image `C_i.phi q t` lies in the image `ψ_i '' U_i` and whose image
under `ψ_i^{-1}` lies in the limit chart `C_lim.U`.  All inverse chart-coordinate expressions are
evaluated only on this set. -/
def inverseOverlap (C_i : RegularPointChart X_i n x_i)
    (C_lim : RegularPointChart X n x_lim) (U_i : Set X.X) (psi_i : X.X → X_i.X)
    (psiInv_i : X_i.X → X.X) (t : ℝ) : Set C_i.model.M :=
  {q | C_i.phi q t ∈ psi_i '' U_i ∧ psiInv_i (C_i.phi q t) ∈ C_lim.U}

/-- **Time-overlap** of the trajectory through a point `q` of the target chart: the times `s` at
which `C_i.phi q s` stays inside the image `ψ_i '' U_i` and whose `ψ_i^{-1}`-image stays inside the
limit chart `C_lim.U`.  This is the domain on which the time-vector-field clause (a2) of
Theorem 9.31(a) is evaluated. -/
def timeOverlap (C_i : RegularPointChart X_i n x_i)
    (C_lim : RegularPointChart X n x_lim) (U_i : Set X.X) (psi_i : X.X → X_i.X)
    (psiInv_i : X_i.X → X.X) (q : C_i.model.M) : Set ℝ :=
  {s | s ∈ C_i.model.D.carrier ∧ C_i.phi q s ∈ psi_i '' U_i ∧
    psiInv_i (C_i.phi q s) ∈ C_lim.U}

/-- For a natural-open subset `W` of a metric flow, the set of chart points `p` whose slice image
`C.phi p t` lies in `W` is open in the model manifold.  This is the openness of a chart
parametrization of a natural-open subset, and it is what makes the chart-overlap sets
`forwardOverlap` and `inverseOverlap` open for the exhaustion maps of Theorem 9.31. -/
theorem isOpen_preimage_phi_slice (C : RegularPointChart X n x_lim)
    {W : Set X.X} (hW : X.IsNaturalOpen W) {t : ℝ}
    (ht : t ∈ C.model.D.carrier) :
    IsOpen {p : C.model.M | C.phi p t ∈ W} := by
  obtain ⟨O, hO, hiff⟩ := C.isOpen_preimage W hW
  have hset : {p : C.model.M | C.phi p t ∈ W} = {p : C.model.M | (p, t) ∈ O} := by
    ext p
    exact hiff p t ht
  rw [hset]
  exact hO.preimage (continuous_id.prodMk continuous_const)

end RegularPointChart

/-- Chart-level smooth diffeomorphism property and $C^{[\varepsilon_i^{-1}]}$-closeness for the
exhaustion maps $\psi_i : U_i \to V_i \subset \mathcal{R}^i$ (with inverse $\psi_i^{-1}$) of
Theorem 9.31(a) (`Thm_smooth_convergence_a`, `synthflow31-arxiv-2.tex` lines 5432--5439):
for every $x \in U_i$, $x \in \mathcal{R}^\infty$ (`R_lim.regSet`) and $\psi_i(x) \in \mathcal{R}^i$
(`R_i.regSet`), and on the charts $C_\infty = R_{\lim}.\mathrm{chartAt}\,x\,hx$ and
$C_i = R_i.\mathrm{chartAt}\,(\psi_i(x))\,h\psi_i$ at each time
$t \in C_\infty.\mathrm{model}.D.\mathrm{carrier} \cap C_i.\mathrm{model}.D.\mathrm{carrier}$:

The chart-coordinate statements are made **on the chart overlap only**, as required for a
diffeomorphism defined on $U_i$ (rather than on arbitrary total extensions of $\psi_i$ and
$\psi_i^{-1}$).  For each $x \in U_i$ the target chart is chosen at an explicitly named point
`a` with a proof `ψ_i x = a` (the predicate is equivalent to choosing `a := ψ_i x`); this makes the
chart choice independent of the total extension of `ψ_i`, so that changing `ψ_i` outside `U_i`
leaves the predicate unchanged (`isChartSmoothCloseAt_congr_of_eqOn`).  With
$$V_{\mathrm{fwd}} := \{p : C_\infty.\mathrm{model}.M \mid
  C_\infty.\mathrm{phi}\,p\,t \in U_i \ \wedge\
  \psi_i(C_\infty.\mathrm{phi}\,p\,t) \in C_i.U\},$$
$$V_{\mathrm{inv}} := \{q : C_i.\mathrm{model}.M \mid
  C_i.\mathrm{phi}\,q\,t \in \psi_i'' U_i \ \wedge\
  \psi_i^{-1}(C_i.\mathrm{phi}\,q\,t) \in C_\infty.U\},$$
1. both the forward coordinate map $\tilde{\psi}_{i, t} : V_{\mathrm{fwd}} \to
   C_i.\mathrm{model}.M$ and the inverse coordinate map $\tilde{\psi}_{i, t}^{-1} :
   V_{\mathrm{inv}} \to C_\infty.\mathrm{model}.M$ are $C^\infty$
   (`ContMDiffOn C_lim.model.I C_i.model.I ∞` and
   `ContMDiffOn C_i.model.I C_lim.model.I ∞`);
2. $V_{\mathrm{fwd}}$ and $V_{\mathrm{inv}}$ are open;
3. for every $p \in V_{\mathrm{fwd}}$ and every derivative order $r \in \mathbb{N}$ with
   $(r : \mathbb{R}) \le \varepsilon_i^{-1}$, in local chart coordinates
   `extChartAt C_lim.model.I p`, the $r$-th Fréchet derivative norm
   `CheegerGromovCompactness.mapDerivNorm r` is bounded by $\varepsilon_i$ for strictly the three
   quantities in Theorem 9.31(a) (lines 5436--5438):
   - the **genuine chart-coordinate tensor norm** of the pulled-back metric difference
     $\psi_i^* g^i_t - g^\infty_t$, i.e. `mapDerivNorm r` of
     `pullbackMetricCoefficients (g^i_t) (psi_coord ∘ e^{-1}) -
     pullbackMetricCoefficients (g^\infty_t) e^{-1}`
     (line 5436: $\|\psi_i^* g^i - g^\infty\|_{C^{[\varepsilon_i^{-1}]}(U_i)} \le \varepsilon_i$).
     This norm bounds the whole $(0,2)$-tensor difference, not the pairings with arbitrary
     sections (which are unbounded under rescaling of one section); it is isolated as the
     predicate `IsChartMetricTensorCloseAt`.
   - the pulled-back time vector field $\psi_i^* \partial^i_{\mathfrak{t}} -
     \partial^\infty_{\mathfrak{t}}$ represented in $C_\infty$-coordinates by the time derivative
     $s \mapsto e((C_\infty.\mathrm{phiInv}(\psi_i^{-1}(C_i.\mathrm{phi}\,q'\,s))).1)$ at $s = t$
     (line 5437:
     $\|\psi_i^* \partial^i_{\mathfrak{t}} -
     \partial^\infty_{\mathfrak{t}}\|_{C^{[\varepsilon_i^{-1}]}(U_i)} \le \varepsilon_i$); the
     derivative is taken on the time-overlap `timeOverlap` where the trajectory through `q'` stays
     in the domain of `ψ_i^{-1}` (the set is required to be a neighborhood of `t`, so outside
     values of the total extension of `ψ_i^{-1}` cannot affect the derivative), and
   - the pulled-back conjugate heat density $v^i \circ \psi_i - v^\infty$
     (line 5438:
     $\|v^i \circ \psi_i - v^\infty\|_{C^{[\varepsilon_i^{-1}]}(U_i)} \le \varepsilon_i$). -/
def IsChartSmoothCloseAt {n : ℕ}
    {P_i P_lim : MetricFlowPair.{u}}
    (R_i : RegularSpacetimePairData P_i n)
    (R_lim : RegularSpacetimePairData P_lim n)
    (U_i : Set P_lim.X.X)
    (psi_i : P_lim.X.X → P_i.X.X)
    (psiInv_i : P_i.X.X → P_lim.X.X)
    (eps_i : ℝ) : Prop :=
  ∀ x ∈ U_i, ∃ (hx : x ∈ R_lim.regSet) (a : P_i.X.X) (_hax : psi_i x = a)
      (hψx : a ∈ R_i.regSet),
    let C_lim := R_lim.chartAt x hx
    let C_i := R_i.chartAt a hψx
    ∀ t ∈ C_lim.model.D.carrier ∩ C_i.model.D.carrier,
      let psi_coord : C_lim.model.M → C_i.model.M :=
        fun p => (C_i.phiInv (psi_i (C_lim.phi p t))).1
      let psiInv_coord : C_i.model.M → C_lim.model.M :=
        fun q => (C_lim.phiInv (psiInv_i (C_i.phi q t))).1
      IsOpen (C_lim.forwardOverlap C_i U_i psi_i t) ∧
      IsOpen (C_i.inverseOverlap C_lim U_i psi_i psiInv_i t) ∧
      ContMDiffOn C_lim.model.I C_i.model.I ∞ psi_coord
        (C_lim.forwardOverlap C_i U_i psi_i t) ∧
      ContMDiffOn C_i.model.I C_lim.model.I ∞ psiInv_coord
        (C_i.inverseOverlap C_lim U_i psi_i psiInv_i t) ∧
      ContMDiffOn C_lim.model.I 𝓘(ℝ, ℝ) ∞
        (fun p : C_lim.model.M => R_i.conjHeatDensity (psi_i (C_lim.phi p t)) -
          R_lim.conjHeatDensity (C_lim.phi p t))
        (C_lim.forwardOverlap C_i U_i psi_i t) ∧
      ∀ p ∈ C_lim.forwardOverlap C_i U_i psi_i t,
        C_i.timeOverlap C_lim U_i psi_i psiInv_i (psi_coord p) ∈
          𝓝[C_i.model.D.carrier] t ∧
        ∀ (r : ℕ), (r : ℝ) ≤ eps_i⁻¹ →
          let e := extChartAt C_lim.model.I p
          -- (a3) ||v^i \circ \psi_i - v^\infty||_{C^{[eps_i^{-1}]}(U_i)} <= eps_i (line 5438)
          CheegerGromovCompactness.mapDerivNorm r
            (fun z : C_lim.model.E =>
              R_i.conjHeatDensity (psi_i (C_lim.phi (e.symm z) t)))
            (fun z : C_lim.model.E =>
              R_lim.conjHeatDensity (C_lim.phi (e.symm z) t))
            (e p) ≤ eps_i ∧
          -- (a2) ||\psi_i^* \partial^i_{\tf} - \partial^\infty_{\tf}||_{C^{[eps_i^{-1}]}(U_i)} <=
          -- eps_i (line 5437)
          CheegerGromovCompactness.mapDerivNorm r
            (fun z : C_lim.model.E =>
              let p' := e.symm z
              let q' := psi_coord p'
              derivWithin (fun s : ℝ =>
                e (C_lim.phiInv (psiInv_i (C_i.phi q' s))).1)
                C_i.model.D.carrier t)
            (fun _ : C_lim.model.E => (0 : C_lim.model.E))
            (e p) ≤ eps_i ∧
          -- (a1) ||\psi_i^* g^i - g^\infty||_{C^{[eps_i^{-1}]}(U_i)} <= eps_i (line 5436),
          -- measured in the genuine tensor norm of the difference of the two (0,2)-tensors and
          -- its first r derivatives (not on arbitrary section pairings, which would be unbounded)
          CheegerGromovCompactness.mapDerivNorm r
            (fun z : C_lim.model.E =>
              DifferentialGeometry.Geometry.pullbackMetricCoefficients
                (C_i.model.S.base.metric t) (fun z' : C_lim.model.E => psi_coord (e.symm z')) z)
            (fun z : C_lim.model.E =>
              DifferentialGeometry.Geometry.pullbackMetricCoefficients
                (C_lim.model.S.base.metric t) (fun z' : C_lim.model.E => e.symm z') z)
            (e p) ≤ eps_i

/-- The metric-tensor clause of `IsChartSmoothCloseAt`: the genuine chart-coordinate tensor
norm of `ψ_i^* g^i - g^∞` and its derivatives up to order `⌊ε_i⁻¹⌋` on the forward chart overlap
`V_fwd` (Theorem 9.31(a), `synthflow31-arxiv-2.tex` line 5436).

This predicate isolates the repaired metric clause so that non-vanishing metric perturbations
can be tested independently of the time-vector-field and conjugate-heat-density clauses. It is
definitionally the metric component of `IsChartSmoothCloseAt`. -/
def IsChartMetricTensorCloseAt {n : ℕ}
    {P_i P_lim : MetricFlowPair.{u}}
    (R_i : RegularSpacetimePairData P_i n)
    (R_lim : RegularSpacetimePairData P_lim n)
    (U_i : Set P_lim.X.X)
    (psi_i : P_lim.X.X → P_i.X.X)
    (eps_i : ℝ) : Prop :=
  ∀ x ∈ U_i, ∃ (hx : x ∈ R_lim.regSet) (a : P_i.X.X) (_hax : psi_i x = a)
      (hψx : a ∈ R_i.regSet),
    let C_lim := R_lim.chartAt x hx
    let C_i := R_i.chartAt a hψx
    ∀ t ∈ C_lim.model.D.carrier ∩ C_i.model.D.carrier,
      let psi_coord : C_lim.model.M → C_i.model.M :=
        fun p => (C_i.phiInv (psi_i (C_lim.phi p t))).1
      IsOpen (C_lim.forwardOverlap C_i U_i psi_i t) ∧
      ∀ p ∈ C_lim.forwardOverlap C_i U_i psi_i t, ∀ (r : ℕ), (r : ℝ) ≤ eps_i⁻¹ →
        let e := extChartAt C_lim.model.I p
        CheegerGromovCompactness.mapDerivNorm r
          (fun z : C_lim.model.E =>
            DifferentialGeometry.Geometry.pullbackMetricCoefficients
              (C_i.model.S.base.metric t)
              (fun z' : C_lim.model.E => psi_coord (e.symm z')) z)
          (fun z : C_lim.model.E =>
            DifferentialGeometry.Geometry.pullbackMetricCoefficients
              (C_lim.model.S.base.metric t) (fun z' : C_lim.model.E => e.symm z') z)
          (e p) ≤ eps_i


theorem IsChartSmoothCloseAt.metricTensorClose {n : ℕ}
    {P_i P_lim : MetricFlowPair.{u}}
    {R_i : RegularSpacetimePairData P_i n}
    {R_lim : RegularSpacetimePairData P_lim n}
    {U_i : Set P_lim.X.X} {psi_i : P_lim.X.X → P_i.X.X}
    {psiInv_i : P_i.X.X → P_lim.X.X} {eps_i : ℝ}
    (h : IsChartSmoothCloseAt R_i R_lim U_i psi_i psiInv_i eps_i) :
    IsChartMetricTensorCloseAt R_i R_lim U_i psi_i eps_i := by
  intro x hx
  obtain ⟨hxR, a, hax, hψx, hclause⟩ := h x hx
  refine ⟨hxR, a, hax, hψx, ?_⟩
  dsimp only
  intro t ht
  obtain ⟨hopen, _hopenInv, _hforward, _hinverse, _hdensity, hbounds⟩ := hclause t ht
  exact ⟨hopen, fun p hp r hr => ((hbounds p hp).2 r hr).2.2⟩

/-- If the metric-tensor clause fails, then the full chart smooth-closeness predicate fails. -/
theorem not_isChartSmoothCloseAt_of_not_metricTensorClose {n : ℕ}
    {P_i P_lim : MetricFlowPair.{u}}
    {R_i : RegularSpacetimePairData P_i n}
    {R_lim : RegularSpacetimePairData P_lim n}
    {U_i : Set P_lim.X.X} {psi_i : P_lim.X.X → P_i.X.X}
    {psiInv_i : P_i.X.X → P_lim.X.X} {eps_i : ℝ}
    (h : ¬ IsChartMetricTensorCloseAt R_i R_lim U_i psi_i eps_i) :
    ¬ IsChartSmoothCloseAt R_i R_lim U_i psi_i psiInv_i eps_i :=
  fun hs => h hs.metricTensorClose

/-- `mapDerivNorm r f f x = 0`: the `r`-th derivative norm of a function against itself
vanishes. -/
theorem mapDerivNorm_self {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ) (f : E → F) (x : E) :
    CheegerGromovCompactness.mapDerivNorm r f f x = 0 := by
  unfold CheegerGromovCompactness.mapDerivNorm
  have hzero : (fun y : E => f y - f y) = fun _ => (0 : F) := by
    ext y
    exact sub_self (f y)
  rw [hzero, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]

/-- The `r`-th derivative norm `mapDerivNorm` depends only on the germ of the two functions:
if `f₁ - g₁` and `f₂ - g₂` agree in a neighborhood of `x`, then their `r`-th derivative norms at
`x` agree. -/
theorem mapDerivNorm_congr_of_eventuallyEq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₁ f₂ g₁ g₂ : E → F} {x : E}
    (hf : (fun y : E => f₁ y - g₁ y) =ᶠ[𝓝 x] (fun y : E => f₂ y - g₂ y))
    (r : ℕ) :
    CheegerGromovCompactness.mapDerivNorm r f₁ g₁ x =
      CheegerGromovCompactness.mapDerivNorm r f₂ g₂ x := by
  unfold CheegerGromovCompactness.mapDerivNorm
  exact congrArg norm ((hf.iteratedFDeriv ℝ r).self_of_nhds)

/-- The manifold derivative of a map between manifolds depends only on the germ: if
`f₁ = f₂` on an open set containing `x`, then `mfderiv f₁ x = mfderiv f₂ x`. -/
theorem mfderiv_congr_of_eqOn_open
    {V E H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    {f₁ f₂ : V → M} {s : Set V}
    (hs : IsOpen s) (h : EqOn f₁ f₂ s) {x : V} (hx : x ∈ s) :
    mfderiv (I := 𝓘(ℝ, V)) (I' := I) f₁ x = mfderiv (I := 𝓘(ℝ, V)) (I' := I) f₂ x := by
  have hfx : f₁ x = f₂ x := h hx
  have h' := (Filter.eventuallyEq_of_mem (hs.mem_nhds hx) h).mfderiv_eq
    (I := 𝓘(ℝ, V)) (I' := I)
  rw [hfx] at h'
  have hcast : (tangentSpaceCast I (f₂ x) (f₂ x) :
      TangentSpace I (f₂ x) →L[ℝ] TangentSpace I (f₂ x)) = ContinuousLinearMap.id ℝ _ := by
    ext v
    rfl
  rw [hcast, ContinuousLinearMap.id_comp] at h'
  exact h'

/-- The chart-coordinate metric pullback `pullbackMetricCoefficients g f x` depends only on the
germ of `f`: if `f₁ = f₂` on an open set containing `x`, then the pulled-back coefficient
tensors at `x` agree. -/
theorem pullbackMetricCoefficients_congr_of_eqOn_open
    {V E H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    {g : SmoothRiemannianMetric I M} {f₁ f₂ : V → M} {s : Set V}
    (hs : IsOpen s) (h : EqOn f₁ f₂ s) {x : V} (hx : x ∈ s) :
    DifferentialGeometry.Geometry.pullbackMetricCoefficients g f₁ x =
      DifferentialGeometry.Geometry.pullbackMetricCoefficients g f₂ x := by
  have hm := mfderiv_congr_of_eqOn_open (I := I) hs h hx
  have hfx : f₁ x = f₂ x := h hx
  simp only [DifferentialGeometry.Geometry.pullbackMetricCoefficients, hm]
  rw [hfx]

/-- **Invariance of the chart smooth-closeness predicate under changes of the total extensions
outside the chart overlap** (review of `46b8b40` finding 2): if `ψ'` agrees with `ψ` on `U_i` and
`ψ'^{-1}` agrees with `ψ^{-1}` on `ψ '' U_i`, then `IsChartSmoothCloseAt` is unchanged.  All
clauses are evaluated on the chart overlaps `forwardOverlap`, `inverseOverlap` and `timeOverlap`,
so values of the total maps outside their domains do not enter. -/
theorem isChartSmoothCloseAt_congr_of_eqOn {n : ℕ}
    {P_i P_lim : MetricFlowPair.{u}}
    {R_i : RegularSpacetimePairData P_i n}
    {R_lim : RegularSpacetimePairData P_lim n}
    {U_i : Set P_lim.X.X}
    {psi psi' : P_lim.X.X → P_i.X.X}
    {psiInv psiInv' : P_i.X.X → P_lim.X.X} {eps : ℝ}
    (h : IsChartSmoothCloseAt R_i R_lim U_i psi psiInv eps)
    (hpsi : EqOn psi' psi U_i)
    (hpsiInv : EqOn psiInv' psiInv (psi '' U_i)) :
    IsChartSmoothCloseAt R_i R_lim U_i psi' psiInv' eps := by
  intro x hx
  obtain ⟨hxR, a, hax, hψx, hclause⟩ := h x hx
  have hax' : psi' x = a := (hpsi hx).trans hax
  refine ⟨hxR, a, hax', hψx, ?_⟩
  dsimp only at hclause ⊢
  intro t ht
  obtain ⟨hopen, hopenInv, hforward, hinverse, hdensity, hbounds⟩ := hclause t ht
  have himage : psi' '' U_i = psi '' U_i := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hpsi hz).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, hpsi hz⟩
  have hVfwd : (R_lim.chartAt x hxR).forwardOverlap (R_i.chartAt a hψx)
      U_i psi' t =
      (R_lim.chartAt x hxR).forwardOverlap (R_i.chartAt a hψx) U_i psi t := by
    ext p
    simp only [RegularPointChart.forwardOverlap, mem_ofPred_eq]
    constructor
    · rintro ⟨hpU, hpC⟩
      exact ⟨hpU, by rw [hpsi hpU] at hpC; exact hpC⟩
    · rintro ⟨hpU, hpC⟩
      exact ⟨hpU, by rw [hpsi hpU]; exact hpC⟩
  have hVinv : (R_i.chartAt a hψx).inverseOverlap (R_lim.chartAt x hxR)
      U_i psi' psiInv' t =
      (R_i.chartAt a hψx).inverseOverlap (R_lim.chartAt x hxR) U_i psi psiInv t := by
    ext q
    simp only [RegularPointChart.inverseOverlap, mem_ofPred_eq]
    rw [himage]
    constructor
    · rintro ⟨hq, hqU⟩
      exact ⟨hq, by rw [hpsiInv hq] at hqU; exact hqU⟩
    · rintro ⟨hq, hqU⟩
      exact ⟨hq, by rw [hpsiInv hq]; exact hqU⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hVfwd]
  · rwa [hVinv]
  · rw [hVfwd]
    exact hforward.congr fun q hq => by
      rw [hpsi hq.1]
  · rw [hVinv]
    exact hinverse.congr fun q hq => by
      rw [hpsiInv hq.1]
  · rw [hVfwd]
    exact hdensity.congr fun q hq => by
      rw [hpsi hq.1]
  · intro q hq
    rw [hVfwd] at hq
    obtain ⟨htime, hbound⟩ := hbounds q hq
    have hcont : ContinuousAt (fun z : (R_lim.chartAt x hxR).model.E =>
        (extChartAt (R_lim.chartAt x hxR).model.I q).symm z)
        ((extChartAt (R_lim.chartAt x hxR).model.I q) q) :=
      continuousAt_extChartAt_symm q
    have hqeq : (R_i.chartAt a hψx).phiInv
        (psi' ((R_lim.chartAt x hxR).phi q t)) =
        (R_i.chartAt a hψx).phiInv
          (psi ((R_lim.chartAt x hxR).phi q t)) := by
      rw [hpsi hq.1]
    have htime' : (R_i.chartAt a hψx).timeOverlap (R_lim.chartAt x hxR)
        U_i psi' psiInv'
        ((R_i.chartAt a hψx).phiInv
          (psi' ((R_lim.chartAt x hxR).phi q t))).1 ∈
          𝓝[(R_i.chartAt a hψx).model.D.carrier] t := by
      rw [hqeq]
      refine Filter.mem_of_superset htime ?_
      intro s hs
      dsimp only [RegularPointChart.timeOverlap, mem_ofPred_eq] at hs ⊢
      exact ⟨hs.1, by simpa [himage] using hs.2.1, by rw [hpsiInv hs.2.1]; exact hs.2.2⟩
    have hqV : (extChartAt (R_lim.chartAt x hxR).model.I q).symm
        ((extChartAt (R_lim.chartAt x hxR).model.I q) q) ∈
        (R_lim.chartAt x hxR).forwardOverlap (R_i.chartAt a hψx) U_i psi t := by
      rwa [(extChartAt (R_lim.chartAt x hxR).model.I q).left_inv
        (mem_extChartAt_source q)]
    refine ⟨htime', fun r hr => ⟨?_, ?_, ?_⟩⟩
    · have heq : (fun z : (R_lim.chartAt x hxR).model.E =>
          R_i.conjHeatDensity (psi' ((R_lim.chartAt x hxR).phi
            ((extChartAt (R_lim.chartAt x hxR).model.I q).symm z) t)) -
          R_lim.conjHeatDensity ((R_lim.chartAt x hxR).phi
            ((extChartAt (R_lim.chartAt x hxR).model.I q).symm z) t)) =ᶠ[
          𝓝 ((extChartAt (R_lim.chartAt x hxR).model.I q) q)]
          (fun z => R_i.conjHeatDensity (psi ((R_lim.chartAt x hxR).phi
            ((extChartAt (R_lim.chartAt x hxR).model.I q).symm z) t)) -
          R_lim.conjHeatDensity ((R_lim.chartAt x hxR).phi
            ((extChartAt (R_lim.chartAt x hxR).model.I q).symm z) t)) := by
        filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds hqV)] with z hz
        rw [hpsi hz.1]
      rw [mapDerivNorm_congr_of_eventuallyEq heq r]
      exact (hbound r hr).1
    · have heq : (fun z : (R_lim.chartAt x hxR).model.E =>
          let p' := (extChartAt (R_lim.chartAt x hxR).model.I q).symm z
          let q' := ((R_i.chartAt a hψx).phiInv
            (psi' ((R_lim.chartAt x hxR).phi p' t))).1
          derivWithin (fun s : ℝ =>
            (extChartAt (R_lim.chartAt x hxR).model.I q)
              ((R_lim.chartAt x hxR).phiInv
                (psiInv' ((R_i.chartAt a hψx).phi q' s))).1)
            (R_i.chartAt a hψx).model.D.carrier t) =ᶠ[
          𝓝 ((extChartAt (R_lim.chartAt x hxR).model.I q) q)]
          (fun z =>
          let p' := (extChartAt (R_lim.chartAt x hxR).model.I q).symm z
          let q' := ((R_i.chartAt a hψx).phiInv
            (psi ((R_lim.chartAt x hxR).phi p' t))).1
          derivWithin (fun s : ℝ =>
            (extChartAt (R_lim.chartAt x hxR).model.I q)
              ((R_lim.chartAt x hxR).phiInv
                (psiInv ((R_i.chartAt a hψx).phi q' s))).1)
            (R_i.chartAt a hψx).model.D.carrier t) := by
        filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds hqV)] with z hz
        have hqeq' : ((R_i.chartAt a hψx).phiInv
            (psi' ((R_lim.chartAt x hxR).phi
              ((extChartAt (R_lim.chartAt x hxR).model.I q).symm z) t))).1 =
            ((R_i.chartAt a hψx).phiInv
              (psi ((R_lim.chartAt x hxR).phi
                ((extChartAt (R_lim.chartAt x hxR).model.I q).symm z) t))).1 := by
          rw [hpsi hz.1]
        dsimp only
        rw [hqeq']
        have hfun : (fun s : ℝ =>
            (extChartAt (R_lim.chartAt x hxR).model.I q)
              ((R_lim.chartAt x hxR).phiInv
                (psiInv' ((R_i.chartAt a hψx).phi
                  ((R_i.chartAt a hψx).phiInv
                    (psi ((R_lim.chartAt x hxR).phi
                      ((extChartAt (R_lim.chartAt x hxR).model.I q).symm z) t))).1
                  s))).1) =ᶠ[𝓝[(R_i.chartAt a hψx).model.D.carrier] t]
            (fun s : ℝ =>
            (extChartAt (R_lim.chartAt x hxR).model.I q)
              ((R_lim.chartAt x hxR).phiInv
                (psiInv ((R_i.chartAt a hψx).phi
                  ((R_i.chartAt a hψx).phiInv
                    (psi ((R_lim.chartAt x hxR).phi
                      ((extChartAt (R_lim.chartAt x hxR).model.I q).symm z) t))).1
                  s))).1) := by
          filter_upwards [((hbounds ((extChartAt (R_lim.chartAt x hxR).model.I q).symm z)
            hz).1)] with s hs
          dsimp only [RegularPointChart.timeOverlap, mem_ofPred_eq] at hs
          rw [hpsiInv hs.2.1]
        rw [hfun.derivWithin_eq_of_mem ht.2]
      have hsub : (fun z : (R_lim.chartAt x hxR).model.E =>
          (let p' := (extChartAt (R_lim.chartAt x hxR).model.I q).symm z
           let q' := ((R_i.chartAt a hψx).phiInv
             (psi' ((R_lim.chartAt x hxR).phi p' t))).1
           derivWithin (fun s : ℝ =>
             (extChartAt (R_lim.chartAt x hxR).model.I q)
               ((R_lim.chartAt x hxR).phiInv
                 (psiInv' ((R_i.chartAt a hψx).phi q' s))).1)
             (R_i.chartAt a hψx).model.D.carrier t) - 0) =ᶠ[
          𝓝 ((extChartAt (R_lim.chartAt x hxR).model.I q) q)]
          (fun z =>
          (let p' := (extChartAt (R_lim.chartAt x hxR).model.I q).symm z
           let q' := ((R_i.chartAt a hψx).phiInv
             (psi ((R_lim.chartAt x hxR).phi p' t))).1
           derivWithin (fun s : ℝ =>
             (extChartAt (R_lim.chartAt x hxR).model.I q)
               ((R_lim.chartAt x hxR).phiInv
                 (psiInv ((R_i.chartAt a hψx).phi q' s))).1)
             (R_i.chartAt a hψx).model.D.carrier t) - 0) := by
        filter_upwards [heq] with z hz
        rw [hz]
      rw [mapDerivNorm_congr_of_eventuallyEq hsub r]
      exact (hbound r hr).2.1
    · have hs : IsOpen ((extChartAt (R_lim.chartAt x hxR).model.I q).target ∩
          (extChartAt (R_lim.chartAt x hxR).model.I q).symm ⁻¹'
            ((R_lim.chartAt x hxR).forwardOverlap (R_i.chartAt a hψx)
              U_i psi t)) :=
        (continuousOn_extChartAt_symm q).isOpen_inter_preimage
          (isOpen_extChartAt_target q) hopen
      have hmem : (extChartAt (R_lim.chartAt x hxR).model.I q) q ∈
          (extChartAt (R_lim.chartAt x hxR).model.I q).target ∩
          (extChartAt (R_lim.chartAt x hxR).model.I q).symm ⁻¹'
            ((R_lim.chartAt x hxR).forwardOverlap (R_i.chartAt a hψx)
              U_i psi t) := by
        refine ⟨?_, ?_⟩
        · exact (extChartAt (R_lim.chartAt x hxR).model.I q).map_source
            (mem_extChartAt_source q)
        · simp only [Set.mem_preimage]
          rw [(extChartAt (R_lim.chartAt x hxR).model.I q).left_inv
            (mem_extChartAt_source q)]
          exact hq
      have heq : (fun z : (R_lim.chartAt x hxR).model.E =>
          DifferentialGeometry.Geometry.pullbackMetricCoefficients
            ((R_i.chartAt a hψx).model.S.base.metric t)
            (fun z' => ((R_i.chartAt a hψx).phiInv
              (psi' ((R_lim.chartAt x hxR).phi
                ((extChartAt (R_lim.chartAt x hxR).model.I q).symm z') t))).1) z) =ᶠ[
          𝓝 ((extChartAt (R_lim.chartAt x hxR).model.I q) q)]
          (fun z =>
          DifferentialGeometry.Geometry.pullbackMetricCoefficients
            ((R_i.chartAt a hψx).model.S.base.metric t)
            (fun z' => ((R_i.chartAt a hψx).phiInv
              (psi ((R_lim.chartAt x hxR).phi
                ((extChartAt (R_lim.chartAt x hxR).model.I q).symm z') t))).1) z) := by
        filter_upwards [hs.mem_nhds hmem] with z hz
        exact pullbackMetricCoefficients_congr_of_eqOn_open
          (I := (R_i.chartAt a hψx).model.I) hs
          (fun z' hz' =>
            congrArg (fun y => ((R_i.chartAt a hψx).phiInv y).1)
              (hpsi hz'.2.1)) hz
      have hsub : (fun z : (R_lim.chartAt x hxR).model.E =>
          (DifferentialGeometry.Geometry.pullbackMetricCoefficients
            ((R_i.chartAt a hψx).model.S.base.metric t)
            (fun z' => ((R_i.chartAt a hψx).phiInv
              (psi' ((R_lim.chartAt x hxR).phi
                ((extChartAt (R_lim.chartAt x hxR).model.I q).symm z') t))).1) z) -
          (DifferentialGeometry.Geometry.pullbackMetricCoefficients
            ((R_lim.chartAt x hxR).model.S.base.metric t)
            (fun z' => (extChartAt (R_lim.chartAt x hxR).model.I q).symm z') z)) =ᶠ[
          𝓝 ((extChartAt (R_lim.chartAt x hxR).model.I q) q)]
          (fun z =>
          (DifferentialGeometry.Geometry.pullbackMetricCoefficients
            ((R_i.chartAt a hψx).model.S.base.metric t)
            (fun z' => ((R_i.chartAt a hψx).phiInv
              (psi ((R_lim.chartAt x hxR).phi
                ((extChartAt (R_lim.chartAt x hxR).model.I q).symm z') t))).1) z) -
          (DifferentialGeometry.Geometry.pullbackMetricCoefficients
            ((R_lim.chartAt x hxR).model.S.base.metric t)
            (fun z' => (extChartAt (R_lim.chartAt x hxR).model.I q).symm z') z)) := by
        filter_upwards [heq] with z hz
        rw [hz]
      rw [mapDerivNorm_congr_of_eventuallyEq hsub r]
      exact (hbound r hr).2.2

/-- **Invariance of the metric-tensor chart-closeness predicate under changes outside `U_i`**:
if `ψ'` agrees with `ψ` on `U_i`, then `IsChartMetricTensorCloseAt` is unchanged.  This is the
metric-only analogue of `isChartSmoothCloseAt_congr_of_eqOn`; only values on the forward chart
overlap enter the metric bound. -/
theorem isChartMetricTensorCloseAt_congr_of_eqOn {n : ℕ}
    {P_i P_lim : MetricFlowPair.{u}}
    {R_i : RegularSpacetimePairData P_i n}
    {R_lim : RegularSpacetimePairData P_lim n}
    {U_i : Set P_lim.X.X}
    {psi psi' : P_lim.X.X → P_i.X.X} {eps : ℝ}
    (h : IsChartMetricTensorCloseAt R_i R_lim U_i psi eps)
    (hpsi : EqOn psi' psi U_i) :
    IsChartMetricTensorCloseAt R_i R_lim U_i psi' eps := by
  intro x hx
  obtain ⟨hxR, a, hax, hψx, hclause⟩ := h x hx
  have hax' : psi' x = a := (hpsi hx).trans hax
  refine ⟨hxR, a, hax', hψx, ?_⟩
  dsimp only at hclause ⊢
  intro t ht
  obtain ⟨hopen, hbounds⟩ := hclause t ht
  have hVfwd : (R_lim.chartAt x hxR).forwardOverlap (R_i.chartAt a hψx)
      U_i psi' t =
      (R_lim.chartAt x hxR).forwardOverlap (R_i.chartAt a hψx) U_i psi t := by
    ext p
    simp only [RegularPointChart.forwardOverlap, mem_ofPred_eq]
    constructor
    · rintro ⟨hpU, hpC⟩
      exact ⟨hpU, by rw [hpsi hpU] at hpC; exact hpC⟩
    · rintro ⟨hpU, hpC⟩
      exact ⟨hpU, by rw [hpsi hpU]; exact hpC⟩
  refine ⟨?_, ?_⟩
  · rwa [hVfwd]
  · intro p hp r hr
    rw [hVfwd] at hp
    let e := extChartAt (R_lim.chartAt x hxR).model.I p
    have hs : IsOpen (e.target ∩ e.symm ⁻¹'
        ((R_lim.chartAt x hxR).forwardOverlap (R_i.chartAt a hψx) U_i psi t)) :=
      (continuousOn_extChartAt_symm p).isOpen_inter_preimage
        (isOpen_extChartAt_target p) hopen
    have hmem : e p ∈ e.target ∩ e.symm ⁻¹'
        ((R_lim.chartAt x hxR).forwardOverlap (R_i.chartAt a hψx) U_i psi t) := by
      refine ⟨e.map_source (mem_extChartAt_source p), ?_⟩
      simp only [Set.mem_preimage]
      rw [e.left_inv (mem_extChartAt_source p)]
      exact hp
    have heq : (fun z : (R_lim.chartAt x hxR).model.E =>
        DifferentialGeometry.Geometry.pullbackMetricCoefficients
          ((R_i.chartAt a hψx).model.S.base.metric t)
          (fun z' => ((R_i.chartAt a hψx).phiInv
            (psi' ((R_lim.chartAt x hxR).phi (e.symm z') t))).1) z) =ᶠ[
        𝓝 (e p)]
        (fun z =>
        DifferentialGeometry.Geometry.pullbackMetricCoefficients
          ((R_i.chartAt a hψx).model.S.base.metric t)
          (fun z' => ((R_i.chartAt a hψx).phiInv
            (psi ((R_lim.chartAt x hxR).phi (e.symm z') t))).1) z) := by
      filter_upwards [hs.mem_nhds hmem] with z hz
      exact pullbackMetricCoefficients_congr_of_eqOn_open
        (I := (R_i.chartAt a hψx).model.I) hs
        (fun z' hz' =>
          congrArg (fun y => ((R_i.chartAt a hψx).phiInv y).1)
            (hpsi hz'.2.1)) hz
    have hsub : (fun z : (R_lim.chartAt x hxR).model.E =>
        (DifferentialGeometry.Geometry.pullbackMetricCoefficients
          ((R_i.chartAt a hψx).model.S.base.metric t)
          (fun z' => ((R_i.chartAt a hψx).phiInv
            (psi' ((R_lim.chartAt x hxR).phi (e.symm z') t))).1) z) -
        (DifferentialGeometry.Geometry.pullbackMetricCoefficients
          ((R_lim.chartAt x hxR).model.S.base.metric t)
          (fun z' => e.symm z') z)) =ᶠ[𝓝 (e p)]
        (fun z =>
        (DifferentialGeometry.Geometry.pullbackMetricCoefficients
          ((R_i.chartAt a hψx).model.S.base.metric t)
          (fun z' => ((R_i.chartAt a hψx).phiInv
            (psi ((R_lim.chartAt x hxR).phi (e.symm z') t))).1) z) -
        (DifferentialGeometry.Geometry.pullbackMetricCoefficients
          ((R_lim.chartAt x hxR).model.S.base.metric t)
          (fun z' => e.symm z') z)) := by
      filter_upwards [heq] with z hz
      rw [hz]
    rw [mapDerivNorm_congr_of_eventuallyEq hsub r]
    exact hbounds p hp r hr

/-- The metric-tensor chart-closeness predicate is invariant under changes of the total
extension of `ψ` outside `U_i`, in both directions. -/
theorem isChartMetricTensorCloseAt_iff_congr_of_eqOn {n : ℕ}
    {P_i P_lim : MetricFlowPair.{u}}
    {R_i : RegularSpacetimePairData P_i n}
    {R_lim : RegularSpacetimePairData P_lim n}
    {U_i : Set P_lim.X.X}
    {psi psi' : P_lim.X.X → P_i.X.X} {eps : ℝ}
    (hpsi : EqOn psi' psi U_i) :
    IsChartMetricTensorCloseAt R_i R_lim U_i psi eps ↔
      IsChartMetricTensorCloseAt R_i R_lim U_i psi' eps :=
  ⟨fun h => isChartMetricTensorCloseAt_congr_of_eqOn h hpsi,
    fun h => isChartMetricTensorCloseAt_congr_of_eqOn h fun _ hx => (hpsi hx).symm⟩

/-- The chart smooth-closeness predicate is invariant under changes of the total extensions of
`ψ` and `ψ^{-1}` outside their domains, in both directions. -/
theorem isChartSmoothCloseAt_iff_congr_of_eqOn {n : ℕ}
    {P_i P_lim : MetricFlowPair.{u}}
    {R_i : RegularSpacetimePairData P_i n}
    {R_lim : RegularSpacetimePairData P_lim n}
    {U_i : Set P_lim.X.X}
    {psi psi' : P_lim.X.X → P_i.X.X}
    {psiInv psiInv' : P_i.X.X → P_lim.X.X} {eps : ℝ}
    (hpsi : EqOn psi' psi U_i)
    (hpsiInv : EqOn psiInv' psiInv (psi '' U_i)) :
    IsChartSmoothCloseAt R_i R_lim U_i psi psiInv eps ↔
      IsChartSmoothCloseAt R_i R_lim U_i psi' psiInv' eps := by
  constructor
  · exact fun h => isChartSmoothCloseAt_congr_of_eqOn h hpsi hpsiInv
  · intro h
    refine isChartSmoothCloseAt_congr_of_eqOn h (fun x hx => (hpsi hx).symm) ?_
    intro y hy
    have himage : psi' '' U_i = psi '' U_i := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, (hpsi hw).symm⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, hpsi hw⟩
    rw [himage] at hy
    exact (hpsiInv hy).symm


/-- **Identity check on a natural-open chart domain**: for any regular spacetime pair data `R`,
any natural-open `U ⊆ R.regSet`, and `ψ = id`, the repaired metric-tensor clause holds with every
tolerance `ε ≥ 0`.  The forward overlap is the chart preimage of the natural-open set
`U ∩ C.U`, hence is open by `RegularPointChart.isOpen_preimage_phi_slice`; on it the chart
coordinate map is the identity by `C.left_inv`, so the metric-tensor difference vanishes
identically.  This is the general form of the identity witness of Black Box 1 (the case
`U = univ` is `isChartMetricTensorCloseAt_id_univ`). -/
theorem isChartMetricTensorCloseAt_id_self {n : ℕ} {P : MetricFlowPair.{u}}
    (R : RegularSpacetimePairData P n) (U : Set P.X.X) (hU : U ⊆ R.regSet)
    (hUopen : P.X.IsNaturalOpen U)
    (eps : ℝ) (heps : 0 ≤ eps) :
    IsChartMetricTensorCloseAt R R U id eps := by
  intro x hx
  have hxR : x ∈ R.regSet := hU hx
  refine ⟨hxR, x, rfl, hxR, ?_⟩
  dsimp only
  intro t ht
  let C := R.chartAt x hxR
  have hpsi : (fun p' : C.model.M => (C.phiInv (C.phi p' t)).1) = _root_.id := by
    funext p'
    rw [C.left_inv p' t ht.1]
    rfl
  have hV : C.forwardOverlap C U _root_.id t = {p : C.model.M | C.phi p t ∈ U ∩ C.U} := by
    ext p
    simp only [RegularPointChart.forwardOverlap, id_eq, Set.mem_inter_iff, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rw [hV]
    exact C.isOpen_preimage_phi_slice (hUopen.inter C.isNaturalOpen_U) ht.1
  · intro p _ r hr
    have hfun : (fun z : C.model.E =>
        (DifferentialGeometry.Geometry.pullbackMetricCoefficients (C.model.S.base.metric t)
          (fun z' : C.model.E => (fun p' : C.model.M =>
            (C.phiInv (C.phi p' t)).1) ((extChartAt C.model.I p).symm z')) z :
            C.model.E →L[ℝ] C.model.E →L[ℝ] ℝ)) =
        (fun z : C.model.E =>
          (DifferentialGeometry.Geometry.pullbackMetricCoefficients (C.model.S.base.metric t)
            (fun z' : C.model.E => (extChartAt C.model.I p).symm z') z :
            C.model.E →L[ℝ] C.model.E →L[ℝ] ℝ)) := by
      rw [hpsi]
      simp
    change CheegerGromovCompactness.mapDerivNorm r
      (fun z : C.model.E =>
        (DifferentialGeometry.Geometry.pullbackMetricCoefficients (C.model.S.base.metric t)
          (fun z' : C.model.E => (fun p' : C.model.M =>
            (C.phiInv (C.phi p' t)).1) ((extChartAt C.model.I p).symm z')) z :
            C.model.E →L[ℝ] C.model.E →L[ℝ] ℝ))
      (fun z : C.model.E =>
        DifferentialGeometry.Geometry.pullbackMetricCoefficients (C.model.S.base.metric t)
          (fun z' : C.model.E => (extChartAt C.model.I p).symm z') z)
      ((extChartAt C.model.I p) p) ≤ eps
    rw [hfun]
    rw [mapDerivNorm_self]
    exact heps

/-- **Identity check on a fully regular metric flow**: for any regular spacetime pair data `R`
with `R.regSet = univ`, the repaired metric-tensor clause holds for `ψ = id` with every tolerance
`ε ≥ 0`.  This is the `U = univ` case of `isChartMetricTensorCloseAt_id_self`. -/
theorem isChartMetricTensorCloseAt_id_univ {n : ℕ} {P : MetricFlowPair.{u}}
    (R : RegularSpacetimePairData P n) (hreg : R.regSet = univ)
    (eps : ℝ) (heps : 0 ≤ eps) :
    IsChartMetricTensorCloseAt R R univ id eps := by
  apply isChartMetricTensorCloseAt_id_self R univ
  · rw [hreg]
  · exact P.X.isNaturalOpen_univ
  · exact heps

/-- Heat-kernel $C^{[\varepsilon_i^{-1}]}$-closeness on the domain
$U^{(2)}_i := \{(x; y) \in U_i \times U_i : \mathfrak{t}(x) > \mathfrak{t}(y) - \varepsilon_i\}$
(Theorem 9.31(b), `Thm_smooth_convergence_b`, `synthflow31-arxiv-2.tex` lines 5440--5441):
$$\|(\psi^{(2)}_i)^* K^i - K^\infty\|_{C^{[\varepsilon_i^{-1}]}(U^{(2)}_i)} \le \varepsilon_i.$$
Defined as a separate predicate so that `HasExhaustionSmoothConvergence` (used in Black Box 1)
contains strictly the approved clauses Theorem 9.21(a) and (f) (`the project notes` item 1 / Q2). -/
def IsExhaustionHeatKernelCloseOnU2 {n : ℕ}
    {P_i P_lim : MetricFlowPair.{u}}
    (R_i : RegularSpacetimePairData P_i n)
    (R_lim : RegularSpacetimePairData P_lim n)
    (U_i : Set P_lim.X.X)
    (psi_i : P_lim.X.X → P_i.X.X)
    (eps_i : ℝ) : Prop :=
  ∀ (x y : P_lim.X.X),
    x ∈ U_i → y ∈ U_i → P_lim.X.tf y - eps_i < P_lim.X.tf x →
      |R_i.heatKernel (psi_i x) (psi_i y) - R_lim.heatKernel x y| ≤ eps_i ∧
      (∀ (hyR : y ∈ R_lim.regSet),
        let C_lim := R_lim.chartAt y hyR
        ∀ s ∈ C_lim.model.D.carrier, s - eps_i < P_lim.X.tf x →
          ∀ (q : C_lim.model.M) (r : ℕ), (r : ℝ) ≤ eps_i⁻¹ →
            let e := extChartAt C_lim.model.I q
            CheegerGromovCompactness.mapDerivNorm r
              (fun z : C_lim.model.E =>
                R_i.heatKernel (psi_i x) (psi_i (C_lim.phi (e.symm z) s)))
              (fun z : C_lim.model.E =>
                R_lim.heatKernel x (C_lim.phi (e.symm z) s))
              (e q) ≤ eps_i) ∧
      (∀ (hxR : x ∈ R_lim.regSet),
        let C_lim := R_lim.chartAt x hxR
        ∀ t ∈ C_lim.model.D.carrier, P_lim.X.tf y - eps_i < t →
          ∀ (p : C_lim.model.M) (r : ℕ), (r : ℝ) ≤ eps_i⁻¹ →
            let e := extChartAt C_lim.model.I p
            CheegerGromovCompactness.mapDerivNorm r
              (fun z : C_lim.model.E =>
                R_i.heatKernel (psi_i (C_lim.phi (e.symm z) t)) (psi_i y))
              (fun z : C_lim.model.E =>
                R_lim.heatKernel (C_lim.phi (e.symm z) t) y)
              (e p) ≤ eps_i)

/-- Global exhaustion smooth convergence on $\mathcal{R}^*$ encoding **strictly the approved
Black Box 1 clauses Theorem 9.21(a) and (f)** (`the project notes` item 1 / Q2; Bamler, Invent. Math.
233 (2023), Theorem 9.21(a) and (f), p. 1254; arXiv:2008.09298v2, Theorem 9.31(a) and (f),
`Thm_smooth_convergence`, lines 5430--5439 and 5449--5454):
under the standing Section 9.4 hypotheses `BamCompactSec9_4Hypotheses`, $\mathcal{R}^* \subseteq
\mathcal{R}^\infty$ and there exist an increasing sequence $U_1 \subseteq U_2 \subseteq \dots
\subseteq \mathcal{R}^*$ of open subsets with $\bigcup_{i=1}^\infty U_i = \mathcal{R}^*$, open
subsets $V_i \subseteq \mathcal{R}^i$, time-preserving smooth diffeomorphisms $\psi_i : U_i \to V_i$
(with inverse $\psi_i^{-1} : V_i \to U_i$), and a sequence $\varepsilon_i > 0$ with
$\varepsilon_i \to 0$ such that:
* **(a)** (`Thm_smooth_convergence_a`, lines 5434--5439):
  $\|\psi_i^* g^i - g^\infty\|_{C^{[\varepsilon_i^{-1}]}(U_i)} \le \varepsilon_i$,
  $\|\psi_i^* \partial^i_{\mathfrak{t}} -
  \partial^\infty_{\mathfrak{t}}\|_{C^{[\varepsilon_i^{-1}]}(U_i)} \le \varepsilon_i$, and
  $\|v^i \circ \psi_i - v^\infty\|_{C^{[\varepsilon_i^{-1}]}(U_i)} \le \varepsilon_i$
  (`IsChartSmoothCloseAt`);
* **(f)** (`Thm_smooth_convergence_f`, lines 5449--5454): for any $t_0 \in P_{\lim}.X.I$ and any
  sequence of conjugate heat flows $(\mu'_{i, t})_{t \in I^i, t < t_0} \xrightarrow{\mathfrak{C}, J}
  (\mu'_{\infty, t})_{t \in I^\infty, t < t_0}$ with densities $d\mu'_{i, t} = v'_i \, dg^i$ on
  $\mathcal{R}^i$ ($i \in \mathbb{N} \cup \{\infty\}$),
  $v'_i \circ \psi_i \xrightarrow{C^\infty_{\mathrm{loc}}} v'_\infty$ on $\mathcal{R}^*_{< t_0}$. -/
structure HasExhaustionSmoothConvergence {n : ℕ}
    {P : ℕ → MetricFlowPair.{u}} {P_lim : MetricFlowPair.{u}}
    (C : SeqPairCorrespondence P P_lim) (J : Set ℝ)
    (R_seq : ∀ i : ℕ, RegularSpacetimePairData (P i) n)
    (R_lim : RegularSpacetimePairData P_lim n) : Prop where
  /-- Standing hypotheses of Section 9.4 (`synthflow31-arxiv-2.tex` lines 5397--5411). -/
  sec9_4_hypotheses : BamCompactSec9_4Hypotheses n P P_lim C J R_seq R_lim
  /-- $\mathcal{R}^* \subseteq \mathcal{R}^\infty = P_{\lim}.X.\mathrm{regularPartOfDim}\,n$
  (line 5431). -/
  subset_regSet : smoothConvergenceSet C J R_seq R_lim ⊆ R_lim.regSet
  /-- Existence of the exhaustion $(U_i)$, open target sets $V_i = \psi_i(U_i) \subseteq
  \mathcal{R}^i$, time-preserving smooth diffeomorphisms $\psi_i : U_i \to V_i$, local inverses
  $\psi_i^{-1} : V_i \to U_i$, and $\varepsilon_i \to 0$ satisfying (a) and (f). -/
  exists_exhaustion :
    let R_star := smoothConvergenceSet C J R_seq R_lim
    ∃ (U : ℕ → Set P_lim.X.X)
      (psi : ∀ i : ℕ, P_lim.X.X → (P i).X.X)
      (psiInv : ∀ i : ℕ, (P i).X.X → P_lim.X.X)
      (eps : ℕ → ℝ),
      -- Exhaustion U_1 \subseteq U_2 \subseteq ... \subseteq R^* with \bigcup U_i = R^*
      Monotone U ∧
      (∀ i : ℕ, P_lim.X.IsNaturalOpen (U i)) ∧
      (⋃ i : ℕ, U i) = R_star ∧
      (∀ i : ℕ, U i ⊆ R_lim.regSet) ∧
      -- Tolerances eps_i > 0 tending to 0
      (∀ i : ℕ, 0 < eps i) ∧
      Tendsto eps atTop (𝓝 0) ∧
      -- Open subsets V_i = \psi_i(U_i) \subseteq R^i and time-preserving diffeomorphism properties
      (∀ i : ℕ, MapsTo (psi i) (U i) (R_seq i).regSet) ∧
      (∀ i : ℕ, (P i).X.IsNaturalOpen ((psi i) '' (U i))) ∧
      (∀ i : ℕ, ∀ x ∈ U i, psiInv i (psi i x) = x) ∧
      (∀ i : ℕ, ∀ y ∈ (psi i) '' (U i), psi i (psiInv i y) = y) ∧
      (∀ i : ℕ, ∀ W : Set P_lim.X.X, P_lim.X.IsNaturalOpen W →
        (P i).X.IsNaturalOpen ((psi i) '' (U i ∩ W))) ∧
      (∀ i : ℕ, ∀ W : Set (P i).X.X, (P i).X.IsNaturalOpen W →
        P_lim.X.IsNaturalOpen {x ∈ U i | psi i x ∈ W}) ∧
      (∀ (i : ℕ), ∀ x ∈ U i, (P i).X.tf (psi i x) = P_lim.X.tf x) ∧
      -- (a) Metric, time-vector-field, and density C^{[eps_i^{-1}]} closeness on U_i
      -- (lines 5434--5439)
      (∀ i : ℕ, IsChartSmoothCloseAt (R_seq i) R_lim (U i) (psi i) (psiInv i) (eps i)) ∧
      -- (f) Conjugate heat flow density C^\infty_{loc} convergence
      -- v'_i \circ \psi_i \to v'_\infty on R^* (lines 5449--5454)
      (∀ (t₀ : ℝ) (_ht₀ : t₀ ∈ P_lim.X.I)
        (μ'_seq : ∀ (i : ℕ) (t : ℝ), t ∈ (P i).X.I ∩ Iio t₀ →
          ProbabilityMeasure ((P i).X.Slice t))
        (μ'_lim : ∀ (t : ℝ), t ∈ P_lim.X.I ∩ Iio t₀ →
          ProbabilityMeasure (P_lim.X.Slice t))
        (v'_seq : ∀ i : ℕ, (P i).X.X → ℝ)
        (v'_lim : P_lim.X.X → ℝ),
        ConjHeatFlowConvergesOnCompactIntervalsWithin C.toSeqCorrespondence J
          (fun i => (P i).X.I ∩ Iio t₀) (P_lim.X.I ∩ Iio t₀) μ'_seq μ'_lim →
        (∀ i : ℕ, (R_seq i).HasConjHeatDensityOn ((P i).X.I ∩ Iio t₀)
          inter_subset_left (μ'_seq i) (v'_seq i)) →
        R_lim.HasConjHeatDensityOn (P_lim.X.I ∩ Iio t₀)
          inter_subset_left μ'_lim v'_lim →
        ∀ y ∈ R_star, P_lim.X.tf y < t₀ →
          (∀ᶠ i : ℕ in atTop, y ∈ U i) ∧
          Tendsto (fun i : ℕ => v'_seq i (psi i y)) atTop (𝓝 (v'_lim y)) ∧
          ∀ (hyR : y ∈ R_lim.regSet),
            let C_lim := R_lim.chartAt y hyR
            ∀ s ∈ C_lim.model.D.carrier, s < t₀ →
              ∀ q : C_lim.model.M,
                let e := extChartAt C_lim.model.I q
                CheegerGromovCompactness.MapCInfConvergenceOnCompacts
                  {z ∈ e.target | C_lim.phi (e.symm z) s ∈ R_star}
                  (fun i (z : C_lim.model.E) =>
                    v'_seq i (psi i (C_lim.phi (e.symm z) s)))
                  (fun z : C_lim.model.E =>
                    v'_lim (C_lim.phi (e.symm z) s)))

/-- Openness of $\mathcal{R}^* := \mathrm{smoothConvergenceSet}$ in the natural topology
$\mathcal{T}$ on $\mathcal{X}^\infty$ follows from the exhaustion of Theorem 9.31
(`Thm_smooth_convergence`, `synthflow31-arxiv-2.tex` lines 5431--5432), since
$\mathcal{R}^* = \bigcup_{i \in \mathbb{N}} U_i$ where each $U_i$ is open in
`P_lim.X.naturalTopology`. -/
theorem HasExhaustionSmoothConvergence.isNaturalOpen_smoothConvergenceSet {n : ℕ}
    {P : ℕ → MetricFlowPair.{u}} {P_lim : MetricFlowPair.{u}}
    {C : SeqPairCorrespondence P P_lim} {J : Set ℝ}
    {R_seq : ∀ i : ℕ, RegularSpacetimePairData (P i) n}
    {R_lim : RegularSpacetimePairData P_lim n}
    (h : HasExhaustionSmoothConvergence C J R_seq R_lim) :
    P_lim.X.IsNaturalOpen (smoothConvergenceSet C J R_seq R_lim) := by
  obtain ⟨U, _, _, _, _, hopen, hU_eq, _⟩ := h.exists_exhaustion
  rw [← hU_eq]
  exact P_lim.X.isNaturalOpen_iUnion hopen

/-- Deduction of the first sentence of Theorem 9.31 (`Thm_smooth_convergence`,
`synthflow31-arxiv-2.tex` lines 5431 and 6019) from the local regularity lemma
(Lemma 9.33, `Lem_smooth_conv_local`, lines 5466--5467): if around every smooth convergence point
$x_\infty \in \mathcal{R}^*$ (in the sense of Definition 9.30) there exists a natural-open product
neighborhood $U \subseteq \mathcal{R}^\infty$ with $x_\infty \in U \subseteq \mathcal{R}^*$, then
$\mathcal{R}^*$ is open in `P_lim.X.naturalTopology` and $\mathcal{R}^* \subseteq
\mathcal{R}^\infty$. -/
theorem isNaturalOpen_smoothConvergenceSet_of_local {n : ℕ}
    {P : ℕ → MetricFlowPair.{u}} {P_lim : MetricFlowPair.{u}}
    {C : SeqPairCorrespondence P P_lim} {J : Set ℝ}
    {R_seq : ∀ i : ℕ, RegularSpacetimePairData (P i) n}
    {R_lim : RegularSpacetimePairData P_lim n}
    (hloc : ∀ x_lim ∈ smoothConvergenceSet C J R_seq R_lim,
      ∃ U : Set P_lim.X.X,
        P_lim.X.IsNaturalOpen U ∧
        x_lim ∈ U ∧
        U ⊆ R_lim.regSet ∧
        U ⊆ smoothConvergenceSet C J R_seq R_lim) :
    P_lim.X.IsNaturalOpen (smoothConvergenceSet C J R_seq R_lim) ∧
    smoothConvergenceSet C J R_seq R_lim ⊆ R_lim.regSet := by
  refine ⟨?_, fun x hx => ?_⟩
  · have heq : smoothConvergenceSet C J R_seq R_lim =
        ⋃ (x : P_lim.X.X) (hx : x ∈ smoothConvergenceSet C J R_seq R_lim),
          (hloc x hx).choose := by
      ext y
      simp only [mem_iUnion]
      constructor
      · intro hy
        exact ⟨y, hy, (hloc y hy).choose_spec.2.1⟩
      · rintro ⟨x, hx, hyU⟩
        exact (hloc x hx).choose_spec.2.2.2 hyU
    rw [heq]
    exact P_lim.X.isNaturalOpen_iUnion fun x =>
      P_lim.X.isNaturalOpen_iUnion fun hx => (hloc x hx).choose_spec.1
  · obtain ⟨U, _, hxU, hUR, _⟩ := hloc x hx
    exact hUR hxU

/-! ### Nash entropy, `NoncollapsedMetricFlow`, and `StaticMetricFlow` -/

open Classical in
/-- The pointed Nash entropy $\mathcal{N}_x(\tau)$ of a point $x \in \mathcal{X}$ at backward scale
$\tau > 0$ (with $s := \mathfrak{t}(x) - \tau \in I'$), defined via the conjugate heat kernel
density $K(x; y) = (4\pi\tau)^{-n/2} e^{-f(y)}$ on the regular slice $\mathcal{R}_s$ as
$$\mathcal{N}_x(\tau) = \int_{\mathcal{R}_s} f \, d\nu_{x; s} - \frac{n}{2}$$
(Bamler, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Section 2.2, lines 610--612). -/
def RegularSpacetimeData.pointedNashEntropy {X : MetricFlow.{u}} {n : ℕ}
    (R : RegularSpacetimeData X n) (x : X.X) (τ : ℝ) : ℝ :=
  let s : ℝ := X.tf x - τ
  if hs : s ∈ X.I ∧ 0 < τ then
    (∫ y : X.Slice s,
      (-Real.log ((4 * Real.pi * τ) ^ ((n : ℝ) / 2) * R.heatKernel x y.1))
      ∂((X.nu x s hs.1 (by linarith [hs.2]) : Measure (X.Slice s)).restrict (R.regSlice s))) -
      (n : ℝ) / 2
  else 0

open Classical in
/-- The Nash entropy $\mathcal{N}_{(\mu_t)}(\tau)$ of a metric flow pair
$P = (\mathcal{X}, (\mu_t)_{t \in I'})$ relative to a base time $t_0$ at backward scale $\tau > 0$
(with $s := t_0 - \tau \in I'$), defined via the conjugate heat density
$v(y) = (4\pi\tau)^{-n/2} e^{-f(y)}$ on the regular slice $\mathcal{R}_s$ as
$$\mathcal{N}_{(\mu_t)}(\tau) = \int_{\mathcal{R}_s} f \, d\mu_s - \frac{n}{2}$$
(Bamler, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Section 2.3, lines 652--657). -/
def RegularSpacetimePairData.pairNashEntropy {P : MetricFlowPair.{u}} {n : ℕ}
    (R : RegularSpacetimePairData P n) (t₀ τ : ℝ) : ℝ :=
  let s : ℝ := t₀ - τ
  if hs : s ∈ P.X.I ∧ 0 < τ then
    (∫ y : P.X.Slice s,
      (-Real.log ((4 * Real.pi * τ) ^ ((n : ℝ) / 2) * R.conjHeatDensity y.1))
      ∂((P.mu s hs.1 : Measure (P.X.Slice s)).restrict (R.regSlice s))) - (n : ℝ) / 2
  else 0

/-- A metric flow $\mathcal{X}$ with $n$-dimensional regular spacetime data $R$ is
**non-collapsed** at scale $\tau_0 > 0$ with lower bound $-Y_0$ ($Y_0 \ge 0$) if
$\mathcal{N}_x(\tau_0) \ge -Y_0$ for all $x \in \mathcal{R}$ with $\mathfrak{t}(x) - \tau_0 \in I$
(Bamler, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Section 2.1 eq. (2.2) line 474 and Section 2.7
line 1046). -/
structure NoncollapsedMetricFlow (X : MetricFlow.{u}) (n : ℕ)
    (R : RegularSpacetimeData X n) (τ₀ Y₀ : ℝ) : Prop where
  /-- Scale $\tau_0 > 0$. -/
  tau_pos : 0 < τ₀
  /-- Entropy bound $Y_0 \ge 0$. -/
  Y_nonneg : 0 ≤ Y₀
  /-- Pointed Nash entropy lower bound $\mathcal{N}_x(\tau_0) \ge -Y_0$. -/
  entropy_ge : ∀ x ∈ R.regSet, X.tf x - τ₀ ∈ X.I →
    -Y₀ ≤ R.pointedNashEntropy x τ₀

/-- Pointed non-collapsing predicate $\mathcal{N}_{x_0}(\tau_0) \ge -Y_0$ at a specific point
$x_0 \in \mathcal{X}$ and scale $\tau_0 > 0$ (Bamler, arXiv:2009.03243v2, eq. (2.2), line 474). -/
structure NoncollapsedMetricFlowAt (X : MetricFlow.{u}) (n : ℕ)
    (R : RegularSpacetimeData X n) (x₀ : X.X) (τ₀ Y₀ : ℝ) : Prop where
  tau_pos : 0 < τ₀
  Y_nonneg : 0 ≤ Y₀
  time_mem : X.tf x₀ - τ₀ ∈ X.I
  entropy_ge : -Y₀ ≤ R.pointedNashEntropy x₀ τ₀

/-- Conjugate-heat-flow non-collapsing predicate $\mathcal{N}_{(\mu_t)}(\tau_0) \ge -Y_0$ for a
metric flow pair $P$ relative to base time $t_0$ at scale $\tau_0 > 0$
(Bamler, arXiv:2009.03243v2, eq. (2.13), line 656). -/
structure NoncollapsedMetricFlowPair (P : MetricFlowPair.{u}) (n : ℕ)
    (R : RegularSpacetimePairData P n) (t₀ τ₀ Y₀ : ℝ) : Prop where
  tau_pos : 0 < τ₀
  Y_nonneg : 0 ≤ Y₀
  time_mem : t₀ - τ₀ ∈ P.X.I
  entropy_ge : -Y₀ ≤ R.pairNashEntropy t₀ τ₀

/-- A **static metric flow** bundling a metric flow $\mathcal{X}$ together with its `StaticModel`
(Bamler, Invent. Math. 233 (2023), Definition 3.40, p. 1157; arXiv:2008.09298v2, Definition 3.55,
`eq_Def_static_model`, lines 1631--1642). -/
structure StaticMetricFlow where
  /-- The underlying metric flow $\mathcal{X}$. -/
  X : MetricFlow.{u}
  /-- The static model $(M, d, (\nu'_{x; \tau}))$ and identification map
  $\phi : \mathcal{X} \to M$. -/
  model : StaticModel X

theorem StaticMetricFlow.isStaticMetricFlow (S : StaticMetricFlow.{u}) :
    IsStaticMetricFlow S.X :=
  ⟨S.model⟩

/-! ### Concrete Static 0D Euclidean Model & Non-Vacuity (Degenerate $n = 0$ Case, `R* ≠ ∅`) -/

/-- The 0-dimensional Euclidean space
$\mathbb{R}^0 = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,0)$. -/
abbrev EuclideanZero : Type := EuclideanSpace ℝ (Fin 0)

local instance instMeasurableSpaceEuclideanZero : MeasurableSpace EuclideanZero :=
  borel EuclideanZero

local instance instBorelSpaceEuclideanZero : BorelSpace EuclideanZero :=
  ⟨rfl⟩

/-- The Riemannian volume measure on
$\mathbb{R}^0 = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,0)$
with respect to `euclideanMetric`. -/
abbrev euclideanZeroVolume : Measure EuclideanZero :=
  riemannianVolumeMeasure (I := 𝓡 0) (M := EuclideanZero)
    (euclideanMetric (E := EuclideanZero))

/-- The total Riemannian volume $c_0 := \mathrm{vol}(\mathbb{R}^0)$ of the 1-point space
$\mathbb{R}^0$. -/
def euclideanZeroTotalVol : ℝ :=
  (euclideanZeroVolume univ).toReal

theorem euclideanZeroVolume_univ_pos : 0 < euclideanZeroVolume univ := by
  have hopen : euclideanZeroVolume.IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 0) (M := EuclideanZero)
      (euclideanMetric (E := EuclideanZero))
  exact pos_iff_ne_zero.mpr (hopen.open_pos univ isOpen_univ ⟨0, mem_univ 0⟩)

theorem euclideanZeroVolume_univ_lt_top : euclideanZeroVolume univ < ⊤ := by
  have hfin : IsFiniteMeasureOnCompacts euclideanZeroVolume :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓡 0) (M := EuclideanZero)
      (euclideanMetric (E := EuclideanZero))
  exact hfin.lt_top_of_isCompact isCompact_univ

theorem euclideanZeroTotalVol_pos : 0 < euclideanZeroTotalVol :=
  ENNReal.toReal_pos euclideanZeroVolume_univ_pos.ne' euclideanZeroVolume_univ_lt_top.ne

@[simp]
theorem ofReal_euclideanZeroTotalVol :
    ENNReal.ofReal euclideanZeroTotalVol = euclideanZeroVolume univ :=
  ENNReal.ofReal_toReal euclideanZeroVolume_univ_lt_top.ne

/-- Every subset of $\mathbb{R}^0$ is either $\emptyset$ or $\mathrm{univ}$, and scaling
`euclideanZeroVolume` by density $c_0^{-1}$ gives the Dirac probability measure on
$\mathbb{R}^0$. -/
theorem euclideanZeroVolume_withDensity_inv (A : Set EuclideanZero) :
    (euclideanZeroVolume.withDensity (fun _ => ENNReal.ofReal euclideanZeroTotalVol⁻¹)) A =
      (Measure.dirac (0 : EuclideanZero)) A := by
  have hA : A = ∅ ∨ A = univ := by
    by_cases h0 : (0 : EuclideanZero) ∈ A
    · right
      exact eq_univ_of_forall fun p => by
        rw [Subsingleton.elim p 0]
        exact h0
    · left
      ext p
      simp only [mem_empty_iff_false, iff_false]
      intro hp
      rw [Subsingleton.elim p 0] at hp
      exact h0 hp
  rcases hA with rfl | rfl
  · simp
  · rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_const,
      ← ofReal_euclideanZeroTotalVol,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr euclideanZeroTotalVol_pos.le),
      inv_mul_cancel₀ euclideanZeroTotalVol_pos.ne', ENNReal.ofReal_one,
      Measure.dirac_apply' 0 MeasurableSet.univ, indicator_univ, Pi.one_apply]

/-- On $\mathbb{R}^0 = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,0)$, the Laplacian
`laplacianAt` of every function vanishes identically because the tangent space
$\mathrm{TangentSpace}\,(\mathcal{R}\,0)\,p = \mathbb{R}^0$ is $0$-dimensional (`Subsingleton`). -/
@[simp]
theorem laplacianAt_euclideanZero_eq_zero
    (G : MetricConnectionFamily (I := 𝓡 0) (M := EuclideanZero) ℝ)
    (t : ℝ) (f : EuclideanZero → ℝ) (p : EuclideanZero) :
    laplacianAt (I := 𝓡 0) G t f p = 0 := by
  unfold laplacianAt laplacian divergence
  have : Subsingleton (TangentSpace (𝓡 0) p) :=
    inferInstanceAs (Subsingleton EuclideanZero)
  have h0 : (G.connection t (gradientFun (I := 𝓡 0) (G.metric t) f) p).toLinearMap = 0 := by
    ext v
    exact Subsingleton.elim _ _
  rw [h0, map_zero]

/-- On $\mathbb{R}^0$, the Riemannian distance `riemannianEDistOf` between any two points is $0$. -/
@[simp]
theorem riemannianEDistOf_euclideanZero_eq_zero
    (g : SmoothRiemannianMetric (𝓡 0) EuclideanZero) (q₁ q₂ : EuclideanZero) :
    riemannianEDistOf (I := 𝓡 0) g q₁ q₂ = 0 := by
  rw [Subsingleton.elim q₁ q₂]
  exact riemannianEDistOf_self (I := 𝓡 0) g q₂

/-- The static 0D Euclidean metric flow pair over $\mathbb{R}$
($\mathcal{X} = \mathbb{R}^0 \times \mathbb{R}$). -/
abbrev staticEuclideanZeroFlowPair : MetricFlowPair.{0} :=
  pointMetricFlowPair univ

/-- Concrete `StaticModel` for `pointMetricFlow I` over any interval $I \subseteq \mathbb{R}$. -/
def pointStaticModel (I : Set ℝ) (hI : I.OrdConnected) :
    StaticModel (pointMetricFlow I) where
  M := EuclideanZero
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  nu' := fun _ _ => diracProba (0 : EuclideanZero)
  phi := fun _ => (0 : EuclideanZero)
  ordConnected_I := hI
  slice_isometry := fun t _ =>
    ⟨fun x₁ x₂ => by
      change edist (0 : EuclideanZero) 0 = edist x₁ x₂
      have : Subsingleton ((pointMetricFlow I).Slice t) := instSubsingletonPointSlice I t
      rw [Subsingleton.elim x₁ x₂, edist_self, edist_self],
      fun p => ⟨⟨⟨t, by assumption⟩, rfl⟩, Subsingleton.elim 0 p⟩⟩
  map_nu := fun s t hs _ _ _ =>
    Measure.ext fun A hA => by
      change ((diracProba (pointSliceElem I s hs) : Measure (PointSlice I s)).map
        (fun _ => (0 : EuclideanZero))) A =
        (diracProba (0 : EuclideanZero) : Measure EuclideanZero) A
      rw [Measure.map_apply measurable_const hA]
      by_cases h0 : (0 : EuclideanZero) ∈ A
      · have hpre : (fun _ : PointSlice I s => (0 : EuclideanZero)) ⁻¹' A = univ :=
          eq_univ_of_forall fun _ => h0
        have hA_univ : A = univ := eq_univ_of_forall fun p => by
          rw [Subsingleton.elim p 0]; exact h0
        rw [hpre, hA_univ, measure_univ, measure_univ]
      · have hpre : (fun _ : PointSlice I s => (0 : EuclideanZero)) ⁻¹' A = ∅ :=
          eq_empty_of_forall_notMem fun _ => h0
        have hA_empty : A = ∅ := eq_empty_of_forall_notMem fun p hp => h0 (by
          rwa [Subsingleton.elim p 0] at hp)
        rw [hpre, hA_empty, measure_empty, measure_empty]

/-- Concrete `StaticMetricFlow` witness over $\mathbb{R}$. -/
def staticEuclideanZeroStaticMetricFlow : StaticMetricFlow.{0} where
  X := pointMetricFlow univ
  model := pointStaticModel univ ordConnected_univ

/-- Point of `pointMetricFlow univ` at time $t \in \mathbb{R}$. -/
abbrev pointUnivPoint (t : ℝ) : (pointMetricFlow univ).X :=
  ⟨t, mem_univ t⟩

/-- Unique slice element of `(pointMetricFlow univ).Slice t` at time $t \in \mathbb{R}$. -/
abbrev pointUnivSlice (t : ℝ) : (pointMetricFlow univ).Slice t :=
  ⟨pointUnivPoint t, rfl⟩

/-- Any open set $O \subseteq \mathbb{R}$ induces a natural-open slab
$\{x \in \mathrm{pointMetricFlow}\,\mathrm{univ} \mid \mathfrak{t}(x) \in O\}$ in
`pointMetricFlow univ`. -/
theorem isNaturalOpen_pointMetricFlow_of_isOpen (O : Set ℝ) (hO : IsOpen O) :
    (pointMetricFlow univ).IsNaturalOpen
      {x : (pointMetricFlow univ).X | (pointMetricFlow univ).tf x ∈ O} := by
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO ((pointMetricFlow univ).tf x) hx
  have hδ2 : 0 < δ / 2 := half_pos hδ
  refine ⟨Real.sqrt (δ / 2), Real.sqrt_pos.mpr hδ2, fun r' hr' _ x' hx' => ?_⟩
  have hsub : r' ^ 2 ≤ δ / 2 := by
    calc r' ^ 2 ≤ (Real.sqrt (δ / 2)) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hr'.1, abs_of_pos (Real.sqrt_pos.mpr hδ2)]; exact hr'.2)
      _ = δ / 2 := Real.sq_sqrt hδ2.le
  have hIcc : (pointMetricFlow univ).tf x' ∈
      Icc ((pointMetricFlow univ).tf x - r' ^ 2) ((pointMetricFlow univ).tf x + r' ^ 2) := hx'.1
  have hdist : |(pointMetricFlow univ).tf x' - (pointMetricFlow univ).tf x| < δ :=
    abs_sub_lt_iff.mpr ⟨by linarith [hIcc.2], by linarith [hIcc.1]⟩
  exact hball hdist

/-- Every natural-open subset $U$ of `pointMetricFlow univ` corresponds to an open set
$\{t \in \mathbb{R} \mid \mathrm{pointUnivPoint}\,t \in U\} \subseteq \mathbb{R}$
(confirming Theorem 3.36 / arXiv line 1552 that the natural topology on $\mathbb{R}^0 \times
\mathbb{R}$ agrees with the standard topology on $\mathbb{R}$). -/
theorem isOpen_of_isNaturalOpen_pointMetricFlow
    (U : Set (pointMetricFlow univ).X)
    (hU : (pointMetricFlow univ).IsNaturalOpen U) :
    IsOpen {t : ℝ | pointUnivPoint t ∈ U} := by
  rw [Metric.isOpen_iff]
  intro t ht
  obtain ⟨r, hr, hball⟩ := hU (pointUnivPoint t) ht
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  refine ⟨r ^ 2, hr2, fun s hs => ?_⟩
  apply hball r ⟨hr, le_rfl⟩ (mem_univ (t - r ^ 2))
  have hIcc : s ∈ Icc (t - r ^ 2) (t + r ^ 2) := by
    have habs : |s - t| < r ^ 2 := hs
    rw [abs_sub_lt_iff] at habs
    exact ⟨by linarith [habs.2], by linarith [habs.1]⟩
  refine ⟨hIcc, mem_univ (t - r ^ 2), sub_le_self t hr2.le, hIcc.1, ?_⟩
  change wassersteinOne
    (diracProba (pointSliceElem univ (t - r ^ 2) (mem_univ (t - r ^ 2))))
    (diracProba (pointSliceElem univ (t - r ^ 2) (mem_univ (t - r ^ 2)))) < ENNReal.ofReal r
  rw [wassersteinOne_self]
  exact ENNReal.ofReal_pos.mpr hr

/-- On `pointMetricFlow I`, any heat flow $u$ over $I' \subseteq I$ is constant in time along the
unique spatial point: for any $s, t \in I'$, $u_s = u_t$. -/
theorem pointMetricFlow_isHeatFlow_const {I I' : Set ℝ}
    {u : ∀ t : ℝ, (pointMetricFlow I).Slice t → ℝ}
    (hu : (pointMetricFlow I).IsHeatFlow I' u)
    {s t : ℝ} (hs : s ∈ I') (ht : t ∈ I')
    (xs : (pointMetricFlow I).Slice s) (xt : (pointMetricFlow I).Slice t) :
    u s xs = u t xt := by
  have haux : ∀ (a b : ℝ) (ha : a ∈ I') (hb : b ∈ I'), a ≤ b →
      ∀ (xa : (pointMetricFlow I).Slice a) (xb : (pointMetricFlow I).Slice b),
        u b xb = u a xa := by
    intro a b ha hb hab xa xb
    rw [hu.integral_eq a b ha hb hab xb]
    have hconst : (fun y : (pointMetricFlow I).Slice a => u a y) = fun _ => u a xa := by
      ext y
      have : Subsingleton ((pointMetricFlow I).Slice a) := instSubsingletonPointSlice I a
      rw [Subsingleton.elim y xa]
    rw [hconst]
    change (∫ _ : PointSlice I a, u a xa
      ∂(diracProba (pointSliceElem I a (hu.subset ha)) : Measure (PointSlice I a))) = u a xa
    simp
  rcases le_total s t with hst | hts
  · exact (haux s t hs ht hst xs xt).symm
  · exact haux t s ht hs hts xt xs

/-- Auxiliary proof carrier for `staticEuclideanZeroRegularPointChart`. -/
def staticEuclideanZeroRegularPointChartAux (x₀ : (pointMetricFlow univ).X) :
    RegularPointChart (pointMetricFlow univ) 0 x₀ where
  model := euclideanSpaceTimeModel 0 RealTimeInterval.all
  subinterval_I := Subset.rfl
  isOpenIn_I := ⟨univ, isOpen_univ, (inter_univ univ).symm⟩
  regular_dense := by intro t _; simp
  phi := fun _ t => pointUnivPoint t
  phiInv := fun x => (0, (pointMetricFlow univ).tf x)
  U := univ
  U_eq := by
    ext x
    simp only [mem_univ, mem_ofPred_eq, true_iff]
    exact ⟨0, (pointMetricFlow univ).tf x, trivial, Subtype.ext rfl⟩
  p₀ := 0
  t₀ := (pointMetricFlow univ).tf x₀
  ht₀ := mem_univ _
  phi_base := Subtype.ext rfl
  isNaturalOpen_U := (pointMetricFlow univ).isNaturalOpen_univ
  left_inv := fun p _ _ => Prod.ext (Subsingleton.elim 0 p) rfl
  right_inv := fun _ _ => ⟨mem_univ _, Subtype.ext rfl⟩
  naturalOpen_time_image := fun O hO => by
    have heq :
        {x : (pointMetricFlow univ).X |
          x ∈ (univ : Set _) ∧ ((0 : EuclideanZero), (pointMetricFlow univ).tf x).2 ∈ O} =
        {x : (pointMetricFlow univ).X | (pointMetricFlow univ).tf x ∈ O} := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, true_and]
    rw [heq]
    exact isNaturalOpen_pointMetricFlow_of_isOpen O hO
  isOpen_preimage := fun W hW => by
    let O : Set ℝ := {t : ℝ | pointUnivPoint t ∈ W}
    have hO : IsOpen O := isOpen_of_isNaturalOpen_pointMetricFlow W hW
    refine ⟨univ ×ˢ O, isOpen_univ.prod hO, fun _ t _ => ?_⟩
    simp only [O, mem_prod, mem_univ, true_and, mem_ofPred_eq]
  time_preserving := fun _ _ _ => rfl
  local_isometry := fun t _ _ => by
    refine ⟨univ, isOpen_univ, mem_univ _, ?_, fun q₁ _ q₂ _ => ?_⟩
    · have himg :
          ((fun _ : EuclideanZero => pointUnivSlice t) '' univ) = univ := by
        ext y
        simp only [mem_image, mem_univ, true_and, iff_true]
        have : Subsingleton ((pointMetricFlow univ).Slice t) := instSubsingletonPointSlice univ t
        exact ⟨0, Subsingleton.elim _ y⟩
      rw [himg]
      exact isOpen_univ
    · rw [dist_self, ENNReal.ofReal_zero]
      exact (riemannianEDistOf_euclideanZero_eq_zero _ q₁ q₂).symm

/-- Concrete `RegularPointChart` for the static 0D Euclidean metric flow `pointMetricFlow univ` at
any point $x_0 \in \mathrm{pointMetricFlow}\,\mathrm{univ}$, satisfying conditions (1)--(3) of
Definition 9.11 (`Def_regular_pt`, `synthflow31-arxiv-2.tex` lines 4951--4963). -/
abbrev staticEuclideanZeroRegularPointChart (x₀ : (pointMetricFlow univ).X) :
    RegularPointChart (pointMetricFlow univ) 0 x₀ where
  model := euclideanSpaceTimeModel 0 RealTimeInterval.all
  subinterval_I := Subset.rfl
  isOpenIn_I := (staticEuclideanZeroRegularPointChartAux x₀).isOpenIn_I
  regular_dense := (staticEuclideanZeroRegularPointChartAux x₀).regular_dense
  phi := fun _ t => pointUnivPoint t
  phiInv := fun x => (0, (pointMetricFlow univ).tf x)
  U := univ
  U_eq := (staticEuclideanZeroRegularPointChartAux x₀).U_eq
  p₀ := 0
  t₀ := (pointMetricFlow univ).tf x₀
  ht₀ := mem_univ _
  phi_base := (staticEuclideanZeroRegularPointChartAux x₀).phi_base
  isNaturalOpen_U := (staticEuclideanZeroRegularPointChartAux x₀).isNaturalOpen_U
  left_inv := (staticEuclideanZeroRegularPointChartAux x₀).left_inv
  right_inv := (staticEuclideanZeroRegularPointChartAux x₀).right_inv
  naturalOpen_time_image := (staticEuclideanZeroRegularPointChartAux x₀).naturalOpen_time_image
  isOpen_preimage := (staticEuclideanZeroRegularPointChartAux x₀).isOpen_preimage
  time_preserving := fun _ _ _ => rfl
  local_isometry := (staticEuclideanZeroRegularPointChartAux x₀).local_isometry

/-- Every point of `pointMetricFlow univ` is a 0-dimensional regular point, so
`(pointMetricFlow univ).regularPartOfDim 0 = univ` and
`(pointMetricFlow univ).regularPart = univ`. -/
@[simp]
theorem pointMetricFlow_univ_regularPartOfDim_zero :
    (pointMetricFlow univ).regularPartOfDim 0 = univ :=
  eq_univ_of_forall fun x => ⟨staticEuclideanZeroRegularPointChart x⟩

@[simp]
theorem pointMetricFlow_univ_regularPart :
    (pointMetricFlow univ).regularPart = univ :=
  eq_univ_of_forall fun x => ⟨0, ⟨staticEuclideanZeroRegularPointChart x⟩⟩

@[simp]
theorem pointMetricFlow_univ_singularPart :
    (pointMetricFlow univ).singularPart = ∅ := by
  simp [MetricFlow.singularPart]

/-- On the 1-point slice `(pointMetricFlow univ).Slice t`, any two probability measures agree on
every subset. -/
theorem pointSlice_proba_measure_eq (t : ℝ)
    (μ₁ μ₂ : ProbabilityMeasure ((pointMetricFlow univ).Slice t))
    (A : Set ((pointMetricFlow univ).Slice t)) :
    (μ₁ : Measure ((pointMetricFlow univ).Slice t)) A =
      (μ₂ : Measure ((pointMetricFlow univ).Slice t)) A := by
  have : Subsingleton ((pointMetricFlow univ).Slice t) := instSubsingletonPointSlice univ t
  by_cases h : pointUnivSlice t ∈ A
  · have hA : A = univ := eq_univ_of_forall fun y => by
      rw [Subsingleton.elim y (pointUnivSlice t)]; exact h
    rw [hA, measure_univ, measure_univ]
  · have hA : A = ∅ := eq_empty_of_forall_notMem fun y hy => h (by
      rwa [Subsingleton.elim y (pointUnivSlice t)] at hy)
    rw [hA, measure_empty, measure_empty]

/-- Helper identity on `(pointMetricFlow univ).Slice t`: scaling any probability measure by
$c_0$ and then by $c_0^{-1}$ recovers any probability measure on that 1-point slice. -/
theorem pointSlice_proba_eq_withDensity_inv_totalVol (t : ℝ)
    (μ₁ μ₂ : ProbabilityMeasure ((pointMetricFlow univ).Slice t)) :
    (μ₁ : Measure ((pointMetricFlow univ).Slice t)) =
    (((μ₂ : Measure ((pointMetricFlow univ).Slice t)).withDensity
      (fun _ => ENNReal.ofReal euclideanZeroTotalVol)).withDensity
      (fun _ => ENNReal.ofReal euclideanZeroTotalVol⁻¹)) :=
  Measure.ext fun A hA => by
    rw [withDensity_apply _ hA, setLIntegral_const,
      withDensity_apply _ hA, setLIntegral_const, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr euclideanZeroTotalVol_pos.le),
      inv_mul_cancel₀ euclideanZeroTotalVol_pos.ne', ENNReal.ofReal_one, one_mul]
    exact pointSlice_proba_measure_eq t μ₁ μ₂ A

/-- Canonical probability measure on `(pointMetricFlow univ).Slice t`. -/
abbrev pointUnivProba (t : ℝ) : ProbabilityMeasure ((pointMetricFlow univ).Slice t) :=
  (pointMetricFlow univ).nu (pointUnivPoint t) t (mem_univ t) le_rfl

/-- Auxiliary proof carrier for `staticEuclideanZeroSpacetimeData`. -/
def staticEuclideanZeroSpacetimeDataAux :
    RegularSpacetimeData (pointMetricFlow univ) 0 where
  regSet := univ
  regSet_eq := pointMetricFlow_univ_regularPartOfDim_zero.symm
  chartAt := fun x₀ _ => staticEuclideanZeroRegularPointChart x₀
  chartAt_U_subset := fun _ _ => Subset.rfl
  sliceVolume := fun t _ =>
    (pointUnivProba t : Measure ((pointMetricFlow univ).Slice t)).withDensity
      (fun _ => ENNReal.ofReal euclideanZeroTotalVol)
  sliceVolume_chart := fun x₀ _ t _ A _ => by
    have : Subsingleton ((pointMetricFlow univ).Slice t) := instSubsingletonPointSlice univ t
    by_cases h0 : (0 : EuclideanZero) ∈ A
    · have hA : A = univ := eq_univ_of_forall fun p => by
        rw [Subsingleton.elim p 0]; exact h0
      have himg :
          (((staticEuclideanZeroRegularPointChart x₀).phiSlice t (mem_univ t)) '' A) = univ := by
        ext y
        simp only [mem_image, mem_univ, iff_true]
        exact ⟨0, h0, Subsingleton.elim _ y⟩
      rw [himg, hA, withDensity_apply _ MeasurableSet.univ, setLIntegral_const,
        measure_univ, mul_one]
      exact ofReal_euclideanZeroTotalVol
    · have hA : A = ∅ := by
        ext p
        simp only [mem_empty_iff_false, iff_false]
        intro hp
        rw [Subsingleton.elim p 0] at hp
        exact h0 hp
      subst hA
      simp
  rmNorm := fun _ => 0
  rmNorm_chart := fun _ _ p t _ => (euclideanSpaceTimeModel_rmNorm_zero 0 _ t p).symm
  ricNorm := fun _ => 0
  ricNorm_chart := fun _ _ p t _ => (euclideanSpaceTimeModel_ricNorm_zero 0 _ t p).symm
  scalarCurv := fun _ => 0
  scalarCurv_chart := fun _ _ p t _ => (euclideanSpaceTimeModel_scalar_zero 0 _ t p).symm
  survivesTo := fun _ _ => True
  timeFlow := fun _ s => pointUnivPoint s
  survivesTo_self := fun _ _ => ⟨trivial, Subtype.ext rfl⟩
  timeFlow_mem_and_tf := fun _ _ _ _ _ => ⟨mem_univ _, rfl⟩
  timeFlow_chart := fun _ _ _ _ _ _ _ => ⟨trivial, rfl⟩
  heatKernel := fun _ _ => euclideanZeroTotalVol⁻¹
  heatKernel_pos := fun _ _ _ _ => inv_pos.mpr euclideanZeroTotalVol_pos
  nu_compl_regSlice_zero := fun _ _ _ _ => by simp
  nu_restrict_eq_withDensity := fun x s hs hst => by
    have hreg : {y : (pointMetricFlow univ).Slice s | y.1 ∈ (univ : Set _)} = univ :=
      eq_univ_of_forall fun y => mem_univ y.1
    rw [hreg, Measure.restrict_univ, Measure.restrict_univ]
    exact pointSlice_proba_eq_withDensity_inv_totalVol s
      ((pointMetricFlow univ).nu x s hs hst.le) (pointUnivProba s)
  heatKernel_conj_heat_eq := fun _ _ _ s _ _ => by
    refine ⟨contMDiff_const, fun q => ?_⟩
    rw [laplacianAt_euclideanZero_eq_zero, euclideanSpaceTimeModel_scalar_zero,
      neg_zero, zero_mul, add_zero]
    exact hasDerivWithinAt_const s univ euclideanZeroTotalVol⁻¹
  heatKernel_forward_heat_eq := fun _ _ _ _ t _ _ => by
    refine ⟨contMDiff_const, fun p => ?_⟩
    rw [laplacianAt_euclideanZero_eq_zero]
    exact hasDerivWithinAt_const t univ euclideanZeroTotalVol⁻¹

/-- Concrete `RegularSpacetimeData` for `pointMetricFlow univ` (the static 0D Euclidean metric flow
over $\mathbb{R}$). -/
abbrev staticEuclideanZeroSpacetimeData :
    RegularSpacetimeData (pointMetricFlow univ) 0 where
  regSet := univ
  regSet_eq := staticEuclideanZeroSpacetimeDataAux.regSet_eq
  chartAt := fun x₀ _ => staticEuclideanZeroRegularPointChart x₀
  chartAt_U_subset := staticEuclideanZeroSpacetimeDataAux.chartAt_U_subset
  sliceVolume := fun t _ =>
    (pointUnivProba t : Measure ((pointMetricFlow univ).Slice t)).withDensity
      (fun _ => ENNReal.ofReal euclideanZeroTotalVol)
  sliceVolume_chart := staticEuclideanZeroSpacetimeDataAux.sliceVolume_chart
  rmNorm := fun _ => 0
  rmNorm_chart := staticEuclideanZeroSpacetimeDataAux.rmNorm_chart
  ricNorm := fun _ => 0
  ricNorm_chart := staticEuclideanZeroSpacetimeDataAux.ricNorm_chart
  scalarCurv := fun _ => 0
  scalarCurv_chart := staticEuclideanZeroSpacetimeDataAux.scalarCurv_chart
  survivesTo := fun _ _ => True
  timeFlow := fun _ s => pointUnivPoint s
  survivesTo_self := staticEuclideanZeroSpacetimeDataAux.survivesTo_self
  timeFlow_mem_and_tf := staticEuclideanZeroSpacetimeDataAux.timeFlow_mem_and_tf
  timeFlow_chart := staticEuclideanZeroSpacetimeDataAux.timeFlow_chart
  heatKernel := fun _ _ => euclideanZeroTotalVol⁻¹
  heatKernel_pos := staticEuclideanZeroSpacetimeDataAux.heatKernel_pos
  nu_compl_regSlice_zero := staticEuclideanZeroSpacetimeDataAux.nu_compl_regSlice_zero
  nu_restrict_eq_withDensity := staticEuclideanZeroSpacetimeDataAux.nu_restrict_eq_withDensity
  heatKernel_conj_heat_eq := staticEuclideanZeroSpacetimeDataAux.heatKernel_conj_heat_eq
  heatKernel_forward_heat_eq := staticEuclideanZeroSpacetimeDataAux.heatKernel_forward_heat_eq

/-- Concrete `RegularSpacetimePairData` for
`staticEuclideanZeroFlowPair = pointMetricFlowPair univ`. -/
abbrev staticEuclideanZeroSpacetimePairData :
    RegularSpacetimePairData staticEuclideanZeroFlowPair 0 where
  toRegularSpacetimeData := staticEuclideanZeroSpacetimeData
  conjHeatDensity := fun _ => euclideanZeroTotalVol⁻¹
  hasConjHeatDensity := by
    refine ⟨fun _ _ _ => inv_pos.mpr euclideanZeroTotalVol_pos,
      fun t ht _ => ?_,
      fun t ht => ?_,
      fun _ _ t _ => ⟨contMDiff_const, fun p => ?_⟩⟩
    · let μ₁ : ProbabilityMeasure ((pointMetricFlow univ).Slice t) :=
        staticEuclideanZeroFlowPair.mu t ht
      have hreg : staticEuclideanZeroSpacetimeData.regSlice t = univ :=
        eq_univ_of_forall fun y => mem_univ y.1
      change ((μ₁ : Measure ((pointMetricFlow univ).Slice t))
        (staticEuclideanZeroSpacetimeData.regSlice t)ᶜ) = 0
      rw [hreg, compl_univ, measure_empty]
    · let μ₁ : ProbabilityMeasure ((pointMetricFlow univ).Slice t) :=
        staticEuclideanZeroFlowPair.mu t ht
      have hreg : staticEuclideanZeroSpacetimeData.regSlice t = univ :=
        eq_univ_of_forall fun y => mem_univ y.1
      change ((μ₁ : Measure ((pointMetricFlow univ).Slice t)).restrict
          (staticEuclideanZeroSpacetimeData.regSlice t)) =
        ((staticEuclideanZeroSpacetimeData.sliceVolume t ht).restrict
          (staticEuclideanZeroSpacetimeData.regSlice t)).withDensity
          (fun _ => ENNReal.ofReal euclideanZeroTotalVol⁻¹)
      rw [hreg, Measure.restrict_univ, Measure.restrict_univ]
      exact pointSlice_proba_eq_withDensity_inv_totalVol t μ₁ (pointUnivProba t)
    · rw [laplacianAt_euclideanZero_eq_zero, euclideanSpaceTimeModel_scalar_zero,
        neg_zero, zero_mul, add_zero]
      exact hasDerivWithinAt_const t (univ ∩ univ) euclideanZeroTotalVol⁻¹

/-- `staticEuclideanZeroFlowPair` is a `NoncollapsedMetricFlow` at every scale $\tau_0 > 0$ with
$Y_0 = |\log c_0|$. -/
theorem staticEuclideanZero_noncollapsedMetricFlow {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    NoncollapsedMetricFlow (pointMetricFlow univ) 0
      staticEuclideanZeroSpacetimeData τ₀ |Real.log euclideanZeroTotalVol| where
  tau_pos := hτ₀
  Y_nonneg := abs_nonneg _
  entropy_ge := fun x _ _ => by
    unfold RegularSpacetimeData.pointedNashEntropy
    dsimp only
    have hcond : (pointMetricFlow univ).tf x - τ₀ ∈ (pointMetricFlow univ).I ∧ 0 < τ₀ :=
      ⟨mem_univ _, hτ₀⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hreg : staticEuclideanZeroSpacetimeData.regSlice ((pointMetricFlow univ).tf x - τ₀) =
        univ :=
      eq_univ_of_forall fun y => mem_univ y.1
    rw [hreg, Measure.restrict_univ]
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul, sub_zero]
    rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_smul, Real.log_inv, neg_neg]
    exact neg_abs_le (Real.log euclideanZeroTotalVol)

/-- Every point of `staticEuclideanZeroFlowPair` has an unscathed parabolic ball of radius $r = 1$
with ball volume $c_0 > 0$ and $|\mathrm{Rm}| = 0 \le 1$. -/
theorem staticEuclideanZero_isUnscathedParabolicBall_one (x : (pointMetricFlow univ).X) :
    staticEuclideanZeroSpacetimeData.IsUnscathedParabolicBall x 1 ∧
    (∀ y ∈ staticEuclideanZeroSpacetimeData.parabolicBall x 1,
      staticEuclideanZeroSpacetimeData.rmNorm y ≤ (1 : ℝ) ^ (-2 : ℤ)) ∧
    ENNReal.ofReal euclideanZeroTotalVol ≤
      staticEuclideanZeroSpacetimeData.ballVolume x 1 := by
  refine ⟨⟨zero_lt_one, by norm_num, by norm_num, mem_univ x,
    fun z _ => ⟨mem_univ z.1, fun _ _ => trivial⟩⟩,
    fun _ _ => by norm_num, ?_⟩
  unfold RegularSpacetimeData.ballVolume
  let t := (pointMetricFlow univ).tf x
  have hball_univ :
      (@Metric.ball ((pointMetricFlow univ).Slice t)
        ((pointMetricFlow univ).metric t).toPseudoMetricSpace ⟨x, rfl⟩ 1) = univ := by
    ext y
    simp only [Metric.mem_ball, mem_univ, iff_true]
    have : Subsingleton ((pointMetricFlow univ).Slice t) :=
      instSubsingletonPointSlice univ t
    rw [Subsingleton.elim y ⟨x, rfl⟩, dist_self]
    exact zero_lt_one
  rw [hball_univ]
  change ENNReal.ofReal euclideanZeroTotalVol ≤
    ((pointUnivProba t : Measure ((pointMetricFlow univ).Slice t)).withDensity
      (fun _ => ENNReal.ofReal euclideanZeroTotalVol)) univ
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_const, measure_univ, mul_one]

/-- Non-vacuity theorem (degenerate $n = 0$ static Euclidean case): under Definition 9.30
(`Def_smooth_convergence`, `synthflow31-arxiv-2.tex` lines 5413--5423), the smooth convergence set
$\mathcal{R}^*$ of the constant 0D Euclidean sequence $P_i = \mathrm{staticEuclideanZeroFlowPair}$
equals $\mathrm{univ}$. -/
theorem smoothConvergenceSet_staticEuclideanZero_eq_univ :
    smoothConvergenceSet (n := 0) (SeqPairCorrespondence.reflOver staticEuclideanZeroFlowPair) ∅
      (fun _ => staticEuclideanZeroSpacetimePairData)
      staticEuclideanZeroSpacetimePairData = univ := by
  ext x_lim
  simp only [mem_smoothConvergenceSet_iff, mem_univ, iff_true]
  obtain ⟨hunsc, hrm, hvol⟩ := staticEuclideanZero_isUnscathedParabolicBall_one x_lim
  refine ⟨1, fun _ => x_lim, zero_lt_one,
    pointConvergesWithin_pairReflOver staticEuclideanZeroFlowPair x_lim,
    Eventually.of_forall fun _ => ⟨mem_univ x_lim, hunsc, hrm⟩,
    ⟨euclideanZeroTotalVol, euclideanZeroTotalVol_pos, Eventually.of_forall fun _ => hvol⟩,
    fun hmax => False.elim ?_⟩
  have hle : staticEuclideanZeroFlowPair.X.tf x_lim + 1 ≤
      staticEuclideanZeroFlowPair.X.tf x_lim :=
    hmax.2 (mem_univ (staticEuclideanZeroFlowPair.X.tf x_lim + 1))
  linarith

/-- Non-vacuity theorem (degenerate $n = 0$ static Euclidean case): `smoothConvergenceSet`
($\mathcal{R}^*$) for the constant 0D static Euclidean sequence is nonempty. -/
theorem smoothConvergenceSet_staticEuclideanZero_nonempty :
    (smoothConvergenceSet (n := 0) (SeqPairCorrespondence.reflOver staticEuclideanZeroFlowPair) ∅
      (fun _ => staticEuclideanZeroSpacetimePairData)
      staticEuclideanZeroSpacetimePairData).Nonempty := by
  rw [smoothConvergenceSet_staticEuclideanZero_eq_univ]
  exact ⟨pointUnivPoint 0, mem_univ _⟩

/-- Non-vacuity theorem (degenerate $n = 0$ static Euclidean case): `smoothConvergenceSet`
($\mathcal{R}^*$) for the constant 0D static Euclidean sequence is open in the natural topology and
contained in `regSet`. -/
theorem isNaturalOpen_smoothConvergenceSet_staticEuclideanZero :
    staticEuclideanZeroFlowPair.X.IsNaturalOpen
      (smoothConvergenceSet (n := 0) (SeqPairCorrespondence.reflOver staticEuclideanZeroFlowPair) ∅
        (fun _ => staticEuclideanZeroSpacetimePairData)
        staticEuclideanZeroSpacetimePairData) ∧
    smoothConvergenceSet (n := 0) (SeqPairCorrespondence.reflOver staticEuclideanZeroFlowPair) ∅
      (fun _ => staticEuclideanZeroSpacetimePairData)
      staticEuclideanZeroSpacetimePairData ⊆
      staticEuclideanZeroSpacetimePairData.regSet := by
  rw [smoothConvergenceSet_staticEuclideanZero_eq_univ]
  exact ⟨staticEuclideanZeroFlowPair.X.isNaturalOpen_univ, fun _ _ => mem_univ _⟩

/-- Sanity witness: the stationary flat unit circle `AddCircle (1 : ℝ)` is a smooth Ricci flow
solution on every `RealTimeInterval D`. -/
theorem isSolutionOn_const_flatCircle (D : RealTimeInterval) :
    IsSolutionOn (SolutionOn.const (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric D) := by
  apply isSolutionOn_const_of_ricciTensor_eq_zero
  intro x v w
  rw [ricciTensor_apply]
  have hz : ricciEndo AddCircle.flatMetric x v w = 0 := by
    apply LinearMap.ext
    intro z
    have : CovariantDerivative.ContMDiffCovariantDerivative
        (leviCivitaConnection (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric) ∞ :=
      DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative
        (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric
    exact riemannOp_eq_zero_of_finrank_le_one (leviCivitaConnection AddCircle.flatMetric)
      (by simp) x z v w
  rw [hz, map_zero]

/-! ### $1$-Dimensional Static Flat Circle `RiemannianSpaceTimeModel` ($n = 1$) -/

/-- The 1-dimensional flat unit circle $S^1 = \mathbb{R} / \mathbb{Z} = \mathrm{AddCircle}\,(1 :
\mathbb{R})$. -/
abbrev FlatCircle : Type := AddCircle (1 : ℝ)

/-- On any smooth manifold with a `MetricConnectionFamily`, the spatial Laplacian `laplacianAt`
of any constant function vanishes identically. -/
@[simp]
theorem laplacianAt_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (t : ℝ) (c : ℝ) (p : M) :
    laplacianAt (I := I) G t (fun _ : M => c) p = 0 :=
  laplacian_const (I := I) (G.connection t) (G.metric t) c p

/-- On the 1-dimensional flat circle `FlatCircle`, the Riemann curvature operator `riemannOp` of
`AddCircle.flatMetric` vanishes identically because $\dim_{\mathbb{R}} \mathbb{R} = 1 \le 1$. -/
@[simp]
theorem flatCircle_riemannOp_zero (p : FlatCircle) (u v w : TangentSpace 𝓘(ℝ, ℝ) p) :
    riemannOp (leviCivitaConnection (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric) p u v w = 0 := by
  have : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric) ∞ :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative
      (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric
  exact riemannOp_eq_zero_of_finrank_le_one (leviCivitaConnection AddCircle.flatMetric)
    (by simp) p u v w

@[simp]
theorem flatCircle_metricRm04StandardAt_zero (p : FlatCircle)
    (x y z w : TangentSpace 𝓘(ℝ, ℝ) p) :
    metricRm04StandardAt (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric p x y z w = 0 := by
  rw [DifferentialGeometry.eq_inner_riem (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric p x y z w,
    flatCircle_riemannOp_zero, map_zero]

@[simp]
theorem flatCircle_metricRm04At_zero (p : FlatCircle) :
    metricRm04At (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric p = 0 := by
  ext v
  have hv : v = vec4 (I := 𝓘(ℝ, ℝ)) (v 0) (v 1) (v 2) (v 3) := by
    ext i; fin_cases i <;> rfl
  rw [hv]
  exact flatCircle_metricRm04StandardAt_zero p (v 0) (v 1) (v 2) (v 3)

@[simp]
theorem flatCircle_ricciTensor_zero (p : FlatCircle) (v w : TangentSpace 𝓘(ℝ, ℝ) p) :
    ricciTensor (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric p v w = 0 := by
  have hz : ricciEndo (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric p v w = 0 := by
    apply LinearMap.ext
    intro z
    exact flatCircle_riemannOp_zero p z v w
  rw [ricciTensor_apply, hz, map_zero]

@[simp]
theorem flatCircle_metricScalarAt_zero (p : FlatCircle) :
    metricScalarAt (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric p = 0 :=
  metricScalarAt_eq_zero_of_metricRm04At_eq_zero (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric p
    (flatCircle_metricRm04At_zero p)

/-- The 1-dimensional static flat circle Ricci flow spacetime model
$(\mathrm{AddCircle}\,(1 : \mathbb{R}) \times D.\mathrm{carrier}, \mathfrak{t},
\partial_{\mathfrak{t}}, g_{\mathrm{flat}})$. -/
abbrev flatCircleSpaceTimeModel (D : RealTimeInterval) :
    RiemannianSpaceTimeModel.{0} 1 where
  E := ℝ
  finrank_E := Module.finrank_self ℝ
  M := FlatCircle
  D := D
  S := SolutionOn.const (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric D
  isSolution := isSolutionOn_const_flatCircle D

@[simp]
theorem flatCircleSpaceTimeModel_rm04_zero (D : RealTimeInterval) (t : ℝ) (p : FlatCircle) :
    metricRm04At (I := 𝓘(ℝ, ℝ)) ((flatCircleSpaceTimeModel D).S.base.metric t) p = 0 :=
  flatCircle_metricRm04At_zero p

@[simp]
theorem flatCircleSpaceTimeModel_ricci_zero (D : RealTimeInterval) (t : ℝ) (p : FlatCircle)
    (v w : TangentSpace 𝓘(ℝ, ℝ) p) :
    ricciTensor (I := 𝓘(ℝ, ℝ)) ((flatCircleSpaceTimeModel D).S.base.metric t) p v w = 0 :=
  flatCircle_ricciTensor_zero p v w

@[simp]
theorem flatCircleSpaceTimeModel_scalar_zero (D : RealTimeInterval) (t : ℝ) (p : FlatCircle) :
    (flatCircleSpaceTimeModel D).S.scalar t p = 0 :=
  flatCircle_metricScalarAt_zero p

@[simp]
theorem flatCircleSpaceTimeModel_rmNorm_zero (D : RealTimeInterval) (t : ℝ) (p : FlatCircle) :
    riemannianRmNorm (I := 𝓘(ℝ, ℝ)) ((flatCircleSpaceTimeModel D).S.base.metric t) p = 0 := by
  unfold riemannianRmNorm
  rw [flatCircleSpaceTimeModel_rm04_zero]
  have hz : Tensor0SBundle.normSq0S (I := 𝓘(ℝ, ℝ))
      ((flatCircleSpaceTimeModel D).S.base.metric t) p 4 0 = 0 :=
    (Tensor0SBundle.normSq0S_eq_zero_iff _ _ _ _).mpr rfl
  rw [hz, Real.sqrt_zero]

@[simp]
theorem flatCircleSpaceTimeModel_ricNorm_zero (D : RealTimeInterval) (t : ℝ) (p : FlatCircle) :
    riemannianRicNorm (I := 𝓘(ℝ, ℝ)) ((flatCircleSpaceTimeModel D).S.base.metric t) p = 0 := by
  unfold riemannianRicNorm
  have hric0 : metricRicciAt (I := 𝓘(ℝ, ℝ))
      ((flatCircleSpaceTimeModel D).S.base.metric t) p = 0 := by
    ext v
    have hv : v = vec2 (I := 𝓘(ℝ, ℝ)) (v 0) (v 1) := by
      ext i; fin_cases i <;> rfl
    rw [hv, metricRicciAt_apply_eq_ricciTensor]
    exact flatCircleSpaceTimeModel_ricci_zero D t p (v 0) (v 1)
  rw [hric0]
  have hz : Tensor0SBundle.normSq0S (I := 𝓘(ℝ, ℝ))
      ((flatCircleSpaceTimeModel D).S.base.metric t) p 2 0 = 0 :=
    (Tensor0SBundle.normSq0S_eq_zero_iff _ _ _ _).mpr rfl
  rw [hz, Real.sqrt_zero]

namespace MetricFlowPair

/-- Parabolic rescaling with the moving left endpoint removed.  For a pair whose rescaled
interval is the displayed half-open `Ico (-(λ² T)) 0`, this is its open interior
`Ioo (-(λ² T)) 0`; it is the open-rescaling sequence used for the tangent-limit statement of
Theorem 2.37.  Removing the moving left endpoint does not change any compact-time-interval
convergence statement, because every compact interval occurring in
`FConvergesOnCompactIntervalsWithin` is bounded away from that endpoint as the endpoint tends to
`-∞`. -/
noncomputable def parabolicRescaleOpen (P : MetricFlowPair.{u})
    (lam : ℝ) (hlam : 0 < lam) (t₀ : ℝ) : MetricFlowPair.{u} :=
  let P' := P.parabolicRescale lam hlam t₀
  P'.restrict (Ioo (-(lam ^ 2 * t₀)) 0 ∩ P'.X.I)
    (fun _ ht => P'.subset_I ht.2)
    (by
      rw [Set.sdiff_eq_empty.mpr]
      · exact MeasurableSet.empty
      · intro t ht
        exact ⟨ht, ht.2⟩)

/-- The open rescaled interval is exactly the interior of the displayed half-open interval when
`P.X.I = Ico 0 T`. -/
theorem parabolicRescaleOpen_XI
    (P : MetricFlowPair.{u}) {T lam : ℝ} (hlam : 0 < lam)
    (hI : P.X.I = Ico 0 T) :
    (P.parabolicRescaleOpen lam hlam T).X.I = Ioo (-(lam ^ 2 * T)) 0 := by
  unfold parabolicRescaleOpen
  let P' := P.parabolicRescale lam hlam T
  have hI' : P'.X.I = Ico (-(lam ^ 2 * T)) 0 := by
    ext t'
    change t' ∈ (P.X.parabolicRescale lam hlam T).I ↔
      t' ∈ Ico (-(lam ^ 2 * T)) 0
    rw [P.X.mem_parabolicRescale_I_iff hlam T t', hI, mem_Ico, mem_Ico]
    have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : 0 ≤ (t' / lam ^ 2 + T) * lam ^ 2 :=
        mul_nonneg h1 (sq_nonneg lam)
      have h2' : (t' / lam ^ 2 + T) * lam ^ 2 < T * lam ^ 2 :=
        mul_lt_mul_of_pos_right h2 hlam2_pos
      have heq : (t' / lam ^ 2 + T) * lam ^ 2 = t' + lam ^ 2 * T := by
        field_simp
      rw [heq] at h1' h2'
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      constructor
      · have hdiv : -T ≤ t' / lam ^ 2 := by
          rw [le_div_iff₀ hlam2_pos]
          nlinarith
        linarith
      · have hlt : t' / lam ^ 2 < 0 := div_neg_of_neg_of_pos h2 hlam2_pos
        linarith
  change (Ioo (-(lam ^ 2 * T)) 0 ∩ P'.X.I) ∩ P'.X.I = Ioo (-(lam ^ 2 * T)) 0
  rw [hI']
  ext t
  simp only [mem_inter_iff, mem_Ioo, mem_Ico]
  constructor
  · intro h
    exact h.1.1
  · intro h
    exact ⟨⟨h, ⟨le_of_lt h.1, h.2⟩⟩, ⟨le_of_lt h.1, h.2⟩⟩

/-- The open rescaled interval has no minimum (it is left-open), so it is safe for
`IsGeneralNoncollapsedSmoothFLimit.leftOpen_seq`. -/
theorem parabolicRescaleOpen_isLeftOpenInterval
    (P : MetricFlowPair.{u}) {T lam : ℝ} (hlam : 0 < lam)
    (hI : P.X.I = Ico 0 T) :
    IsLeftOpenInterval (P.parabolicRescaleOpen lam hlam T).X.I := by
  rw [parabolicRescaleOpen_XI P hlam hI]
  by_cases hT : 0 < lam ^ 2 * T
  · refine ⟨ordConnected_Ioo, fun t ht => ?_⟩
    rw [mem_Ioo] at ht
    refine ⟨(-(lam ^ 2 * T) + t) / 2, ?_, ?_⟩
    · rw [mem_Ioo]
      constructor
      · ring_nf
        linarith [ht.1]
      · ring_nf
        linarith [ht.2]
    · ring_nf
      linarith [ht.1]
  · have hle : 0 ≤ -(lam ^ 2 * T) := by nlinarith [sq_nonneg lam, hT]
    rw [Ioo_eq_empty_of_le hle]
    exact ⟨ordConnected_empty, fun t ht => by simp at ht⟩

end MetricFlowPair

end DifferentialGeometry.RicciFlow

end
