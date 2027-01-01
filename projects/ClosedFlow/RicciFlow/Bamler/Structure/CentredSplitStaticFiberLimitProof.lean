/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredSplitStaticLimitProof
import RicciFlow.Bamler.Structure.ClosedPastThreeSplitRegularityNoExtension
import RicciFlow.Geometry.ModelChangeTransport
import RicciFlow.Pseudolocality.Theorems.Closed

/-! # The fiber-limit child of E2″ over a past limit and a forward extension

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7150, up to and excluding the blow-down).

`CentredSplitStaticFiberLimitStatement` is closed here over two named children, with
Perelman's pseudolocality (TeX line 7147) applied to the rows in the proof:

* `CentredSplitStaticPastFiberLimitStatement` (TeX lines 7101–7146): the fiber limit with
  the convergence of the metrics only on the past half `[-η, 0]` of the time window, together
  with almost-Euclidean initial geometry of the row balls about the chart images at every
  scale (the component of the limit is the constant flow on `ℝ⁴`, line 7146);
* `CentredForwardStaticExtensionStatement` (the analytic half of line 7147): past smooth
  convergence of the pulled-back metrics plus pseudolocality-type curvature bounds
  `|Rm| ≤ a/t + b` at the chart images give smooth convergence on a forward window `[0, η]`.

The bridge is proved: `ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry` reads
a row in the model `ℝ⁴`, shifts time to the centre, and applies `closed_pseudolocality` at
each chart image, at the centre of its own ball, with radius `(e b)⁻¹` and duration
`ε = e b`, so that `(εr)² = 1` and `1/(er)² = b²`.

* `centredSplitStaticFiberLimit_of_children`: the fiber-limit child over the two children;
* `centredSplitStaticLimit_of_three_children`: E2″ over the two children and the blow-down.

Induction staging: only `WorkingAssumptionStatement E 2` appears, as in E2″; no all-`Δ`,
`hCharts`, Prop 17.3 or Cor 17.2 input is used, and no continuity of kernels in the past.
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
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The past fiber limit -/

/-- **E2″ without the entropy fields, with past metric convergence.** The fields of
`CentredSplitStaticFiberLimit`, except that the metrics converge on the past half `[-η, 0]`
of the time window only, together with `initial_geometry`: at every scale `r` and defect
`δ`, the time-`sᵢ` row balls about the chart images of a compact set are eventually
`δ`-almost Euclidean with scalar curvature at least `-1/r²` (the hypothesis of Perelman's
pseudolocality, read in the model `ℝ⁴`). -/
structure CentredSplitStaticPastFiberLimit (k : ℕ) (X : ℕ → ClosedUnitRicciSource.{u} E)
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
  /-- Smooth convergence on the past half of the time window, uniformly in time. -/
  metric_converges_past : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit,
    ∀ K ⊆ c.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X (subsequence i)).data.S.base.metric
          (s (subsequence i)) (chart i) c)
        (limitMetricCoord metric c)
  /-- Almost-Euclidean initial geometry of the row balls about the chart images, at every
  scale and defect, eventually and uniformly on compact sets. -/
  initial_geometry : ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, 0 < r → ∀ K : Set Limit, IsCompact K →
    ∀ᶠ i in atTop, ∀ x ∈ K,
      RicciFlow.Pseudolocality.InitialGeometry
        (modelChangedMetric ((X (subsequence i)).data.S.base.metric (s (subsequence i))))
        (chart i x : ModelChanged E (X (subsequence i)).data.M) r δ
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

attribute [instance] CentredSplitStaticPastFiberLimit.topology
  CentredSplitStaticPastFiberLimit.charts CentredSplitStaticPastFiberLimit.smooth
  CentredSplitStaticPastFiberLimit.t2 CentredSplitStaticPastFiberLimit.sigmaCompact

/-- **Child 1: the past fiber limit** (`Lem_improve_rrm_10`, TeX lines 7101–7146). Same
hypotheses as `CentredSplitStaticFiberLimitStatement`.

*Why true.* `𝔽`-convergence of the rows pointed at a time after the centres (lines
7102–7106, Thm 7.6 in the paper's numbering of `Sec_basic_limits`), smooth on `ℛ`
(`Cor_RRstar_RR`); the Claim (lines 7111–7119) gives a regular limit `x∞` of the centres
with an unscathed two-sided neighbourhood; change of base point (line 7123); the splitting
maps converge smoothly on `ℛ` (lines 7128–7129, `Lem_conv_P_star`); `Thm_limit_from_strong_
splitting` with `Prop_eps_reg_codim_2` splits off `ℝ²` and `Thm_limit_from_static`
(conclusion (1), valid at `Δ = 2`) gives `Ric ≡ 0`, hence `Rm ≡ 0`, on the past part
(lines 7130–7135). The implicit function theorem lifts fiber points of the limit to fiber
points of the rows (lines 7137–7140), so the floor `r_Rm ≥ 1/2` and completeness pass to
the fiber component. The past component through `x∞` is a constant flow on `ℝ⁴/Γ`, and by
`HKThmNLC` it is `ℝ⁴` (lines 7141–7146). `Limit` is that component at the centre time, with
the charts of the smooth convergence: the metrics converge on `[-η, 0]`, and since the
chart images are pointed Cheeger–Gromov close to balls in `ℝ⁴` at every scale, the row
balls about them are eventually almost Euclidean with almost nonnegative scalar curvature.
No forward-in-time statement is claimed. -/
def CentredSplitStaticPastFiberLimitStatement (E : Type uE) [NormedAddCommGroup E]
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
    Nonempty (CentredSplitStaticPastFiberLimit 2 X
      (fun i => splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))
      p (fun i => (z i).time))

/-! ## The forward extension -/

/-- **Child 2: forward static extension** (the analytic half of TeX line 7147). Rows `X i`
regular on `[sᵢ - 1, sᵢ + 1]`, maps `chart i` of a smooth four-manifold, smooth on open
domains exhausting it, with smooth convergence of the pulled-back metrics on the past half
`[-η, 0]` of the window to a static metric, and with the pseudolocality bounds
`|Rm|(chart i x, sᵢ + t) ≤ a/t + b` for `t ∈ (0, 1]` (every `a > 0`, `b ∈ (0, 1]`,
eventually and uniformly on compact sets), converge smoothly on a forward window `[0, η]`.

*Why true.* Pull back the rows by `chart i` near a compact set: by the past convergence at
`σ = 0` the charts are local diffeomorphisms there, so the pullbacks are local Ricci flows
`hᵢ` on a fixed neighbourhood `U`, `C^∞`-close to the limit metric at `t = 0`, with
`|Rm(hᵢ)| ≤ a/t + b` on `U × (0, 1]`. Hamilton–Perelman distance distortion keeps small
`hᵢ(t)`-balls inside `U` for short time; B.-L. Chen's local curvature estimate (Strong
uniqueness of the Ricci flow, JDG 82 (2009)) bounds `|Rm(hᵢ)|` uniformly on a smaller
set up to `t = 0`; Shi's local derivative estimates with initial data then give uniform
`C^m` bounds on `[0, η]`. Every subsequence has a further one converging to a smooth Ricci
flow `h∞` with `h∞(0)` the limit metric and `|Rm(h∞)| ≤ a/t + b` for all `a, b > 0`, so
`h∞` is flat, hence static; the limit is unique, so the whole sequence converges. This is
the step of line 7147 after pseudolocality itself, which is applied in
`ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry`. -/
def CentredForwardStaticExtensionStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (s : ℕ → ℝ) (Limit : Type u)
    [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Limit]
    [IsManifold (𝓡 4) ∞ Limit] [T2Space Limit] [SigmaCompactSpace Limit]
    (metric : SmoothRiemannianMetric (𝓡 4) Limit) (domain : ℕ → Set Limit)
    (chart : ∀ i, Limit → (X i).data.M),
  (∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular) →
  (∀ i, IsOpen (domain i)) →
  (∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i) →
  (∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (chart i) (domain i)) →
  (∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)) →
  (∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ K : Set Limit, IsCompact K →
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
      RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric (s i + t)) (chart i x) ≤
        a / t + b) →
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc 0 η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)

/-! ## Pseudolocality on the rows -/

/-- The centred two-sided window `[s - 2, s + 2]` lies in the regular window of E2″. -/
theorem centred_window_subset {R : Set ℝ} {s δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 100)
    (h : Icc (splittingStart s δ 1) (s + 100) ⊆ R) : Icc (s - 2) (s + 2) ⊆ R := by
  have h100 : (100 : ℝ) ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    have : (100 : ℝ)⁻¹ = 1 / 100 := by norm_num
    linarith
  intro t ht
  refine h ⟨?_, by linarith [ht.2]⟩
  simp only [splittingStart, one_pow, mul_one]
  linarith [ht.1]

/-- **Perelman's pseudolocality on the rows** (TeX line 7147, `closed_pseudolocality`). For
`a > 0` and `b ∈ (0, 1]` there are a defect `δ > 0` and a radius `r > 0` such that on every
closed unit row regular on `[s - 2, s + 2]`, at every point `y` whose time-`s` ball of
radius `r` is `δ`-almost Euclidean with scalar curvature `≥ -1/r²` (read in the model `ℝ⁴`),
`|Rm|(y, s + t) ≤ a/t + b` for `t ∈ (0, 1]`. -/
theorem ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry
    (hdim : Module.finrank ℝ E = 4) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℝ, 0 < r ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (s : ℝ),
      Icc (s - 2) (s + 2) ⊆ X.domain.regular → ∀ y : X.data.M,
      RicciFlow.Pseudolocality.InitialGeometry (modelChangedMetric (X.data.S.base.metric s))
        (y : ModelChanged E X.data.M) r δ →
      ∀ t ∈ Ioc (0 : ℝ) 1,
        RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric (s + t)) y ≤ a / t + b := by
  obtain ⟨δ, e, hδ, -, he, -, hP⟩ :=
    RicciFlow.Pseudolocality.closed_pseudolocality.{u} (Module.finrank ℝ E) (by omega) a ha
  have heb : 0 < e * b := mul_pos he hb
  have hεr : e * b * (e * b)⁻¹ = 1 := mul_inv_cancel₀ heb.ne'
  refine ⟨δ, hδ, (e * b)⁻¹, inv_pos.mpr heb, fun X s hwin y hinit t ht => ?_⟩
  have hS' := isSolutionOn_timeShift X.data.isSolution s
  have hflowE : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (fun σ => X.data.S.base.metric (σ + s)) (Ioo (-2) 2) :=
    isRicciFlowOn_of_isOpen_subset_regular hS' isOpen_Ioo
      (fun σ hσ => hwin ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
  have hflowR : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (fun σ => modelChangedMetric (X.data.S.base.metric (σ + s))) (Icc (-1) 1) :=
    isRicciFlowOn_modelChanged (by norm_num)
      (hflowE.mono (Icc_subset_Ioo (by norm_num) (by norm_num)))
  have hinit' : RicciFlow.Pseudolocality.InitialGeometry
      ((fun σ => modelChangedMetric (X.data.S.base.metric (σ + s))) 0)
      (y : ModelChanged E X.data.M) (e * b)⁻¹ δ := by
    simpa only [zero_add] using hinit
  have hEst := hP (ModelChanged E X.data.M)
    (fun σ => modelChangedMetric (X.data.S.base.metric (σ + s))) y (e * b)⁻¹ (e * b)
    (inv_pos.mpr heb) heb (mul_le_of_le_one_right he.le hb1)
    (by rw [hεr, one_pow]; exact hflowR.mono (Icc_subset_Icc (by norm_num) le_rfl)) hinit'
  have hy : (y : ModelChanged E X.data.M) ∈ riemannianBallOf
      (modelChangedMetric (X.data.S.base.metric (t + s))) y (e * (e * b)⁻¹) :=
    lt_of_eq_of_lt (riemannianEDistOf_self _ _)
      (ENNReal.ofReal_pos.mpr (mul_pos he (inv_pos.mpr heb)))
  have hbound := hEst t (by rw [hεr, one_pow]; exact ht) y hy
  have hcn := curvatureNorm_modelChanged (X.data.S.base.metric (t + s))
    (y : ModelChanged E X.data.M)
  have hcoef : 1 / (e * (e * b)⁻¹) ^ 2 = b ^ 2 := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ he.ne', one_mul, inv_pow, one_div, inv_inv]
  have hb2 : b ^ 2 ≤ b := by nlinarith
  calc RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric (s + t)) y
      = RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric (t + s)) y := by
        rw [add_comm s t]
    _ = RicciFlow.Pseudolocality.curvatureNorm
        (modelChangedMetric (X.data.S.base.metric (t + s))) (y : ModelChanged E X.data.M) :=
        hcn.symm
    _ ≤ a / t + 1 / (e * (e * b)⁻¹) ^ 2 := hbound
    _ = a / t + b ^ 2 := by rw [hcoef]
    _ ≤ a / t + b := by linarith

/-! ## Assembly -/

/-- **The fiber-limit child** (`CentredSplitStaticFiberLimitStatement`) over the past fiber
limit and the forward static extension, with pseudolocality applied on the rows. -/
theorem centredSplitStaticFiberLimit_of_children
    (hPast : CentredSplitStaticPastFiberLimitStatement.{u} E)
    (hFwd : CentredForwardStaticExtensionStatement.{u} E) :
    CentredSplitStaticFiberLimitStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨F⟩ := hPast hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    h12 h13 h14 h15
  have hwin : ∀ j, Icc ((z j).time - 2) ((z j).time + 2) ⊆ (X j).domain.regular :=
    fun j => centred_window_subset (h1 j) (h3 j) (h6 j)
  have hPL : ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ K : Set F.Limit, IsCompact K →
      ∀ᶠ i in atTop, ∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
        RicciFlow.Pseudolocality.curvatureNorm
          ((X (F.subsequence i)).data.S.base.metric ((z (F.subsequence i)).time + t))
          (F.chart i x) ≤ a / t + b := by
    intro a ha b hb hb1 K hK
    obtain ⟨δ', hδ', r, hr, hrow⟩ :=
      ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry (E := E) hdim ha hb hb1
    filter_upwards [F.initial_geometry δ' hδ' r hr K hK] with i hi x hx
    exact hrow (X (F.subsequence i)) _ (hwin _) (F.chart i x) (hi x hx)
  have hreg : ∀ i, Icc ((z (F.subsequence i)).time - 1) ((z (F.subsequence i)).time + 1) ⊆
      (X (F.subsequence i)).domain.regular := fun i =>
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hwin _)
  have hF := hFwd (fun i => X (F.subsequence i)) (fun i => (z (F.subsequence i)).time)
    F.Limit F.metric F.domain F.chart hreg F.domain_open F.exhausts F.chart_smooth
    F.metric_converges_past hPL
  refine ⟨{
    subsequence := F.subsequence
    strictMono := F.strictMono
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
    metric_converges := ?_
    coordinate_converges := F.coordinate_converges
    ricci_flat := F.ricci_flat
    local_split := F.local_split
    fiber_complete := F.fiber_complete
    fiber_curvature := F.fiber_curvature }⟩
  intro c hc K hKc hK
  obtain ⟨η₁, hη₁, hpast⟩ := F.metric_converges_past c hc K hKc hK
  obtain ⟨η₂, hη₂, hfwd⟩ := hF c hc K hKc hK
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun q => ((hpast q).union (hfwd q)).mono_set ?_⟩
  intro v hv
  rcases le_total v.1 0 with h | h
  · exact Or.inl ⟨⟨by linarith [hv.1.1, min_le_left η₁ η₂], h⟩, hv.2⟩
  · exact Or.inr ⟨⟨h, by linarith [hv.1.2, min_le_right η₁ η₂]⟩, hv.2⟩

/-- **E2″** (`CentredSplitStaticLimitStatement`) over the past fiber limit, the forward static
extension and the blow-down child. -/
theorem centredSplitStaticLimit_of_three_children
    (hPast : CentredSplitStaticPastFiberLimitStatement.{u} E)
    (hFwd : CentredForwardStaticExtensionStatement.{u} E)
    (hBlow : CentredBlowDownEntropyStatement.{u} E) :
    CentredSplitStaticLimitStatement.{u} E :=
  centredSplitStaticLimit_of_children (centredSplitStaticFiberLimit_of_children hPast hFwd) hBlow

end RicciFlow.Bamler.Structure
