/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitAlmostCone
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq

/-! # Hessian ⇒ cone, closed over four children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830), last step. On a Ricci-flat,
locally split static limit `L` with the radial identities for
`q = 4τ(f - W) - |y|²` and compact shells, the link `{q = 1, y = 0}` and the
flows of `∇q / (2√q)` and `∇yₐ` give the cone layer `SplitConeLimit` over `L`.

The frozen statement `HessianConeStructureStatement` is closed in
`hessianConeStructure_of_children` over four children:

1. `HessianConeChartStatement`: the link, its metric and the cone map with
   injectivity, open image, smoothness, the potential and coordinate formulas
   and the cone metric identity in link charts (the `HessianConeChart` layer);
2. `ConeLinkEinsteinStatement`: for link dimension `m ≥ 2`, Ricci flatness
   of the ambient limit forces `Ric_N = (m - 1) g_N` on the link of any cone
   chart layer;
3. `ConeMeasureStatement`: the Gaussian cone measure pushes forward to the
   limit Gaussian measure on the image of the cone map;
4. `ConeLinkOrientationStatement`: orientations of the rows make the link
   orientable.

The link curvature field is proved here from child 2: in dimensions zero and
one every pair of tangent vectors is dependent, in dimension two the curvature
is half the scalar curvature, and in dimension three an Einstein metric has
constant sectional curvature.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The cone chart layer over a static split limit: a compact link with a metric
and a cone map `Link × (0, ∞) × ℝ^k → Limit`, injective with open image, smooth
and isometric for `dr² + r² g^N + |dy|²` in link charts, carrying
`W + (r² + |y|²)/(4τ)` and `y` to the limit potential and coordinates. These are
the fields of `SplitConeLimit` other than the link curvature, the orientation
and the cone measure. -/
structure HessianConeChart (k m : ℕ) {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}
    (L : SplitStaticLimit k X y t) where
  /-- The link. -/
  Link : Type u
  [linkTopology : TopologicalSpace Link]
  [linkCharts : ChartedSpace (EuclideanSpace ℝ (Fin m)) Link]
  [linkSmooth : IsManifold (𝓡 m) ∞ Link]
  [linkT2 : T2Space Link]
  [linkCompact : CompactSpace Link]
  /-- The link metric. -/
  linkMetric : SmoothRiemannianMetric (𝓡 m) Link
  /-- The link is nonempty. -/
  link_nonempty : Nonempty Link
  /-- The cone map. -/
  cone : Link × ℝ × EuclideanSpace ℝ (Fin k) → L.Limit
  /-- The cone map is injective off the vertex. -/
  cone_injOn : InjOn cone {p | 0 < p.2.1}
  /-- Its image is open. -/
  cone_isOpen : IsOpen (cone '' {p | 0 < p.2.1})
  /-- The cone map is continuous off the vertex. -/
  cone_continuousOn : ContinuousOn cone {p | 0 < p.2.1}
  /-- The limit potential on the cone. -/
  cone_potential : ∀ p : Link × ℝ × EuclideanSpace ℝ (Fin k), 0 < p.2.1 →
    L.potential (cone p) = L.entropy + (p.2.1 ^ 2 + ‖p.2.2‖ ^ 2) / (4 * L.age)
  /-- The limit coordinates on the cone. -/
  cone_coordinate : ∀ p : Link × ℝ × EuclideanSpace ℝ (Fin k), 0 < p.2.1 →
    ∀ a, L.coordinate a (cone p) = p.2.2 a
  /-- In every link chart the cone map is smooth off the vertex. -/
  cone_smooth : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin m)) Link,
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 4) ∞
      (fun z => cone (c.symm z.1, z.2.1, z.2.2)) (c.target ×ˢ (Ioi 0 ×ˢ univ))
  /-- In every link chart the cone map is isometric for `dr² + r² g^N + |dy|²`. -/
  cone_isometry : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin m)) Link,
    ∀ z ∈ c.target ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin k)))),
    ∀ v w : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k),
      L.metric.inner (cone (c.symm z.1, z.2.1, z.2.2))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 4)
            (fun z => cone (c.symm z.1, z.2.1, z.2.2)) z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 4)
            (fun z => cone (c.symm z.1, z.2.1, z.2.2)) z w) =
        v.2.1 * w.2.1 + z.2.1 ^ 2 * linkMetric.inner (c.symm z.1)
            (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 v.1)
            (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 w.1) +
          inner ℝ v.2.2 w.2.2

attribute [instance] HessianConeChart.linkTopology HessianConeChart.linkCharts
  HessianConeChart.linkSmooth HessianConeChart.linkT2 HessianConeChart.linkCompact

/-- **Child 1 (link and cone map).** A static split limit of the rows with the
radial identities and compact shells carries a cone chart layer with link
dimension `m = 3 - k`: the link is `{q = 1, y = 0}`, and the cone map is the
composite of the complete commuting flows of `∇q / (2√q)` and the `∇yₐ`. -/
def HessianConeChartStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k m : ℕ) : Prop :=
  Module.finrank ℝ E = 4 → m + k = 3 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitStaticLimit k X y t, L.HasRadialIdentities → L.HasProperShells →
    Nonempty (HessianConeChart.{u} k m L)

/-- **Child 2 (Einstein link).** For `m + k = 3` and `m ≥ 2`, the link of a cone
chart layer over a Ricci-flat limit satisfies `Ric_N = (m - 1) g_N` (the cone
`dr² + r² g_N + |dy|²` is isometric in link charts to an open subset of the
Ricci-flat four-manifold). -/
def ConeLinkEinsteinStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k m : ℕ) : Prop :=
  m + k = 3 → 2 ≤ m →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimit k X y t) (P : HessianConeChart.{u} k m L)
    (x : P.Link),
    metricRicciAt P.linkMetric x = ((m : ℝ) - 1) • metricTensor0S P.linkMetric x

/-- **Child 3 (cone measure).** For `m + k = 3`, the Gaussian cone measure of a
cone chart layer pushes forward to the limit Gaussian measure on the image of
the cone map (the cone volume formula `r^m dvol_N dr dy`). -/
def ConeMeasureStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k m : ℕ) : Prop :=
  m + k = 3 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimit k X y t) (P : HessianConeChart.{u} k m L),
    letI : MeasurableSpace P.Link := borel P.Link
    letI : MeasurableSpace L.Limit := borel L.Limit
    Measure.map P.cone ((((riemannianVolumeMeasure (𝓡 m) P.Link P.linkMetric).prod
        (volume.prod volume)).withDensity
          fun p => ENNReal.ofReal
            (splitConeDensity m k L.entropy L.age p.2.1 p.2.2)).restrict
            {p | 0 < p.2.1}) =
      (((riemannianVolumeMeasure (𝓡 4) L.Limit L.metric).withDensity
        fun x => ENNReal.ofReal ((4 * Real.pi * L.age)⁻¹ ^ 2 *
          Real.exp (-L.potential x)))).restrict (P.cone '' {p | 0 < p.2.1})

/-- **Child 4 (link orientation).** For `m + k = 3`, if the rows are oriented,
the link of a cone chart layer is orientable (on compact sets the charts of the
limit are eventually immersions into the rows, and the link is a factor of an
open subset of the limit). -/
def ConeLinkOrientationStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k m : ℕ) : Prop :=
  m + k = 3 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimit k X y t) (P : HessianConeChart.{u} k m L),
    (∀ i, ManifoldOrientation 𝓘(ℝ, E) (X i).data.M 4) →
    Nonempty (ManifoldOrientation (𝓡 m) P.Link m)

section Curvature
variable {k m : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimit k X y t}

/-- In link dimension at most one every pair of tangent vectors is dependent, so
both sides of the sectional curvature identity vanish. -/
theorem HessianConeChart.link_curvature_of_le_one (P : HessianConeChart.{u} k m L)
    (hm : m ≤ 1) (x : P.Link) (V W : TangentSpace (𝓡 m) x) :
    metricRm04StandardAt P.linkMetric x V W W V =
      P.linkMetric.inner x V V * P.linkMetric.inner x W W -
        P.linkMetric.inner x V W * P.linkMetric.inner x V W := by
  have hfin : Module.finrank ℝ (TangentSpace (𝓡 m) x) = m := finrank_euclideanSpace_fin
  have hdep : ¬ LinearIndependent ℝ ![V, W] := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [hfin, Fintype.card_fin] at hcard
    omega
  rw [Geometry.metricRm04StandardAt_eq_zero_of_not_linearIndependent _ x V W hdep]
  obtain ⟨e, he⟩ := finrank_le_one_iff.mp (hfin.trans_le hm)
  obtain ⟨a, rfl⟩ := he V
  obtain ⟨b, rfl⟩ := he W
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

/-- The scalar curvature of an Einstein link with `Ric = (m - 1) g` is `(m - 1) m`. -/
theorem HessianConeChart.scalar_of_einstein (P : HessianConeChart.{u} k m L) (x : P.Link)
    (hE : metricRicciAt P.linkMetric x = ((m : ℝ) - 1) • metricTensor0S P.linkMetric x) :
    metricScalarAt P.linkMetric x = ((m : ℝ) - 1) * m := by
  rw [metricScalarAt_def, hE]
  change inner0S P.linkMetric x 2 (metricTensor0S P.linkMetric x)
    (((m : ℝ) - 1) • metricTensor0S P.linkMetric x) = _
  rw [inner0S_smul_right]
  change ((m : ℝ) - 1) * metricTracePair0SAt P.linkMetric (metricTensor0S P.linkMetric x) = _
  rw [metricTracePair0SAt_metric, finrank_euclideanSpace_fin]

/-- **The link curvature from child 2.** The link of a cone chart layer has
sectional curvature one: in dimensions zero and one trivially, in dimension two
since `Rm = (scal / 2) g ∧ g`, and in dimension three since an Einstein metric
has constant sectional curvature. -/
theorem HessianConeChart.link_curvature_of_einstein
    (hein : ConeLinkEinsteinStatement.{u} E k m) (hmk : m + k = 3)
    (P : HessianConeChart.{u} k m L) (x : P.Link) (V W : TangentSpace (𝓡 m) x) :
    metricRm04StandardAt P.linkMetric x V W W V =
      P.linkMetric.inner x V V * P.linkMetric.inner x W W -
        P.linkMetric.inner x V W * P.linkMetric.inner x V W := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · exact P.link_curvature_of_le_one (by omega) x V W
  have hE := hein hmk hm X y t L P x
  have hs := P.scalar_of_einstein x hE
  rcases (by omega : m = 2 ∨ m = 3) with rfl | rfl
  · rw [metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two P.linkMetric
      finrank_euclideanSpace_fin x, hs, P.linkMetric.symm x W V]
    norm_num
  · have hEin : ∀ v w : TangentSpace (𝓡 3) x,
        metricRicciAt P.linkMetric x (vec2 v w) =
          (metricScalarAt P.linkMetric x / 3) * P.linkMetric.inner x v w := by
      intro v w
      rw [hE, hs, Tensor0SSpace.smul_apply, metricTensor0S_apply]
      simp only [vec2, smul_eq_mul]
      norm_num
    rw [metricRm04StdAt_eq_scalar_div_six_of_finrank_eq_three_of_einstein P.linkMetric x
      finrank_euclideanSpace_fin hEin, hs]
    norm_num

end Curvature

/-- **Hessian ⇒ cone, closed over its four children.** -/
theorem hessianConeStructure_of_children {k m : ℕ}
    (hchart : HessianConeChartStatement.{u} E k m)
    (hein : ConeLinkEinsteinStatement.{u} E k m)
    (hmeas : ConeMeasureStatement.{u} E k m)
    (hor : ConeLinkOrientationStatement.{u} E k m) :
    HessianConeStructureStatement.{u} E k m := by
  intro hdim hmk A X δ y hrows t hage L hR hS
  obtain ⟨P⟩ := hchart hdim hmk A X δ y hrows t hage L hR hS
  exact ⟨{ L with
    Link := P.Link
    linkMetric := P.linkMetric
    link_nonempty := P.link_nonempty
    link_curvature := P.link_curvature_of_einstein hein hmk
    link_orientation := fun h => Classical.choice (hor hmk X y t L P h)
    cone := P.cone
    cone_injOn := P.cone_injOn
    cone_isOpen := P.cone_isOpen
    cone_continuousOn := P.cone_continuousOn
    cone_potential := P.cone_potential
    cone_coordinate := P.cone_coordinate
    cone_smooth := P.cone_smooth
    cone_isometry := P.cone_isometry
    cone_measure := hmeas hmk X y t L P }, rfl⟩

end RicciFlow.Bamler.Structure
