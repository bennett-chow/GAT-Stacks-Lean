/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenAlmostCone
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq

/-! # Hessian ⇒ cone in dimension `n`, closed over four children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5856), last step, in dimension `n`. The mirror of
`ConeLimitHessianCone` with `𝓡 4 → 𝓡 n`, `(4πτ)^{-2} → (4πτ)^{-n/2}` and
`m + k = 3 → m + k + 1 = n`. The frozen `HessianConeStructureStatementGen` is closed in
`hessianConeStructureGen_of_children` over

1. `HessianConeChartStatementGen` (link `{q = 1, y = 0}` and cone map, `HessianConeChartGen`);
2. `ConeLinkEinsteinStatementGen` (for `m ≥ 2`, `Ric_N = (m - 1) g_N`);
3. `ConeMeasureStatementGen` (the Gaussian cone measure);
4. `ConeLinkOrientationStatementGen` (orientations of the rows orient the link).

The link curvature field (sectional curvature one) is proved from child 2 exactly as in
`HessianConeChart.link_curvature_of_einstein`, which uses only the link dimension: it needs
`m ≤ 3` (in dimension `m ≥ 4` an Einstein metric need not have constant curvature). The
statement therefore carries `m ≤ 3`; the use sites have `m ∈ {1, 2}`. At `m = 1` child 2 is
vacuous (`coneLinkEinsteinGen_one`).

Children 2–4 carry `Module.finrank ℝ E = n`, which the four-dimensional statements do not;
this only weakens them.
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

/-- The cone chart layer over a dimension-`n` static split limit: a compact link with a
metric and a cone map `Link × (0, ∞) × ℝ^k → Limit`, injective with open image, smooth and
isometric for `dr² + r² g^N + |dy|²` in link charts, carrying `W + (r² + |y|²)/(4τ)` and `y`
to the limit potential and coordinates. Field-for-field `HessianConeChart`, model `𝓡 n`. -/
structure HessianConeChartGen (n k m : ℕ) {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}
    (L : SplitStaticLimitGen n k X y t) where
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
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 n) ∞
      (fun z => cone (c.symm z.1, z.2.1, z.2.2)) (c.target ×ˢ (Ioi 0 ×ˢ univ))
  /-- In every link chart the cone map is isometric for `dr² + r² g^N + |dy|²`. -/
  cone_isometry : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin m)) Link,
    ∀ z ∈ c.target ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin k)))),
    ∀ v w : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k),
      L.metric.inner (cone (c.symm z.1, z.2.1, z.2.2))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 n)
            (fun z => cone (c.symm z.1, z.2.1, z.2.2)) z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 n)
            (fun z => cone (c.symm z.1, z.2.1, z.2.2)) z w) =
        v.2.1 * w.2.1 + z.2.1 ^ 2 * linkMetric.inner (c.symm z.1)
            (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 v.1)
            (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 w.1) +
          inner ℝ v.2.2 w.2.2

attribute [instance] HessianConeChartGen.linkTopology HessianConeChartGen.linkCharts
  HessianConeChartGen.linkSmooth HessianConeChartGen.linkT2 HessianConeChartGen.linkCompact

/-- **Child 1 in dimension `n` (link and cone map).** For `m + k + 1 = n`, a static split
limit of the rows with the radial identities and compact shells carries a cone chart layer
with link dimension `m`: the link is `{q = 1, y = 0}`, and the cone map is the composite of
the complete commuting flows of `∇q / (2√q)` and the `∇yₐ`. -/
def HessianConeChartStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k m : ℕ) : Prop :=
  Module.finrank ℝ E = n → m + k + 1 = n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitStaticLimitGen n k X y t, L.HasRadialIdentities → L.HasProperShells →
    Nonempty (HessianConeChartGen.{u} n k m L)

/-- **Child 2 in dimension `n` (Einstein link).** For `m + k + 1 = n` and `m ≥ 2`, the link
of a cone chart layer over a Ricci-flat `n`-dimensional limit satisfies
`Ric_N = (m - 1) g_N` (the cone `dr² + r² g_N + |dy|²` is isometric in link charts to an
open subset of the Ricci-flat limit, and `Ric = 0` on `C(N) × ℝ^k` iff `Ric_N = (m-1) g_N`). -/
def ConeLinkEinsteinStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k m : ℕ) : Prop :=
  Module.finrank ℝ E = n → m + k + 1 = n → 2 ≤ m →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimitGen n k X y t) (P : HessianConeChartGen.{u} n k m L)
    (x : P.Link),
    metricRicciAt P.linkMetric x = ((m : ℝ) - 1) • metricTensor0S P.linkMetric x

/-- **Child 3 in dimension `n` (cone measure).** For `m + k + 1 = n`, the Gaussian cone
measure `r^m (4πτ)^{-n/2} e^{-W-(r²+|y|²)/(4τ)} dvol_N dr dy` of a cone chart layer pushes
forward to the limit Gaussian measure on the image of the cone map. -/
def ConeMeasureStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k m : ℕ) : Prop :=
  Module.finrank ℝ E = n → m + k + 1 = n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimitGen n k X y t) (P : HessianConeChartGen.{u} n k m L),
    letI : MeasurableSpace P.Link := borel P.Link
    letI : MeasurableSpace L.Limit := borel L.Limit
    Measure.map P.cone ((((riemannianVolumeMeasure (𝓡 m) P.Link P.linkMetric).prod
        (volume.prod volume)).withDensity
          fun p => ENNReal.ofReal
            (splitConeDensityGen n m k L.entropy L.age p.2.1 p.2.2)).restrict
            {p | 0 < p.2.1}) =
      (((riemannianVolumeMeasure (𝓡 n) L.Limit L.metric).withDensity
        fun x => ENNReal.ofReal (heatNormalizationGen n L.age *
          Real.exp (-L.potential x)))).restrict (P.cone '' {p | 0 < p.2.1})

/-- **Child 4 in dimension `n` (link orientation).** For `m + k + 1 = n`, if the rows are
oriented (as `n`-manifolds), the link of a cone chart layer is orientable. -/
def ConeLinkOrientationStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k m : ℕ) : Prop :=
  Module.finrank ℝ E = n → m + k + 1 = n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimitGen n k X y t) (P : HessianConeChartGen.{u} n k m L),
    (∀ i, ManifoldOrientation 𝓘(ℝ, E) (X i).data.M n) →
    Nonempty (ManifoldOrientation (𝓡 m) P.Link m)

/-- At link dimension one the Einstein child is vacuous. -/
theorem coneLinkEinsteinGen_one {n k : ℕ} : ConeLinkEinsteinStatementGen.{u} E n k 1 :=
  fun _ _ h => absurd h (by norm_num)

section Curvature
variable {n k m : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimitGen n k X y t}

/-- In link dimension at most one every pair of tangent vectors is dependent, so both sides
of the sectional curvature identity vanish. -/
theorem HessianConeChartGen.link_curvature_of_le_one (P : HessianConeChartGen.{u} n k m L)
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
theorem HessianConeChartGen.scalar_of_einstein (P : HessianConeChartGen.{u} n k m L)
    (x : P.Link)
    (hE : metricRicciAt P.linkMetric x = ((m : ℝ) - 1) • metricTensor0S P.linkMetric x) :
    metricScalarAt P.linkMetric x = ((m : ℝ) - 1) * m := by
  rw [metricScalarAt_def, hE]
  change inner0S P.linkMetric x 2 (metricTensor0S P.linkMetric x)
    (((m : ℝ) - 1) • metricTensor0S P.linkMetric x) = _
  rw [inner0S_smul_right]
  change ((m : ℝ) - 1) * metricTracePair0SAt P.linkMetric (metricTensor0S P.linkMetric x) = _
  rw [metricTracePair0SAt_metric, finrank_euclideanSpace_fin]

/-- **The link curvature from child 2, for link dimension `m ≤ 3`.** The link of a cone
chart layer has sectional curvature one: in dimensions zero and one trivially, in dimension
two since `Rm = (scal / 2) g ∧ g`, and in dimension three since an Einstein metric has
constant sectional curvature. -/
theorem HessianConeChartGen.link_curvature_of_einstein
    (hein : ConeLinkEinsteinStatementGen.{u} E n k m) (hdim : Module.finrank ℝ E = n)
    (hmk : m + k + 1 = n) (hm3 : m ≤ 3)
    (P : HessianConeChartGen.{u} n k m L) (x : P.Link) (V W : TangentSpace (𝓡 m) x) :
    metricRm04StandardAt P.linkMetric x V W W V =
      P.linkMetric.inner x V V * P.linkMetric.inner x W W -
        P.linkMetric.inner x V W * P.linkMetric.inner x V W := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · exact P.link_curvature_of_le_one (by omega) x V W
  have hE := hein hdim hmk hm X y t L P x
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

/-- **Hessian ⇒ cone in dimension `n`, closed over its four children.** -/
theorem hessianConeStructureGen_of_children {n k m : ℕ}
    (hchart : HessianConeChartStatementGen.{u} E n k m)
    (hein : ConeLinkEinsteinStatementGen.{u} E n k m)
    (hmeas : ConeMeasureStatementGen.{u} E n k m)
    (hor : ConeLinkOrientationStatementGen.{u} E n k m) :
    HessianConeStructureStatementGen.{u} E n k m := by
  intro hdim hmk hm3 A X δ y hrows t hage L hR hS
  obtain ⟨P⟩ := hchart hdim hmk A X δ y hrows t hage L hR hS
  exact ⟨{ L with
    Link := P.Link
    linkMetric := P.linkMetric
    link_nonempty := P.link_nonempty
    link_curvature := P.link_curvature_of_einstein hein hdim hmk hm3
    link_orientation := fun h => Classical.choice (hor hdim hmk X y t L P h)
    cone := P.cone
    cone_injOn := P.cone_injOn
    cone_isOpen := P.cone_isOpen
    cone_continuousOn := P.cone_continuousOn
    cone_potential := P.cone_potential
    cone_coordinate := P.cone_coordinate
    cone_smooth := P.cone_smooth
    cone_isometry := P.cone_isometry
    cone_measure := hmeas hdim hmk X y t L P }, rfl⟩

end RicciFlow.Bamler.Structure
