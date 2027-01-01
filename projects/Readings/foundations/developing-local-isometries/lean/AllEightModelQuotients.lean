/-
Copyright (c) 2026 Ricci Flow Stacks Project. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project
-/
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.Compactness
import DifferentialGeometry.Geometry.Curvature.Metric.ConstantRicci
import DifferentialGeometry.Geometry.Curvature.Metric.Sectional
import DifferentialGeometry.Geometry.Exponential.Flat.FlatMetricCover
import DifferentialGeometry.Geometry.Exponential.GaussLemma.Pullback
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Basic
import DifferentialGeometry.Geometry.Exponential.Radial
import DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.Derivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Geometrization
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedOrientedStage
import DifferentialGeometry.Geometry.Geodesic.Equation.Basic
import DifferentialGeometry.Geometry.Geodesic.Naturality.LocalIsometry.Germ
import DifferentialGeometry.Geometry.Hyperbolic.HaarCovolume
import DifferentialGeometry.Geometry.Hyperbolic.ProjectionMetric
import DifferentialGeometry.Geometry.Hyperbolic.ProjectiveDeckGroup
import DifferentialGeometry.Geometry.Hyperbolic.ProjectiveQuotient
import DifferentialGeometry.Geometry.Hyperbolic.ThinRegionCharts
import DifferentialGeometry.Geometry.Metric.LocalIsometryCovering
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.PositiveSpaceForm
import DifferentialGeometry.Geometry.Metric.UniversalCover.Completeness
import DifferentialGeometry.Geometry.Metric.UniversalCover.Flat
import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas
import DifferentialGeometry.Geometry.Thurston.Descent
import DifferentialGeometry.Geometry.Thurston.HyperbolicPieceCover
import DifferentialGeometry.Geometry.Thurston.ModelAtlas
import DifferentialGeometry.Geometry.Thurston.Models.HomogeneousCompleteness
import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
import DifferentialGeometry.Tensor.Coordinates.PartialDerivative
import DifferentialGeometry.Topology.Covering.DeckDiffeomorph
import DifferentialGeometry.Topology.Covering.DeckGroup
import DifferentialGeometry.Topology.Covering.FiniteDeckGroup
import DifferentialGeometry.Topology.Covering.QuotientDiffeomorph
import DifferentialGeometry.Topology.Covering.SimplyConnectedCover
import DifferentialGeometry.Topology.Covering.Smooth.LocalDiffeomorph
import DifferentialGeometry.Topology.FiberBundle.Separation
import DifferentialGeometry.Topology.Handle.Manifold
import DifferentialGeometry.Topology.LocalDegree.ChartParityGerm
import DifferentialGeometry.Topology.LocalDegree.EuclideanLinearization
import DifferentialGeometry.Topology.Manifold.InverseFunction
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
import DifferentialGeometry.Topology.PiecewiseLinear.Moise352Producer
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.UnitFillingSmooth
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusDecompositionPresentation
import DifferentialGeometry.Topology.ThreeManifold.OrientationParity
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Coverage
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Countable.Small
import Mathlib.Geometry.Manifold.ImmersionDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Separation.CountableSeparatingOn
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.LocalPredicate

/-! # Continuation of a local map from a prescribed germ

For a local property of functions, suppose each point has a neighborhood U
on which any germ at any point of U extends uniquely to U. On a simply
connected, locally path connected manifold, one initial germ then determines
one global function with the same local property.
-/

noncomputable section
open CategoryTheory TopologicalSpace TopCat TopCat.Presheaf Filter Opposite
open scoped Topology
namespace RicciFlowStacksProject.GermContinuation

universe u
variable {X : TopCat.{u}} {Y : Type u}

/-- The only extension hypothesis is on individual open neighborhoods. -/
def extendsOnNeighborhoods (F : X.Presheaf (Type u)) : Prop :=
  ∀ x, ∃ U : Opens X, x ∈ U ∧ ∀ y (hy : y ∈ U), Function.Bijective (F.germ U y hy)

/-- The space of germs is a covering space. Lift the identity map to it,
starting at the prescribed germ. -/
theorem unique_germ_lift [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (F : X.Presheaf (Type u)) (extend : extendsOnNeighborhoods F)
    (a : X) (s : F.stalk a) :
    ∃! σ : C(X, F.EtaleSpace), σ a = ⟨a, s⟩ ∧ EtaleSpace.base ∘ σ = id := by
  exact (EtaleSpace.isCoveringMap_base extend).existsUnique_continuousMap_lifts
    (ContinuousMap.id X) a ⟨a, s⟩ rfl

/-- The germs of a single global section vary continuously in the space of germs.
Equality at one point means equality of restrictions on some smaller open set. -/
def globalGerms (F : X.Presheaf (Type u)) (s : F.obj (op ⊤)) : C(X, F.EtaleSpace) where
  toFun x := ⟨x, F.germ ⊤ x (by simp) s⟩
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    simp only [ContinuousAt, nhds_generateFrom, tendsto_iInf, Set.mem_ofPred_eq, tendsto_principal]
    rintro _ ⟨hmem, V, f, rfl⟩
    obtain ⟨hx, h⟩ := hmem
    obtain ⟨W, hxW, iTop, iV, hW⟩ := F.germ_eq x (by simp) hx s f h
    filter_upwards [W.isOpen.mem_nhds hxW] with y hy
    exact ⟨iV.le hy, F.germ_ext W hy iTop iV hW⟩

variable (P : TopCat.LocalPredicate (fun _ : X => Y))
/-- The sheaf of maps satisfying the prescribed local property. -/
abbrev sections : X.Presheaf (Type u) := (TopCat.subsheafToTypes P).presheaf

/-- Evaluate a germ at its own base point. -/
def value (e : (sections P).EtaleSpace) : Y := TopCat.stalkToFiber P e.base e.germ

private theorem nearby_representative (σ : C(X, (sections P).EtaleSpace))
    (lyingOver : EtaleSpace.base ∘ σ = id)
    (x : X) : ∃ (V : Opens X) (_hx : x ∈ V) (f : (sections P).obj (op V)),
      ∀ y (hy : y ∈ V), σ y = ⟨y, (sections P).germ V y hy f⟩ := by
  have hb (y : X) : (σ y).base = y := congrFun lyingOver y
  obtain ⟨U, _, s, hs⟩ :=
    EtaleSpace.exists_section_of_tendsto (σ.continuous.continuousAt (x := x))
  obtain ⟨W, hW, hWo, hWx⟩ := mem_nhds_iff.mp hs
  let V : Opens X := ⟨W, hWo⟩
  have hVU : V ≤ U := by
    intro y hy
    exact hb y ▸ (hW hy).choose
  let i : V ⟶ U := homOfLE hVU
  refine ⟨V, hWx, (sections P).map i.op s, fun y hy => ?_⟩
  suffices ∀ (e : (sections P).EtaleSpace) (_ : e.base = y),
      (∃ h, e.germ = (sections P).germ U e.base h s) →
        e = ⟨y, (sections P).germ V y hy ((sections P).map i.op s)⟩ from this _ (hb y) (hW hy)
  rintro ⟨b, g⟩ he ⟨hu, hg⟩
  change b = y at he
  subst b
  exact congrArg (EtaleSpace.mk y) (hg.trans ((sections P).germ_res_apply i y hy s).symm)

/-- The continuous lift gives an actual global map with the local property.
Its germ over every point is exactly the germ selected by the lift. -/
theorem realize_germ_lift (σ : C(X, (sections P).EtaleSpace)) (lyingOver : EtaleSpace.base ∘ σ = id) :
    ∃ f : (sections P).obj (op ⊤), globalGerms (sections P) f = σ := by
  let f (x : (⊤ : Opens X)) := value P (σ x.1)
  have hf : P.pred f := by
    apply P.locality
    intro x
    obtain ⟨V, hx, s, hs⟩ := nearby_representative P σ lyingOver x
    let i : V ⟶ (⊤ : Opens X) := homOfLE le_top
    refine ⟨V, hx, i, ?_⟩
    have he : (fun z : V => f (i z : (⊤ : Opens X))) = s.1 := by
      funext z
      change value P (σ z.1) = _
      rw [hs z.1 z.2]
      exact TopCat.stalkToFiber_germ P V z z.2 s
    rw [he]
    exact s.2
  let t : (sections P).obj (op ⊤) := ⟨f, hf⟩
  refine ⟨t, ContinuousMap.ext fun x => ?_⟩
  obtain ⟨V, hx, s, hs⟩ := nearby_representative P σ lyingOver x
  rw [hs x hx]
  apply congrArg (EtaleSpace.mk x)
  apply (sections P).germ_ext V hx (homOfLE le_top) (𝟙 V)
  apply Subtype.ext
  funext z
  change value P (σ z.1) = s.1 z
  rw [hs z.1 z.2]
  exact TopCat.stalkToFiber_germ P V z z.2 s

/-- A prescribed germ extends to exactly one global map. In the geometric
application the local property is being a local isometry to the model. -/
theorem unique_global_extension [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (extend : extendsOnNeighborhoods (sections P)) (a : X) (s : (sections P).stalk a) :
    ∃! f : (sections P).obj (op ⊤), (sections P).germ ⊤ a (by simp) f = s := by
  obtain ⟨σ, ⟨ha, lyingOver⟩, unique⟩ := unique_germ_lift (sections P) extend a s
  obtain ⟨f, hf⟩ := realize_germ_lift P σ lyingOver
  have atMark (g : (sections P).obj (op ⊤)) :
      globalGerms (sections P) g a = ⟨a, s⟩ ↔ (sections P).germ ⊤ a (by simp) g = s := by
    simp [globalGerms]
  refine ⟨f, (atMark f).mp (hf ▸ ha), ?_⟩
  intro g hg
  have G := unique (globalGerms (sections P) g) ⟨(atMark g).mpr hg, rfl⟩
  apply Subtype.ext
  funext x
  have eq := congrArg (fun h : C(X, (sections P).EtaleSpace) => value P (h x.1))
    (G.trans hf.symm)
  change TopCat.stalkToFiber P x.1 ((sections P).germ ⊤ x.1 _ g) =
    TopCat.stalkToFiber P x.1 ((sections P).germ ⊤ x.1 _ f) at eq
  simpa only [TopCat.stalkToFiber_germ] using eq

end RicciFlowStacksProject.GermContinuation
end

/-! # Developing a locally modelled space

Model charts on connected open sets overlap by group elements, and a global
model symmetry is determined by its germ. We construct the developing map on
a simply connected domain, with a prescribed initial chart. -/

noncomputable section
open CategoryTheory TopologicalSpace TopCat TopCat.Presheaf Filter Opposite Set
open scoped Topology
namespace RicciFlowStacksProject.GermContinuation

universe u
variable {X : TopCat.{u}} {Y : Type u} {G : Type u} [Group G] [MulAction G Y]

/-- If an indexed family of sections realizes every germ exactly once at
each point of a connected open set, then every section there is one of those
branches throughout the open set. -/
theorem sections_of_branches (P : LocalPredicate (fun _ : X => Y)) (U : Opens X)
    (hU : IsPreconnected (U : Set X)) {S : Type u} (b : S → (sections P).obj (op U))
    (branches : ∀ x (hx : x ∈ U), Function.Bijective (fun i => (sections P).germ U x hx (b i)))
    (s : (sections P).obj (op U)) (x : U) :
    ∃ i, s = b i := by
  let F := sections P
  choose label hlabel using fun y : U =>
    (branches y y.2).surjective (F.germ U y y.2 s)
  have locally : IsLocallyConstant label := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    obtain ⟨W, hyW, j, k, eq⟩ := F.germ_eq y y.2 y.2 (b (label y)) s (hlabel y)
    filter_upwards [(W.isOpen.preimage continuous_subtype_val).mem_nhds hyW] with z hz
    apply (branches z z.2).injective
    exact (hlabel z).trans (F.germ_ext W hz j k eq).symm
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  refine ⟨label x, Subtype.ext (funext fun y => ?_)⟩
  have he := hlabel y
  rw [locally.apply_eq_of_preconnectedSpace y x] at he
  have eh := congrArg (TopCat.stalkToFiber P y.1) he.symm
  change TopCat.stalkToFiber P y.1 ((sections P).germ U y y.2 s) =
    TopCat.stalkToFiber P y.1 ((sections P).germ U y y.2 (b (label x))) at eh
  simpa only [TopCat.stalkToFiber_germ] using eh

/-- On connected chart domains it suffices to realize each individual germ
once by a model symmetry. No continuation along paths is assumed. -/
theorem extension_of_branches (P : LocalPredicate (fun _ : X => Y))
    (charts : ∀ a : X, ∃ U : Opens X, a ∈ U ∧ IsPreconnected (U : Set X) ∧
      ∃ (S : Type u) (b : S → (sections P).obj (op U)),
        ∀ x (hx : x ∈ U), Function.Bijective (fun i => (sections P).germ U x hx (b i))) :
    extendsOnNeighborhoods (sections P) := by
  intro a
  obtain ⟨U, ha, connected, S, b, branches⟩ := charts a
  refine ⟨U, ha, fun x hx => ⟨?_, ?_⟩⟩
  · intro s t h
    obtain ⟨i, rfl⟩ := sections_of_branches P U connected b branches s ⟨x, hx⟩
    obtain ⟨j, rfl⟩ := sections_of_branches P U connected b branches t ⟨x, hx⟩
    exact congrArg b ((branches x hx).injective h)
  · intro g
    obtain ⟨i, hi⟩ := (branches x hx).surjective g
    exact ⟨b i, hi⟩

variable [TopologicalSpace Y]

/-- Charts of a (G,Y)-structure, with connected domains and effective germs.
The overlap identity on a neighborhood may use a different group element on
another connected component of the overlap. -/
structure ModelCharts (X : TopCat.{u}) (G Y : Type u)
    [Group G] [TopologicalSpace Y] [MulAction G Y] where
  chart : X → OpenPartialHomeomorph X Y
  atCenter : ∀ a, a ∈ (chart a).source
  connected : ∀ a, IsPreconnected (chart a).source
  overlap : ∀ a b x, x ∈ (chart a).source → x ∈ (chart b).source →
    ∃ γ : G, (chart a : X → Y) =ᶠ[𝓝 x] (fun y => γ • chart b y)
  effective : ∀ (γ δ : G) (y : Y), (fun z : Y => γ • z) =ᶠ[𝓝 y] (fun z => δ • z) → γ = δ

namespace ModelCharts
variable (A : ModelCharts X G Y)

/-- A local developing map agrees, near each point in each coordinate chart,
with one fixed model symmetry applied to that chart. -/
def localMaps : LocalPredicate (fun _ : X => Y) where
  pred {U} f := ∀ a (x : U), x.1 ∈ (A.chart a).source →
    ∃ (γ : G) (V : Opens X), x.1 ∈ V ∧ ∃ hVU : V ≤ U,
      ∀ z : V, f ⟨z.1, hVU z.2⟩ = γ • A.chart a z.1
  res {U V} i f hf := by
    intro a x hxa
    obtain ⟨γ, W, hxW, hWV, he⟩ := hf a (i x) hxa
    refine ⟨γ, W ⊓ U, ⟨hxW, x.2⟩, inf_le_right, fun z => ?_⟩
    exact he ⟨z.1, z.2.1⟩
  locality {U} f hf := by
    intro a x hxa
    obtain ⟨V, hxV, i, hs⟩ := hf x
    obtain ⟨γ, W, hxW, hWV, he⟩ := hs a ⟨x.1, hxV⟩ hxa
    exact ⟨γ, W, hxW, hWV.trans i.le, he⟩

/-- The domain of the coordinate chart at a. -/
def domain (a : X) : Opens X := ⟨(A.chart a).source, (A.chart a).open_source⟩

/-- Postcompose a chart with a single model symmetry. -/
def branch (a : X) (γ : G) : (sections A.localMaps).obj (op (A.domain a)) := by
  refine ⟨fun x => γ • A.chart a x.1, ?_⟩
  intro b x hxb
  obtain ⟨δ, eq⟩ := A.overlap a b x x.2 hxb
  obtain ⟨W, hW, ho, hx⟩ := mem_nhds_iff.mp eq
  let V : Opens X := ⟨W, ho⟩
  refine ⟨γ * δ, V ⊓ A.domain a, ⟨hx, x.2⟩, inf_le_right, fun z => ?_⟩
  change γ • A.chart a z.1 = (γ * δ) • A.chart b z.1
  rw [mul_smul, hW z.2.1]

/-- A germ in one chart specifies exactly one postcomposing model symmetry. -/
theorem coordinate_branches (a x : X) (hx : x ∈ A.domain a) :
    Function.Bijective (fun γ : G =>
      (sections A.localMaps).germ (A.domain a) x hx (A.branch a γ)) := by
  let F := sections A.localMaps
  constructor
  · intro γ δ h
    obtain ⟨W, hxW, i, j, he⟩ := F.germ_eq x hx hx _ _ h
    apply A.effective γ δ (A.chart a x)
    have hg : ∀ᶠ z in 𝓝 x, γ • A.chart a z = δ • A.chart a z := by
      filter_upwards [W.isOpen.mem_nhds hxW] with z hz
      exact congrArg (fun s : F.obj (op W) => s.1 ⟨z, hz⟩) he
    rwa [← (A.chart a).map_nhds_eq hx, Filter.EventuallyEq, Filter.eventually_map]
  · intro g
    obtain ⟨U, hxU, s, hs⟩ := F.exists_germ_eq g
    obtain ⟨γ, V, hxV, hVU, he⟩ := s.2 a ⟨x, hxU⟩ hx
    refine ⟨γ, Eq.trans ?_ hs⟩
    let W := V ⊓ A.domain a
    have hW : x ∈ W := ⟨hxV, hx⟩
    apply F.germ_ext W hW (homOfLE inf_le_right) (homOfLE (inf_le_left.trans hVU))
    apply Subtype.ext
    funext z
    exact (he ⟨z.1, z.2.1⟩).symm

/-- Continue one model chart from its center across the entire simply connected
space. The global developing map is characterized by the prescribed initial germ. -/
theorem developing_map [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (a : X) :
    ∃! f : (sections A.localMaps).obj (op ⊤),
      (sections A.localMaps).germ ⊤ a (by simp) f =
        (sections A.localMaps).germ (A.domain a) a (A.atCenter a) (A.branch a 1) := by
  apply unique_global_extension
  apply extension_of_branches
  exact fun b => ⟨A.domain b, A.atCenter b, A.connected b, G, A.branch b, A.coordinate_branches b⟩

/-- If model symmetries act by homeomorphisms, every developed map is a local
homeomorphism. Its inverse chart is defined on a genuine open neighborhood. -/
theorem local_homeomorphism [ContinuousConstSMul G Y] (f : (sections A.localMaps).obj (op ⊤)) :
    IsLocalHomeomorph (fun x : X => f.1 ⟨x, by simp⟩) := by
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ,
    isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x _
  obtain ⟨γ, W, hxW, _, hf⟩ := f.2 x ⟨x, by simp⟩ (A.atCenter x)
  let U := W ⊓ A.domain x
  have hxU : x ∈ U := ⟨hxW, A.atCenter x⟩
  refine ⟨U, U.isOpen.mem_nhds hxU, ?_⟩
  have eq : (U : Set X).domRestrict (fun y : X => f.1 ⟨y, by simp⟩) =
      (Homeomorph.smul γ) ∘ ((A.chart x).source.domRestrict (A.chart x)) ∘
        (Set.inclusion (show (U : Set X) ⊆ (A.chart x).source from inf_le_right)) :=
    funext (fun y => hf ⟨y.1, y.2.1⟩)
  rw [eq]
  exact (Homeomorph.smul γ).isOpenEmbedding.comp ((A.chart x).isOpenEmbedding_restrict.comp
    (Opens.isOpenEmbedding_of_le (show U ≤ A.domain x from inf_le_right)))

end ModelCharts
end RicciFlowStacksProject.GermContinuation
end

/-! # Complete local model maps and their deck quotients -/

noncomputable section

open DifferentialGeometry Function Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlowStacksProject.CompleteModels

variable {E F A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace A] [TopologicalSpace B]
  {I : ModelWithCorners ℝ E A} {J : ModelWithCorners ℝ F B}
  {X M : Type*} [TopologicalSpace X] [ChartedSpace A X] [IsManifold I ∞ X]
  [T2Space X] [SigmaCompactSpace X] [TopologicalSpace M] [ChartedSpace B M]
  [IsManifold J ∞ M] [T2Space M]

/-- A tensor identity on each tangent space of the original map. -/
def preservesMetric (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J M)
    (p : X → M) : Prop :=
  ∀ (x : X) (v w : TangentSpace I x),
    h.inner (p x) (mfderiv I J p x v) (mfderiv I J p x w) = g.inner x v w

/-- Once a developing local isometry into a simply connected model exists, a
complete connected source maps isometrically onto the whole model. -/
theorem developing_is_global [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [J.Boundaryless]
    [ConnectedSpace X] [SimplyConnectedSpace M]
    (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J M)
    (hg : RiemannianMetricComplete g) {p : X → M}
    (hp : IsLocalDiffeomorph I J ∞ p) (hmetric : preservesMetric g h p) :
    ∃ e : X ≃ₘ⟮I, J⟯ M, (∀ x, e x = p x) ∧ Diffeomorph.pullbackMetricCross h e = g ∧
      ∀ x y, riemannianEDistOf g x y = riemannianEDistOf h (p x) (p y) := by
  have : LocallyPathConnectedSpace B := J.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace B M
  obtain ⟨hc, _⟩ := isCoveringMap_of_isLocalIsometry g h hg hp hmetric
  let e := hp.diffeomorphOfBijective hc.bijective_of_simplyConnected
  have he : Diffeomorph.pullbackMetricCross h e = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    exact (Diffeomorph.pullbackMetricCross_inner h e x v w).trans (hmetric x v w)
  refine ⟨e, fun _ => rfl, he, fun x y => ?_⟩
  rw [← he]
  exact riemannianEDistOf_pullbackMetricCross h e x y

omit [SigmaCompactSpace X] [T2Space M] in
/-- A deck map is an isometry for the given metric. The chain rule applied
to p ∘ γ = p controls the two derivatives in the metric pullback. -/
theorem deck_preserves_distance (g : SmoothRiemannianMetric I X)
    (h : SmoothRiemannianMetric J M) {p : X → M} (hp : IsLocalDiffeomorph I J ∞ p)
    (hmetric : preservesMetric g h p) (γ : coveringDeckGroup p) :
    ∀ x y, riemannianEDistOf g (γ • x) (γ • y) = riemannianEDistOf g x y := by
  let F := coveringDeckGroupDiffeomorph hp γ
  have hcomp : p ∘ F = p := funext (coveringDeckGroup_map γ)
  have hder (x : X) :
      mfderiv I J p (F x) ∘L mfderiv I I (F : X → X) x = mfderiv I J p x := by
    have ht := mfderiv_comp x (hp.contMDiff.mdifferentiableAt (by simp))
      (F.contMDiff.mdifferentiableAt (by simp))
    rw [hcomp] at ht
    exact ht.symm
  have he : Diffeomorph.pullbackMetricCross g F = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Diffeomorph.pullbackMetricCross_inner, ← hmetric (F x), ← hmetric x]
    have hv := congrArg (fun L => L v) (hder x)
    have hw := congrArg (fun L => L w) (hder x)
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    rw [hv, hw, show p (F x) = p x from congrFun hcomp x]
  intro x y
  have hd := riemannianEDistOf_pullbackMetricCross g F x y
  rw [he] at hd
  exact hd.symm

/-- A complete simply connected model mapping locally isometrically into a
connected manifold covers it. Its deck group acts freely and properly, its
orbits are exactly the fibers, and the resulting quotient is the given manifold. -/
theorem quotient_from_model [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [J.Boundaryless]
    [SimplyConnectedSpace X] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J M)
    (hg : RiemannianMetricComplete g) {p : X → M}
    (hp : IsLocalDiffeomorph I J ∞ p) (hmetric : preservesMetric g h p) :
    IsCoveringMap p ∧ Surjective p ∧
      (∀ γ : coveringDeckGroup p, ∀ x : X, γ • x = x → γ = 1) ∧
      ProperlyDiscontinuousSMul (coveringDeckGroup p) X ∧
      (∀ x y, p x = p y ↔ ∃ γ : coveringDeckGroup p, γ • x = y) ∧
      (∀ γ : coveringDeckGroup p, ∀ x y,
        riemannianEDistOf g (γ • x) (γ • y) = riemannianEDistOf g x y) ∧
      ∃ q : MulAction.orbitRel.Quotient (coveringDeckGroup p) X ≃ₜ M,
        ∀ x, q (Quotient.mk'' x) = p x := by
  have : LocallyPathConnectedSpace A := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace A X
  obtain ⟨hc, hsurj⟩ := isCoveringMap_of_isLocalIsometry g h hg hp hmetric
  refine ⟨hc, hsurj, coveringDeckGroup_eq_one_of_apply_eq hc,
    coveringDeckGroup_properlyDiscontinuousSMul hc hsurj, ?_,
    deck_preserves_distance g h hp hmetric, coveringDeckGroupQuotientHomeomorph hc hsurj,
    coveringDeckGroupQuotientHomeomorph_apply hc hsurj⟩
  intro x y
  exact eq_comm.trans (coveringDeckGroup_apply_eq_iff hc)


/-- The quotient by the actual deck action carries its usual smooth structure.
The quotient metric pulls back to g on the model and corresponds to h under
the diffeomorphism sending [x] to p(x). -/
def SmoothOrbitMetric (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J M)
    {p : X → M} (hp : IsLocalDiffeomorph I J ∞ p)
    (hc : IsQuotientCoveringMap p (coveringDeckGroup p))
    (hd : ProperlyDiscontinuousSMul (coveringDeckGroup p) X) : Prop :=
  let _ : LocallyCompactSpace A := I.locallyCompactSpace
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace A X
  let _ := hc.isCancelSMul
  let _ := hd
  let _ : ContMDiffConstSMul I ∞ (coveringDeckGroup p) X := ⟨coveringDeckGroup_contMDiff hp⟩
  let Q := MulAction.orbitRel.Quotient (coveringDeckGroup p) X
  ∃ e : Q ≃ₘ⟮I, J⟯ M, (∀ x, e (Quotient.mk'' x) = p x) ∧
    ∃ k : SmoothRiemannianMetric I Q, RiemannianMetricComplete k ∧
      Diffeomorph.pullbackMetricCross h e = k ∧
      localPullMetric k Quotient.mk'' (GC.Geometry.isLocalDiffeomorph_orbitMk I (coveringDeckGroup p) X) = g

/-- Construct the smooth quotient and prove completeness and both metric identities. -/
theorem smooth_quotient_from_model [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [J.Boundaryless]
    [SimplyConnectedSpace X] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J M)
    (hg : RiemannianMetricComplete g) {p : X → M}
    (hp : IsLocalDiffeomorph I J ∞ p) (hi : preservesMetric g h p) :
    ∃ hc hd, SmoothOrbitMetric g h hp hc hd := by
  have : LocallyPathConnectedSpace A := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace A X
  obtain ⟨hcov, hsurj⟩ := isCoveringMap_of_isLocalIsometry g h hg hp hi
  let hc := isQuotientCoveringMap_coveringDeckGroup hcov hsurj
  let hd := coveringDeckGroup_properlyDiscontinuousSMul hcov hsurj
  refine ⟨hc, hd, ?_⟩
  let _ : LocallyCompactSpace A := I.locallyCompactSpace
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace A X
  let _ := hc.isCancelSMul
  let _ : ContMDiffConstSMul I ∞ (coveringDeckGroup p) X := ⟨coveringDeckGroup_contMDiff hp⟩
  let Q := MulAction.orbitRel.Quotient (coveringDeckGroup p) X
  let q : X → Q := Quotient.mk''
  let hq := GC.Geometry.isLocalDiffeomorph_orbitMk I (coveringDeckGroup p) X
  let e := hc.orbitRelQuotientDiffeomorph hp
  let k := Diffeomorph.pullbackMetricCross h e
  have hcomp : (e : Q → M) ∘ q = p := funext (hc.orbitRelQuotientDiffeomorph_apply hp)
  have hmetric : localPullMetric k q hq = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have hder : mfderiv I J e (q x) ∘L mfderiv I I q x = mfderiv I J p x := by
      have ht := mfderiv_comp x (e.contMDiff.mdifferentiableAt (by simp))
        (hq.contMDiff.mdifferentiableAt (by simp))
      rw [hcomp] at ht
      exact ht.symm
    rw [localPullMetric_inner, Diffeomorph.pullbackMetricCross_inner]
    have hv := congrArg (fun L => L v) hder
    have hw := congrArg (fun L => L w) hder
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    rw [hv, hw, show e (q x) = p x from congrFun hcomp x]
    exact hi x v w
  refine ⟨e, hc.orbitRelQuotientDiffeomorph_apply hp, k, ?_, rfl, hmetric⟩
  exact RiemannianMetricComplete.of_coveringMap_localPullMetric g k hq
    (GC.Geometry.isCoveringMap_orbitMk (coveringDeckGroup p) X) Quotient.mk''_surjective hmetric hg

open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions GC.Geometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology

private local instance cylinderDimension : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
  ⟨by simp⟩

/-- The complete product atlas of a closed, connected three-manifold supplies
the map itself. The quotient carries the metric in that given atlas. -/
theorem spherical_product_atlas_is_quotient
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (h : SmoothRiemannianMetric (𝓡 3) N) (hcomplete : DifferentialGeometry.RiemannianMetricComplete h)
    (atlas : ModelAtlas h sphericalProductModelMetric) :
    ∃ (p : SpatialNeckCylinder → N) (hp : IsLocalDiffeomorph SpatialNeckCylinderModel (𝓡 3) ∞ p),
      preservesMetric sphericalProductModelMetric h p ∧
      ∃ hc hd, SmoothOrbitMetric sphericalProductModelMetric h hp hc hd := by
  let : SimplyConnectedSpace SpatialNeckCylinder := simplyConnectedSpace_sphereTwo_prod_real
  obtain ⟨p, hp, hmetric⟩ := SphericalProduct.exists_developing_of_modelAtlas h hcomplete atlas
  exact ⟨p, hp, hmetric, smooth_quotient_from_model sphericalProductModelMetric h
    sphericalProductModel_complete hp hmetric⟩

end RicciFlowStacksProject.CompleteModels
end

/-! # A complete simply connected metric atlas develops isometrically onto its model -/
noncomputable section
open DifferentialGeometry TopCat Filter Set
open scoped Manifold ContDiff Topology
open RicciFlowStacksProject.GermContinuation
namespace RicciFlowStacksProject.MetricDevelopment
universe u
variable {E F A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace A] [TopologicalSpace B]
  {I : ModelWithCorners ℝ E A} {J : ModelWithCorners ℝ F B}
  {X Y Γ : Type u} [TopologicalSpace X] [ChartedSpace A X] [IsManifold I ∞ X]
  [TopologicalSpace Y] [ChartedSpace B Y] [IsManifold J ∞ Y] [Group Γ] [MulAction Γ Y]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] in
theorem inner_of_same_germ (h : SmoothRiemannianMetric J Y) {f q : X → Y} {x : X}
    (eq : f =ᶠ[𝓝 x] q) (v w : TangentSpace I x) :
    h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) =
    h.inner (q x) (mfderiv I J q x v) (mfderiv I J q x w) := by
  rw [eq.mfderiv_eq (I := I) (I' := J)]
  suffices ∀ (a b : Y), a = b → ∀ u z : TangentSpace J b,
      h.inner a (tangentSpaceCast J b a u) (tangentSpaceCast J b a z) = h.inner b u z from
    this (f x) (q x) eq.self_of_nhds _ _
  rintro _ _ rfl
  exact fun _ _ => rfl

/-- Local metric charts and the acting symmetries preserve their metric
tensors and are smooth local diffeomorphisms. -/
structure IsometricAtlas (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J Y)
    (charts : ModelCharts (TopCat.of X) Γ Y) : Prop where
  chart_local : ∀ a x, x ∈ (charts.chart a).source →
    IsLocalDiffeomorphAt I J ∞ (charts.chart a) x
  chart_metric : ∀ a x, x ∈ (charts.chart a).source → ∀ v w : TangentSpace I x,
    h.inner (charts.chart a x) (mfderiv I J (charts.chart a) x v)
      (mfderiv I J (charts.chart a) x w) = g.inner x v w
  action_local : ∀ γ : Γ, IsLocalDiffeomorph J J ∞ (fun y : Y => γ • y)
  action_metric : ∀ (γ : Γ) (y : Y) (v w : TangentSpace J y),
    h.inner (γ • y) (mfderiv J J (fun z : Y => γ • z) y v)
      (mfderiv J J (fun z : Y => γ • z) y w) = h.inner y v w

omit [FiniteDimensional ℝ E] in
/-- Starting with isometric charts whose overlaps are locally model symmetries,
the developed map preserves the specified metric at every point. -/
theorem develop_isometrically [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J Y)
    (charts : ModelCharts (TopCat.of X) Γ Y) (atlas : IsometricAtlas g h charts) (a : X) :
    ∃ f : X → Y, f =ᶠ[𝓝 a] (charts.chart a) ∧ IsLocalDiffeomorph I J ∞ f ∧
      CompleteModels.preservesMetric g h f := by
  obtain ⟨s, init, _⟩ := charts.developing_map a
  let f : X → Y := fun x => s.1 ⟨x, by simp⟩
  have initial : f =ᶠ[𝓝 a] (charts.chart a) := by
    obtain ⟨W, ha, i, j, eq⟩ := (sections charts.localMaps).germ_eq a (by simp) _ _ _ init
    filter_upwards [W.isOpen.mem_nhds ha] with x hx
    have hx' := congrArg (fun t : (sections charts.localMaps).obj (.op W) => t.1 ⟨x,hx⟩) eq
    change f x = (1 : Γ) • charts.chart a x at hx'
    simpa only [one_smul] using hx'
  have localData (x : X) : IsLocalDiffeomorphAt I J ∞ f x ∧ ∀ v w : TangentSpace I x,
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g.inner x v w := by
    obtain ⟨γ, W, hx, _, he⟩ := s.2 x ⟨x, by simp⟩ (charts.atCenter x)
    let ψ : Y → Y := fun y => γ • y
    let c := (charts.chart x : X → Y)
    have eq : f =ᶠ[𝓝 x] ψ ∘ c := by
      filter_upwards [W.isOpen.mem_nhds hx] with y hy
      exact he ⟨y, hy⟩
    have lc := atlas.chart_local x x (charts.atCenter x)
    have la := atlas.action_local γ (c x)
    refine ⟨DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_eventuallyEq
      eq (lc.comp J Y la), fun v w => ?_⟩
    rw [inner_of_same_germ h eq, mfderiv_comp x (la.mdifferentiableAt (by simp))
      (lc.mdifferentiableAt (by simp))]
    exact (atlas.action_metric γ (c x) _ _).trans (atlas.chart_metric x x (charts.atCenter x) v w)
  exact ⟨f,initial,fun x => (localData x).1,fun x => (localData x).2⟩

/-- The isometry onto the entire simply connected model comes from the
chosen initial chart and pulls back its metric to the specified complete one. -/
theorem complete_atlas_isometry [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [T2Space X] [SigmaCompactSpace X] [SimplyConnectedSpace Y] [T2Space Y]
    [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [J.Boundaryless]
    (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J Y)
    (complete : RiemannianMetricComplete g) (charts : ModelCharts (TopCat.of X) Γ Y)
    (atlas : IsometricAtlas g h charts) (a : X) :
    ∃ e : X ≃ₘ⟮I, J⟯ Y, (e : X → Y) =ᶠ[𝓝 a] (charts.chart a) ∧
      Diffeomorph.pullbackMetricCross h e = g ∧
      ∀ x y, riemannianEDistOf g x y = riemannianEDistOf h (e x) (e y) := by
  obtain ⟨f, initial, localMap, metric⟩ := develop_isometrically g h charts atlas a
  obtain ⟨e, agrees, pullback, distance⟩ := CompleteModels.developing_is_global g h complete localMap metric
  have eEq : (e : X → Y) =ᶠ[𝓝 a] f := Eventually.of_forall agrees
  refine ⟨e, eEq.trans initial, pullback, fun x y => ?_⟩
  simpa only [agrees] using distance x y

end RicciFlowStacksProject.MetricDevelopment
end

/-! # Develop the model atlas carried by a Riemannian metric

Only the extension of local isometry germs on the target model is needed.
The coordinate charts and all of their changes of coordinates are constructed
from the native metric atlas.
-/
noncomputable section
open DifferentialGeometry Filter Set TopCat
open scoped Topology ContDiff Manifold
open RicciFlowStacksProject.GermContinuation
namespace RicciFlowStacksProject.MetricDevelopment
universe u
variable {E F A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace A] [TopologicalSpace B]
  {I : ModelWithCorners ℝ E A} {J : ModelWithCorners ℝ F B}
  {X Y Γ : Type u} [TopologicalSpace X] [ChartedSpace A X] [IsManifold I ∞ X]
  [TopologicalSpace Y] [ChartedSpace B Y] [IsManifold J ∞ Y] [Group Γ] [MulAction Γ Y]

/-- A partial diffeomorphism is isometric on its source. -/
def isometricPatch (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J Y)
    (e : PartialDiffeomorph I J X Y ∞) : Prop :=
  ∀ x ∈ e.source, ∀ v w : TangentSpace I x,
    h.inner (e x) (mfderiv I J e x v) (mfderiv I J e x w) = g.inner x v w

omit [FiniteDimensional ℝ E] in
theorem isometricPatch.symm {g : SmoothRiemannianMetric I X} {h : SmoothRiemannianMetric J Y}
    {e : PartialDiffeomorph I J X Y ∞} (isom : isometricPatch g h e) :
    isometricPatch h g e.symm := by
  intro y hy v w
  let f : Y → Y := (e : X → Y) ∘ (e.symm : Y → X)
  have eq : f =ᶠ[𝓝 y] id := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact e.right_inv hz
  have metric : h.inner (f y) (mfderiv J J f y v) (mfderiv J J f y w) = h.inner y v w := by
    rw [eq.mfderiv_eq (I := J) (I' := J), mfderiv_id]
    have cast (a b : Y) (hab : a = b) (c d : TangentSpace J b) :
        h.inner a (tangentSpaceCast J b a c) (tangentSpaceCast J b a d) = h.inner b c d := by
      subst b
      rfl
    exact cast (f y) y eq.self_of_nhds v w
  have ch : mfderiv J J f y = mfderiv I J (e : X → Y) (e.symm y) ∘L
      mfderiv J I (e.symm : Y → X) y :=
    mfderiv_comp y (e.mdifferentiableAt (by simp) (e.map_target hy))
      (e.symm.mdifferentiableAt (by simp) hy)
  rw [ch] at metric
  exact (isom (e.symm y) (e.map_target hy) _ _).symm.trans metric

variable {D C : Type*} {Z : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace C]
  {K : ModelWithCorners ℝ D C} [TopologicalSpace Z] [ChartedSpace C Z] [IsManifold K ∞ Z]

omit [FiniteDimensional ℝ E] in
theorem isometricPatch.trans {g : SmoothRiemannianMetric I X} {h : SmoothRiemannianMetric J Y}
    {k : SmoothRiemannianMetric K Z} {e : PartialDiffeomorph I J X Y ∞}
    {d : PartialDiffeomorph J K Y Z ∞} (he : isometricPatch g h e) (hd : isometricPatch h k d) :
    isometricPatch g k (e.trans d) := by
  intro x hx v w
  change k.inner (d (e x)) (mfderiv I K ((d : Y → Z) ∘ e) x v)
    (mfderiv I K ((d : Y → Z) ∘ e) x w) = _
  have ch : mfderiv I K ((d : Y → Z) ∘ (e : X → Y)) x =
      mfderiv J K (d : Y → Z) (e x) ∘L mfderiv I J (e : X → Y) x :=
    mfderiv_comp x (d.mdifferentiableAt (by simp) hx.2) (e.mdifferentiableAt (by simp) hx.1)
  rw [ch]
  exact (hd (e x) hx.2 _ _).trans (he x hx.1 v w)

/-- Global model symmetries preserve the metric, realize every germ of a local
isometry, and are distinguished by their germs. This condition concerns the model alone. -/
structure ModelSymmetries (Γ : Type u) [Group Γ] [MulAction Γ Y]
    (h : SmoothRiemannianMetric J Y) : Prop where
  localMap : ∀ γ : Γ, IsLocalDiffeomorph J J ∞ (fun y : Y => γ • y)
  metric : ∀ (γ : Γ) (y : Y) (v w : TangentSpace J y),
    h.inner (γ • y) (mfderiv J J (fun z : Y => γ • z) y v)
      (mfderiv J J (fun z : Y => γ • z) y w) = h.inner y v w
  extendsGerm : ∀ e : PartialDiffeomorph J J Y Y ∞, isometricPatch h h e →
    ∀ y ∈ e.source, ∃ γ : Γ, (e : Y → Y) =ᶠ[𝓝 y] (fun z => γ • z)
  effective : ∀ (γ δ : Γ) (y : Y), (fun z : Y => γ • z) =ᶠ[𝓝 y] (fun z => δ • z) → γ = δ

omit [FiniteDimensional ℝ E] in
/-- Choose a connected chart inside each supplied metric patch. Each overlap
is a composition of the supplied patch and the inverse of its neighbor. -/
theorem charts_of_metric_atlas [LocallyConnectedSpace X]
    (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J Y)
    (atlas : GC.Geometry.ModelAtlas g h) (model : ModelSymmetries Γ h) :
    ∃ charts : ModelCharts (TopCat.of X) Γ Y, IsometricAtlas g h charts := by
  choose e center metric using atlas
  let U (a : X) := connectedComponentIn (e a).target a
  let c (a : X) := (e a).symm.toOpenPartialHomeomorph.restrOpen (U a)
    ((e a).open_target.connectedComponentIn)
  have source (a : X) : (c a).source = U a := inter_eq_right.mpr (connectedComponentIn_subset _ _)
  let charts : ModelCharts (TopCat.of X) Γ Y := {
    chart := c
    atCenter a := source a ▸ mem_connectedComponentIn (center a)
    connected a := source a ▸ isPreconnected_connectedComponentIn
    overlap := by
      intro a b x hxA hxB
      have ha : x ∈ (e a).target := hxA.1
      have hb : x ∈ (e b).target := hxB.1
      let d := (e b).trans (e a).symm
      have H : isometricPatch h h d :=
        isometricPatch.trans (metric b) (isometricPatch.symm (metric a))
      have hd : (e b).symm x ∈ d.source := by
        refine ⟨(e b).map_target hb, ?_⟩
        change (e b) ((e b).symm x) ∈ (e a).target
        have r : (e b) ((e b).symm x) = x := (e b).right_inv hb
        rwa [r]
      obtain ⟨γ, eq⟩ := model.extendsGerm d H _ hd
      refine ⟨γ, ?_⟩
      have comp := eq.comp_tendsto ((e b).symm.toOpenPartialHomeomorph.continuousAt hb)
      filter_upwards [comp, (e b).open_target.mem_nhds hb] with z hz hzb
      change (e a).symm ((e b) ((e b).symm z)) = γ • (e b).symm z at hz
      have r : (e b) ((e b).symm z) = z := (e b).right_inv hzb
      rw [r] at hz
      exact hz
    effective := model.effective }
  refine ⟨charts, ?_, ?_, model.localMap, model.metric⟩
  · exact fun a x hx => (e a).symm.isLocalDiffeomorphAt I J ∞ hx.1
  · exact fun a x hx => isometricPatch.symm (metric a) x hx.1

/-- A complete simply connected metric locally modelled on Y is globally
isometric to Y once local metric symmetries of Y extend on Y. -/
theorem metric_atlas_isometry [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [T2Space X] [SigmaCompactSpace X] [SimplyConnectedSpace Y] [T2Space Y]
    [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [J.Boundaryless]
    (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J Y)
    (atlas : GC.Geometry.CompleteModelAtlas g h) (model : ModelSymmetries Γ h) :
    ∃ e : X ≃ₘ⟮I, J⟯ Y, Diffeomorph.pullbackMetricCross h e = g ∧
      ∀ x y, riemannianEDistOf g x y = riemannianEDistOf h (e x) (e y) := by
  obtain ⟨charts, hc⟩ := charts_of_metric_atlas g h atlas.2 model
  obtain ⟨e, _, he, hd⟩ := complete_atlas_isometry g h atlas.1 charts hc (Classical.arbitrary X)
  exact ⟨e, he, hd⟩

end RicciFlowStacksProject.MetricDevelopment
end

/-! # From a complete metric atlas to the actual model covering -/
noncomputable section
open DifferentialGeometry Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.Topology
open RicciFlowStacksProject.GermContinuation
namespace RicciFlowStacksProject.MetricDevelopment
universe u
variable {E F A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace A] [TopologicalSpace B]
  {I : ModelWithCorners ℝ E A} {J : ModelWithCorners ℝ F B}
  {X Y Γ : Type u} [TopologicalSpace X] [ChartedSpace A X] [IsManifold I ∞ X]
  [TopologicalSpace Y] [ChartedSpace B Y] [IsManifold J ∞ Y] [Group Γ] [MulAction Γ Y]
  {Z : Type u} [TopologicalSpace Z] [ChartedSpace A Z] [IsManifold I ∞ Z]

omit [FiniteDimensional ℝ E] in
/-- Pull an atlas through a local isometry, using a local inverse of the
projection on each patch. No global inverse is needed. -/
theorem lift_metric_atlas (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J Y)
    (k : SmoothRiemannianMetric I Z) (atlas : GC.Geometry.ModelAtlas g h) {p : Z → X}
    (localMap : IsLocalDiffeomorph I I ∞ p) (metric : CompleteModels.preservesMetric k g p) :
    GC.Geometry.ModelAtlas k h := by
  intro z
  obtain ⟨d, hz, eq⟩ := localMap z
  have hd : isometricPatch k g d := by
    intro y hy v w
    have eqn : (d : Z → X) =ᶠ[𝓝 y] p := by
      filter_upwards [d.open_source.mem_nhds hy] with t ht
      exact (eq ht).symm
    exact (inner_of_same_germ g eqn v w).trans (metric y v w)
  obtain ⟨e, hx, he⟩ := atlas (p z)
  refine ⟨e.trans d.symm, ⟨hz, ?_⟩, isometricPatch.trans he hd.symm⟩
  change d z ∈ e.target
  rwa [← eq hz]

/-- The original metric atlas produces an actual local Riemannian isometry
from the whole simply connected model to the given connected manifold. -/
theorem cover_from_metric_atlas [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [J.Boundaryless]
    [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X] [T2Space Y] [SimplyConnectedSpace Y]
    (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J Y)
    (atlas : GC.Geometry.CompleteModelAtlas g h) (model : ModelSymmetries Γ h) :
    ∃ p : Y → X, IsCoveringMap p ∧ Function.Surjective p ∧
      IsLocalDiffeomorph J I ∞ p ∧ CompleteModels.preservesMetric h g p := by
  let : LocallyPathConnectedSpace A := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace A X
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let : SemilocallySimplyConnectedSpace X := manifold_semilocallySimplyConnectedSpace (I := I)
  let : Inhabited X := ⟨Classical.arbitrary X⟩
  let : SecondCountableTopology A := ModelWithCorners.secondCountableTopology I
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact A X
  let U := UniversalCover X
  let : LocallyPathConnectedSpace U := ChartedSpace.locallyPathConnectedSpace A U
  let k := UniversalCover.liftedMetric (I := I) g
  let q : U → X := UniversalCover.proj
  have hq : IsLocalDiffeomorph I I ∞ q := UniversalCover.proj_localDiffeo (I := I) (M := X)
  have qm : CompleteModels.preservesMetric k g q := by
    intro x v w
    change g.inner (q x) (mfderiv I I UniversalCover.proj x v)
      (mfderiv I I UniversalCover.proj x w) = _
    rw [(UniversalCover.hasMFDerivAt_proj (I := I) (M := X) x).mfderiv]
    rfl
  have ha : GC.Geometry.CompleteModelAtlas k h :=
    ⟨UniversalCover.liftedMetric_complete g atlas.1, lift_metric_atlas g h k atlas.2 hq qm⟩
  obtain ⟨e, he, _⟩ := metric_atlas_isometry k h ha model
  have forward : isometricPatch k h e.toPartialDiffeomorph := by
    intro x _ v w
    exact (Diffeomorph.pullbackMetricCross_inner h e x v w).symm.trans
      (congrArg (fun m : SmoothRiemannianMetric I U => m.inner x v w) he)
  let p := q ∘ e.symm
  have cover : IsCoveringMap p := (UniversalCover.proj_isCoveringMap (X := X)).comp_homeomorph e.symm.toHomeomorph
  have ontoQ : Function.Surjective q := fun x =>
    ⟨⟨x, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath default x)⟩, rfl⟩
  have onto : Function.Surjective p := ontoQ.comp e.symm.surjective
  have lp : IsLocalDiffeomorph J I ∞ (q ∘ (e.symm : Y → U)) :=
    fun y => (e.symm.isLocalDiffeomorph y).comp I X (g := q) (hq _)
  refine ⟨p, cover, onto, lp, ?_⟩
  intro y v w
  have chain : mfderiv J I p y = mfderiv I I q (e.symm y) ∘L mfderiv J I e.symm y :=
    mfderiv_comp y ((hq _).mdifferentiableAt (by simp)) (e.symm.mdifferentiable (by simp) y)
  rw [chain]
  exact (qm _ _ _).trans (forward.symm y (Set.mem_univ y) v w)

/-- The metric descended to the orbit space pulls back to the specified model
metric, and the diffeomorphism to the original manifold identifies the two metrics. -/
theorem metric_atlas_quotient [FiniteDimensional ℝ F] [NeZero (Module.finrank ℝ E)]
    [NeZero (Module.finrank ℝ F)] [I.Boundaryless] [J.Boundaryless]
    [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X]
    [T2Space Y] [SigmaCompactSpace Y] [SimplyConnectedSpace Y]
    (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J Y)
    (atlas : GC.Geometry.CompleteModelAtlas g h) (model : ModelSymmetries Γ h)
    (completeModel : RiemannianMetricComplete h) :
    ∃ (p : Y → X) (hp : IsLocalDiffeomorph J I ∞ p), IsCoveringMap p ∧ Function.Surjective p ∧
      CompleteModels.preservesMetric h g p ∧
      (∀ (γ : coveringDeckGroup p) (y : Y), γ • y = y → γ = 1) ∧
      (∀ y z, p y = p z ↔ ∃ γ : coveringDeckGroup p, γ • y = z) ∧
      ∃ hc hd, CompleteModels.SmoothOrbitMetric h g hp hc hd := by
  obtain ⟨p, cover, onto, hp, metric⟩ := cover_from_metric_atlas g h atlas model
  obtain ⟨_, _, free, _, fibers, _, _⟩ :=
    CompleteModels.quotient_from_model h g completeModel hp metric
  exact ⟨p, hp, cover, onto, metric, free, fibers,
    CompleteModels.smooth_quotient_from_model h g completeModel hp metric⟩

end RicciFlowStacksProject.MetricDevelopment
end

/-! # The pieces as open subsets of the prime -/

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint Set
open scoped Manifold ContDiff

namespace RicciFlowStacksProject.GeometricPieces

universe u
variable {P : ConnectedClosedOrientedManifold.{u} 3} (D : GC.Topology.TorusDecomposition P)

local notation "Piece " j => D.carrier.pieceInterior (D.components.piece j)

/-- The point in the original prime represented by a point of a piece interior. -/
def pointInPrime (j : Fin D.components.count) (x : Piece j) : P.Carrier :=
  D.interiorDiffeomorph (⟨x.val, x.property.2⟩ : D.carrier.interior)

theorem pointInPrime_eq (j : Fin D.components.count) (x : Piece j) :
    pointInPrime D j x = D.reconstruction.val (D.boundary.quotientMap x.val) :=
  D.interiorDiffeomorph_apply _

private def innerPatch (j : Fin D.components.count) : TopologicalSpace.Opens D.carrier.interior :=
  ⟨Subtype.val ⁻¹' (D.components.piece j : Set D.carrier.Carrier),
    (D.components.piece j).isOpen.preimage continuous_subtype_val⟩

/-- An actual open region in the given prime, obtained by restoring the complement
of its torus seams. Its points are measured by the descended complete metric. -/
def region (j : Fin D.components.count) : TopologicalSpace.Opens P.Carrier :=
  ⟨Subtype.val '' (D.interiorDiffeomorph '' (innerPatch D j : Set D.carrier.interior)),
    D.interiorImage.isOpen.isOpenMap_subtype_val _
      (D.interiorDiffeomorph.toHomeomorph.isOpenMap _ (innerPatch D j).isOpen)⟩

theorem region_eq_image (j : Fin D.components.count) :
    (region D j : Set P.Carrier) =
      (D.reconstruction.val ∘ D.boundary.quotientMap) ''
        (Piece j : Set D.carrier.Carrier) := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x.val, ⟨hx, x.property⟩, (D.interiorDiffeomorph_apply x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    let w : D.carrier.interior := ⟨x, hx.2⟩
    exact ⟨_, ⟨w, hx.1, rfl⟩, D.interiorDiffeomorph_apply w⟩

private theorem region_mem_interior {j : Fin D.components.count} {y : P.Carrier}
    (hy : y ∈ region D j) : y ∈ D.interiorImage := by
  obtain ⟨z, _, rfl⟩ := hy
  exact z.property

private def regionToInterior (j : Fin D.components.count) (y : region D j) : D.interiorImage :=
  ⟨y.val, region_mem_interior D y.property⟩

private theorem region_preimage_mem (j : Fin D.components.count) (y : region D j) :
    D.interiorDiffeomorph.symm (regionToInterior D j y) ∈ innerPatch D j := by
  obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := y.property
  have eq : regionToInterior D j y = D.interiorDiffeomorph x := Subtype.ext hz.symm
  rwa [eq, D.interiorDiffeomorph.symm_apply_apply]

/-- Restrict the reconstruction diffeomorphism to one embedded open region. -/
def pieceChart (j : Fin D.components.count) : (Piece j) ≃ₘ⟮D.carrier.model, 𝓡 3⟯ region D j where
  toFun x := ⟨pointInPrime D j x, by
    exact ⟨_, ⟨⟨x.val,x.property.2⟩, x.property.1, rfl⟩, rfl⟩⟩
  invFun y :=
    let x := D.interiorDiffeomorph.symm (regionToInterior D j y)
    ⟨x.val, region_preimage_mem D j y, x.property⟩
  left_inv x := by
    apply Subtype.ext
    exact congrArg (fun z : D.carrier.interior => z.val) (D.interiorDiffeomorph.symm_apply_apply
      (⟨x.val,x.property.2⟩ : D.carrier.interior))
  right_inv y := by
    apply Subtype.ext
    exact congrArg (fun z : D.interiorImage => z.val) (D.interiorDiffeomorph.apply_symm_apply (regionToInterior D j y))
  contMDiff_toFun := by
    have hinc : ContMDiff D.carrier.model D.carrier.model ∞
        (fun x : Piece j => (⟨x.val,x.property.2⟩ : D.carrier.interior)) :=
      (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtype_val
    exact (ContMDiff.subtypeVal_comp_iff _ _).mp
      ((contMDiff_subtype_val (U := D.interiorImage)).comp (D.interiorDiffeomorph.contMDiff.comp hinc))
  contMDiff_invFun := by
    have hinc : ContMDiff (𝓡 3) (𝓡 3) ∞ (regionToInterior D j) :=
      (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtype_val
    exact (ContMDiff.subtypeVal_comp_iff _ _).mp
      ((contMDiff_subtype_val (U := D.carrier.interior)).comp (D.interiorDiffeomorph.symm.contMDiff.comp hinc))

/-- The rebuilt regions partition the exact complement of the embedded cutting tori. -/
theorem regions_cover_and_disjoint :
    (⋃ j, (region D j : Set P.Carrier)) =
        (⋃ k, Set.range (D.reconstructionAtlas.torusInPrime D.reconstruction k))ᶜ ∧
      Pairwise (fun i j => Disjoint (region D i : Set P.Carrier) (region D j)) := by
  simp only [region_eq_image]
  exact ⟨D.iUnion_image_pieceInterior, fun _ _ hij => D.disjoint_image_pieceInterior hij⟩

instance regionSigmaCompact (j : Fin D.components.count) : SigmaCompactSpace (region D j) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen (𝓡 3) (region D j).isOpen)

private theorem component_of_open_partition {X A : Type*} [TopologicalSpace X]
    (O : A → Set X) (hop : ∀ i, IsOpen (O i)) (hcon : ∀ i, IsConnected (O i))
    (hd : Pairwise (fun i j => Disjoint (O i) (O j))) (j : A) {x : X} (hx : x ∈ O j) :
    connectedComponentIn (⋃ i, O i) x = O j := by
  let V := ⋃ b : {k : A // k ≠ j}, O b.val
  have hpart : (⋃ k, O k) = O j ∪ V := by
    ext y
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := mem_iUnion.mp hy
      by_cases h : k = j
      · subst k
        exact Or.inl hk
      · exact Or.inr (mem_iUnion.mpr ⟨⟨k,h⟩, hk⟩)
    · rintro (hu | hv)
      · exact mem_iUnion.mpr ⟨j,hu⟩
      · obtain ⟨b, hb⟩ := mem_iUnion.mp hv
        exact mem_iUnion.mpr ⟨b.val,hb⟩
  have hdis : Disjoint (O j) V := by
    rw [Set.disjoint_left]
    intro y hy hv
    obtain ⟨k, hk⟩ := mem_iUnion.mp hv
    exact Set.disjoint_left.mp (hd k.property.symm) hy hk
  rw [hpart]
  exact subset_antisymm
    (IsPreconnected.subset_left_of_subset_union (hop j) (isOpen_iUnion (fun i : {k : A // k ≠ j} => hop i.val))
      hdis (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩
      isPreconnected_connectedComponentIn)
    ((hcon j).isPreconnected.subset_connectedComponentIn hx subset_union_left)

/-- Every point off the tori belongs to one actual connected component of the
open complement. The equality is of subsets of the original prime. -/
theorem component_of_complement (j : Fin D.components.count) {x : P.Carrier}
    (hx : x ∈ region D j) :
    connectedComponentIn (⋃ k, range (D.reconstructionAtlas.torusInPrime D.reconstruction k))ᶜ x =
      (region D j : Set P.Carrier) := by
  rw [← (regions_cover_and_disjoint D).1]
  refine component_of_open_partition (fun i => (region D i : Set P.Carrier))
    (fun i => (region D i).isOpen) (fun i => ?_) (regions_cover_and_disjoint D).2 j hx
  apply isConnected_iff_connectedSpace.mpr
  exact (pieceChart D i).toHomeomorph.connectedSpace_iff.mp (D.components.interior_connected i)

/-- Transport the given local model and its complete metric to the open subset
of the prime itself, using the smooth structure inherited from that prime. -/
def geometryInPrime (j : Fin D.components.count) (G : D.carrier.InteriorGeometry (D.components.piece j)) :
    GC.Geometry.GeometricStructure (𝓡 3) (region D j) := by
  letI := Manifold.interiorChartedSpace D.carrier.model ∞ (M := Piece j)
  letI := Manifold.interiorIsManifold D.carrier.model ∞ (M := Piece j)
  exact G.pullback ((pieceChart D j).symm.trans (Manifold.interiorAtlasDiffeomorph D.carrier.model ∞))

/-- Every reconstructed region is nonempty, as each cut-piece interior is connected. -/
theorem region_nonempty (j : Fin D.components.count) : (region D j : Set P.Carrier).Nonempty := by
  obtain ⟨x⟩ := (D.components.interior_connected j).toNonempty
  exact ⟨(pieceChart D j x).val, (pieceChart D j x).property⟩

/-- Without a cutting torus the component is the entire prime. -/
theorem whole_prime_of_no_cuts (h : D.boundary.count = 0) (j : Fin D.components.count) :
    (region D j : Set P.Carrier) = univ := by
  have : IsEmpty (Fin D.boundary.count) := ⟨fun i => (Fin.cast h i).elim0⟩
  obtain ⟨x,hx⟩ := region_nonempty D j
  have he := component_of_complement D j hx
  simpa only [iUnion_of_empty, compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    using he.symm

/-- An empty torus family has exactly one (nonempty) geometric piece. -/
theorem one_region_of_no_cuts (h : D.boundary.count = 0) : D.components.count = 1 := by
  have hpos := D.components.count_pos
  by_contra hc
  have ht : 1 < D.components.count := by omega
  let i : Fin D.components.count := ⟨0,hpos⟩
  let j : Fin D.components.count := ⟨1,ht⟩
  have hij : i ≠ j := by intro he; exact Nat.zero_ne_one (congrArg Fin.val he)
  obtain ⟨x,hx⟩ := region_nonempty D j
  have hi : x ∈ (region D i : Set P.Carrier) := by
    rw [whole_prime_of_no_cuts D h i]
    trivial
  exact Set.disjoint_left.mp ((regions_cover_and_disjoint D).2 hij) hi hx

/-- Even for an unspecified cut, a finite fundamental group cannot contain the
image of the torus group; change basepoint to the one specified in the hypothesis. -/
theorem finite_fundamental_group_forbids_cuts
    (x₀ : P.Carrier) [Finite (FundamentalGroup P.Carrier x₀)]
    (inj : D.reconstructionAtlas.Incompressible D.reconstruction) :
    D.boundary.count = 0 := by
  by_contra h
  let i : Fin D.boundary.count := ⟨0, Nat.pos_of_ne_zero h⟩
  let T := D.reconstructionAtlas.torusInPrime D.reconstruction i
  let p : GC.Endpoint.Torus := (1, 1)
  have embed : Function.Injective (FundamentalGroup.map T p) := inj i p
  let changePoint := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (T p) x₀
  let f : Multiplicative ℤ × Multiplicative ℤ → FundamentalGroup P.Carrier x₀ :=
    changePoint ∘ (FundamentalGroup.map T p) ∘ GC.Topology.torusFundamentalGroup.symm
  have hf : Function.Injective f :=
    changePoint.injective.comp (embed.comp GC.Topology.torusFundamentalGroup.symm.injective)
  let := Finite.of_injective f hf
  exact not_finite (Multiplicative ℤ × Multiplicative ℤ)

/-- On a finite-fundamental-group prime there is a single region and it is the whole prime. -/
theorem finite_prime_has_one_region (x : P.Carrier) [Finite (FundamentalGroup P.Carrier x)]
    (hj : D.reconstructionAtlas.Incompressible D.reconstruction) :
    D.boundary.count = 0 ∧ D.components.count = 1 ∧
      ∀ j, (region D j : Set P.Carrier) = univ := by
  have hz := finite_fundamental_group_forbids_cuts D x hj
  exact ⟨hz, one_region_of_no_cuts D hz, whole_prime_of_no_cuts D hz⟩


/-- Forget the geometry, retaining the exact tori and reconstruction of a
geometrization certificate. All underlying data here agree definitionally. -/
def cutting (C : GeometricDecomposition P) : GC.Topology.TorusDecomposition P where
  carrier := C.carrier
  components := C.components
  boundary := C.boundary
  reconstructionAtlas := C.assembly
  reconstruction := C.reconstruction
  leftPiece := C.leftPiece
  rightPiece := C.rightPiece
  left_owned := C.left_owned
  right_owned := C.right_owned

local instance certifiedRegionSigma (C : GeometricDecomposition P) (j : Fin C.components.count) :
    SigmaCompactSpace (region (cutting C) j) := regionSigmaCompact (cutting C) j

/-- Read the Thurston model label in the boundaryless interior atlas. -/
def chosenModel (C : GeometricDecomposition P) (j : Fin C.components.count) : GC.Geometry.ThurstonModel := by
  letI := Manifold.interiorChartedSpace C.carrier.model ∞ (M := C.carrier.pieceInterior (C.components.piece j))
  letI := Manifold.interiorIsManifold C.carrier.model ∞ (M := C.carrier.pieceInterior (C.components.piece j))
  exact (C.geometry j).model

/-- Use the geometry delivered by the certificate on the actual open region. -/
def certifiedGeometry (C : GeometricDecomposition P) (j : Fin C.components.count) :
    GC.Geometry.GeometricStructure (𝓡 3) (region (cutting C) j) :=
  geometryInPrime (cutting C) j (C.geometry j)

/-- The full conclusion retains the model named by the same certificate. -/
theorem complete_component (C : GeometricDecomposition P) (j : Fin C.components.count) :
    ∃ g : GC.Geometry.GeometricStructure (𝓡 3) (region (cutting C) j),
      g.model = chosenModel C j ∧ ∀ x ∈ region (cutting C) j,
      connectedComponentIn (⋃ k, range (C.assembly.torusInPrime C.reconstruction k))ᶜ x =
        (region (cutting C) j : Set P.Carrier) := by
  exact ⟨certifiedGeometry C j, rfl, fun _ hx => component_of_complement (cutting C) j hx⟩

/-- The round metric itself supplies a complete spherical atlas via the identity. -/
def roundSphereGeometry : GC.Geometry.GeometricStructure (𝓡 3) standardThreeSphere.Carrier where
  model := .spherical
  metric := GC.Geometry.sphericalModelMetric
  complete := GC.Geometry.sphericalModel_complete
  atlas := by
    change GC.Geometry.ModelAtlas GC.Geometry.sphericalModelMetric GC.Geometry.sphericalModelMetric
    exact GC.Geometry.ModelAtlas.refl _
  hyperbolic_finite_volume := by intro h; cases h

/-- With the round sphere and its empty torus family, the component carrying
the spherical metric is literally the entire three-sphere. -/
theorem sphere_has_full_spherical_region :
    let P := standardThreeSphere
    let C := NoCuts.geometricDecomposition P roundSphereGeometry
    ∃ j : Fin C.components.count, (region (cutting C) j : Set P.Carrier) = univ ∧
      (certifiedGeometry C j).model = .spherical := by
  dsimp only
  let P := standardThreeSphere
  let C := NoCuts.geometricDecomposition P roundSphereGeometry
  let j : Fin C.components.count := ⟨0, C.components.count_pos⟩
  exact ⟨j, whole_prime_of_no_cuts (cutting C) rfl j, rfl⟩

end RicciFlowStacksProject.GeometricPieces
end

/-! # From the metric on an open hyperbolic piece to its quotient group -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Hyperbolic
open MeasureTheory Set Function
open scoped Manifold ContDiff Bundle ENNReal
open DifferentialGeometry.Hyperbolic (HUpper)
open ProjectiveOrthogonalGroup (PO)
open Riemannian.Topology (UniversalCover SemilocallySimplyConnectedSpace
  manifold_semilocallySimplyConnectedSpace)

namespace RicciFlowStacksProject.GeometricPieces.HyperbolicQuotient

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private local instance subgroupAction (Γ : Subgroup (PO 3 1)) : MulAction Γ (HUpper 3) :=
  EquivariantMap.subAction (Nat.le_add_left 1 2) Γ

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E₃ N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]

/-- Projection to the specified metric on the open piece is a smooth local isometry,
and two points upstairs have the same image exactly when a deck map joins them. -/
def isometricProjection (g : SmoothRiemannianMetric (𝓡 3) N) (Γ : Subgroup (PO 3 1))
    (e : MulAction.orbitRel.Quotient Γ (HUpper 3) ≃ₜ N) : Prop :=
  let p := e ∘ Quotient.mk (MulAction.orbitRel Γ (HUpper 3))
  IsCoveringMap p ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p ∧
  (∀ x y, p x = p y ↔ ∃ γ : Γ, γ • x = y) ∧
  ∀ (x : HUpper 3) (v w : TangentSpace (𝓡 3) x),
    g.inner (p x) (mfderiv (𝓡 3) (𝓡 3) p x v) (mfderiv (𝓡 3) (𝓡 3) p x w) =
      Hyperboloid.riemannianMetric.inner ((Hyperboloid.hUpperDiffeomorph 3) x)
        (mfderiv (𝓡 3) (𝓡 3) (Hyperboloid.hUpperDiffeomorph 3) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Hyperboloid.hUpperDiffeomorph 3) x w)

/-- The group acts on curvature-minus-one hyperbolic space, and the projection
from this model measures exactly the metric of the given piece. -/
def quotientPresentation (g : SmoothRiemannianMetric (𝓡 3) N) (o : N)
    (Γ : Subgroup (PO 3 1)) : Prop :=
  DiscreteTopology Γ ∧ IsCancelSMul Γ (HUpper 3) ∧ ProperlyDiscontinuousSMul Γ (HUpper 3) ∧
    Nonempty (FundamentalGroup N o ≃* Γ) ∧ HasFundamentalDomain Γ (PO 3 1) ∧
    covolume Γ (PO 3 1) < ⊤ ∧
    ∃ e : MulAction.orbitRel.Quotient Γ (HUpper 3) ≃ₜ N, isometricProjection g Γ e

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The complete local atlas and finite volume give a discrete, free finite-covolume
group and its marked projection, with no developing map assumed. -/
theorem quotient_of_complete_hyperbolic_piece (G : GC.Geometry.GeometricStructure (𝓡 3) N)
    (model : G.model = .hyperbolic) (o : N) : ∃ Γ, quotientPresentation G.metric o Γ := by
  classical
  let g := G.metric
  have κ : (-1 : ℝ) < 0 := by norm_num
  have sec := (GC.Geometry.hasConstantSectionalCurvature_iff g (-1)).mp
    (GC.Geometry.hasConstantSectionalCurvature_of_hasThurstonAtlas_hyperbolic (model ▸ G.atlas))
  let _ : Inhabited N := ⟨o⟩
  let _ : LocallyPathConnectedSpace E₃ := (𝓡 3).toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace E₃ N
  let _ : SemilocallySimplyConnectedSpace N := manifold_semilocallySimplyConnectedSpace (I := 𝓡 3)
  let _ : SecondCountableTopology E₃ := ModelWithCorners.secondCountableTopology (𝓡 3)
  let _ : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact E₃ N
  let g₁ := scaleMetric (-(-1 : ℝ)) (neg_pos.mpr κ) g
  let lift := UniversalCover.liftedMetric (I := 𝓡 3) g₁
  have complete : RiemannianMetricComplete lift := UniversalCover.liftedMetric_complete g₁ (G.complete.scaleMetric _ _)
  let _ : IsManifold (𝓡 3) 1 (UniversalCover N) :=
    IsManifold.of_le (I := 𝓡 3) (M := UniversalCover N) (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace (UniversalCover N) := Manifold.metrizableSpace (𝓡 3) _
  let _ : T3Space (UniversalCover N) := inferInstance
  let _ : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : UniversalCover N → Type _) := ⟨lift.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E₃ (TangentSpace (𝓡 3) : UniversalCover N → Type _) :=
    ⟨⟨lift.inner, lift.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace (UniversalCover N) := EMetricSpace.ofRiemannianMetric (𝓡 3) _
  let _ : PseudoEMetricSpace (UniversalCover N) := (EMetricSpace.ofRiemannianMetric (𝓡 3) (UniversalCover N)).toPseudoEMetricSpace
  let _ : CompleteSpace (UniversalCover N) := complete.complete
  let V := TangentSpace (𝓡 3) (UniversalCover.basePoint (X := N))
  let b : OrthonormalBasis (Fin 3) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr finrank_euclideanSpace_fin)
  let frame := b.repr.symm
  let ρ := normalizedUniversalCoverDeckRepresentation g G.complete (-1) κ o sec frame
  let projective := Hyperboloid.projectiveOrthogonalGroupEquiv 2
  let σ := (projective : (Hyperboloid E₃ ≃ᵢ Hyperboloid E₃) →* PO 3 1).comp ρ
  have discrete : IsDiscrete (SetLike.coe σ.range) :=
    (exists_normalizedUniversalCoverThinRegionCharts g G.complete (-1) κ o sec frame).choose
  let _ : DiscreteTopology σ.range := isDiscrete_iff_discreteTopology.mp discrete
  have free := isCancelSMul_projective_range_normalizedUniversalCoverDeckRepresentation
    g G.complete (-1) κ o sec frame
  have inj := projective.injective.comp
    (normalizedUniversalCoverDeckRepresentation_injective g G.complete (-1) κ o sec frame)
  obtain ⟨domain, volume⟩ := hasFundamentalDomain_and_covolume_ne_top_normalized_universal_cover
    g G.complete (-1) κ o sec (G.hyperbolic_finite_volume model) frame
  let e := normalizedUniversalCoverProjectiveQuotientHomeomorph g G.complete (-1) κ o sec frame
  have projection : e ∘ Quotient.mk (MulAction.orbitRel σ.range (HUpper 3)) =
      normalizedUniversalCoverProjection g G.complete (-1) κ o sec frame :=
    funext (normalizedUniversalCoverProjectiveQuotientHomeomorph_apply_mk g G.complete (-1) κ o sec frame)
  refine ⟨σ.range, inferInstance, free,
    OrbifoldCompactness.properlyDiscontinuous_subAction (Nat.le_add_left 1 2) _ discrete,
    ⟨MonoidHom.ofInjective (f := σ) inj⟩, domain, lt_top_iff_ne_top.mpr volume, e, ?_, ?_, ?_, ?_⟩
  · rw [projection]
    exact normalizedUniversalCoverProjection_isCoveringMap g G.complete (-1) κ o sec frame
  · rw [projection]
    exact normalizedUniversalCoverProjection_isLocalDiffeomorph g G.complete (-1) κ o sec frame
  · intro x y
    rw [Function.comp_apply, Function.comp_apply, e.injective.eq_iff, eq_comm, Quotient.eq]
    exact MulAction.mem_orbit_iff
  · intro x v w
    rw [projection, normalizedUniversalCoverProjection_inner g G.complete (-1) κ o sec frame x v w]
    norm_num

end RicciFlowStacksProject.GeometricPieces.HyperbolicQuotient
end

/-! # The deck quotient on the very hyperbolic region of the prime -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint
open RicciFlowStacksProject.GeometricPieces.HyperbolicQuotient
open scoped Manifold ContDiff Topology ENNReal

universe u
namespace RicciFlowStacksProject.GeometricPieces

variable {P : ConnectedClosedOrientedManifold.{u} 3}

private local instance openRegionSigma (C : GeometricDecomposition P) (j : Fin C.components.count) :
    SigmaCompactSpace (region (cutting C) j) := regionSigmaCompact (cutting C) j

private local instance openRegionConnected (C : GeometricDecomposition P) (j : Fin C.components.count) :
    ConnectedSpace (region (cutting C) j) :=
  (pieceChart (cutting C) j).toHomeomorph.connectedSpace_iff.mp (C.components.interior_connected j)

/-- The complete metric on an actual open hyperbolic component of the prime is the
pushdown of the curvature-minus-one metric on hyperbolic space by a discrete lattice.
Any chosen point in the open component gives its own based identification of π₁. -/
theorem hyperbolic_quotient_on_region (C : GeometricDecomposition P) (j : Fin C.components.count)
    (model : chosenModel C j = .hyperbolic) (o : region (cutting C) j) :
    ∃ Γ, quotientPresentation (certifiedGeometry C j).metric o Γ := by
  exact quotient_of_complete_hyperbolic_piece (certifiedGeometry C j) model o

end RicciFlowStacksProject.GeometricPieces
end

/-! # The cutting tori and the complete metrics on the prime itself -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint Set
open scoped Manifold ContDiff
namespace RicciFlowStacksProject.GeometricPieces
universe u
variable {P : ConnectedClosedOrientedManifold.{u} 3}

local instance readingRegionSigma (C : GeometricDecomposition P) (j : Fin C.components.count) :
    SigmaCompactSpace (region (cutting C) j) := regionSigmaCompact (cutting C) j

/-- The zero section of the signed collar has injective differential in the
prime. The collar coordinate supplies a transverse tangent direction as well. -/
theorem cutting_torus_injective_differential (C : GeometricDecomposition P)
    (i : Fin C.boundary.count) (x : Torus) :
    Function.Injective (mfderiv torusModel (𝓡 3) (C.assembly.torusInPrime C.reconstruction i) x) := by
  let e := C.assembly.primeSeam C.reconstruction i
  have hx : (x, (0:ℝ)) ∈ e.source := by
    rw [show e.source = signedCollarSource from C.assembly.primeSeam_source C.reconstruction i]
    exact ⟨by norm_num, by norm_num⟩
  have hloc : IsLocalDiffeomorphAt signedCollarModel (𝓡 3) ∞ e (x,(0:ℝ)) := ⟨e,hx,Set.eqOn_refl _ _⟩
  have ht : (C.assembly.torusInPrime C.reconstruction i : Torus → P.Carrier) =
      (e : Torus × ℝ → P.Carrier) ∘ (fun t : Torus => (t, (0:ℝ))) :=
    funext (fun t => (C.assembly.primeSeam_zero C.reconstruction i t).symm)
  have hinc : MDifferentiableAt torusModel signedCollarModel (fun t : Torus => (t,(0:ℝ))) x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  rw [ht, mfderiv_comp x (hloc.contMDiffAt.mdifferentiableAt (by simp)) hinc, mfderiv_prod_left]
  exact (IsDiffImmersionAt.of_mfderiv_isInvertible
    (hloc.isInvertible_mfderiv (by simp))).mfderiv_injective.comp (fun _ _ h => congrArg Prod.fst h)

/-- One spatial point off the cutting tori belongs to exactly one metric region. -/
theorem unique_region_at (C : GeometricDecomposition P) (x : P.Carrier)
    (hx : x ∉ ⋃ k, range (C.assembly.torusInPrime C.reconstruction k)) :
    ∃! j : Fin C.components.count, x ∈ region (cutting C) j := by
  have hall := regions_cover_and_disjoint (cutting C)
  have hy : x ∈ ⋃ j, (region (cutting C) j : Set P.Carrier) := by rw [hall.1]; exact hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  refine ⟨j,hj,fun k hk => ?_⟩
  by_contra h
  exact Set.disjoint_left.mp (hall.2 h) hk hj

/-- Read the embedded tori and complete local model directly in the original
prime. The geometry record includes its metric, its completeness, its local
isometric atlas and finite total volume in the hyperbolic case. -/
def describesPrime (C : GeometricDecomposition P) : Prop :=
  let T := C.assembly.torusInPrime C.reconstruction
  (∀ i, ContMDiff torusModel (𝓡 3) ∞ (T i) ∧ _root_.Topology.IsEmbedding (T i) ∧
    ∀ x, Function.Injective (mfderiv torusModel (𝓡 3) (T i) x) ∧
      Function.Injective (FundamentalGroup.map (T i) x)) ∧
  Pairwise (fun i j => Disjoint (range (T i)) (range (T j))) ∧
  (∀ x ∉ ⋃ i, range (T i), ∃! j : Fin C.components.count, x ∈ region (cutting C) j) ∧
  ∀ j : Fin C.components.count, ∃ g : GC.Geometry.GeometricStructure (𝓡 3) (region (cutting C) j),
    g.model = chosenModel C j ∧ ∀ x ∈ region (cutting C) j,
      connectedComponentIn (⋃ i, range (T i))ᶜ x = (region (cutting C) j : Set P.Carrier)

theorem geometry_of_certificate (C : GeometricDecomposition P) : describesPrime C := by
  refine ⟨fun i => ⟨C.assembly.torusInPrime_smooth C.reconstruction i,
    C.assembly.torusInPrime_isEmbedding C.reconstruction i, fun x =>
      ⟨cutting_torus_injective_differential C i x, C.incompressible i x⟩⟩, ?_,
    unique_region_at C, complete_component C⟩
  intro i j hij
  rw [Set.disjoint_left]
  rintro y ⟨a,rfl⟩ ⟨b,h⟩
  have he : C.boundary.torusMap j b = C.boundary.torusMap i a :=
    C.reconstruction.val.injective h
  exact Set.disjoint_left.mp (C.boundary.torusMap_pairwise_disjoint hij) ⟨a,rfl⟩ ⟨b,he⟩

/-- An oriented connected sum recovers the given manifold, and each prime
in that very list has the embedded geometric decomposition above. -/
theorem read_geometrization_certificate (M : ConnectedClosedOrientedManifold.{u} 3)
    (C : GeometrizationCertificate M) :
    ∃ factors : List (ConnectedClosedOrientedManifold.{u} 3), factors ≠ [] ∧
      (∀ P ∈ factors, IsPrime P) ∧ Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum factors).toClosedOrientedManifold M.toClosedOrientedManifold) ∧
      ∀ P ∈ factors, ∃ D : GeometricDecomposition P, describesPrime D := by
  refine ⟨C.primeData.factors,C.primeData.factors_nonempty,C.primeData.prime,
    ⟨C.primeData.reconstruction⟩,?_⟩
  intro P hP
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hP
  exact ⟨C.geometricFactors i,geometry_of_certificate _⟩

end RicciFlowStacksProject.GeometricPieces
end

/-! # The geometrization conclusion on each open component of the original prime -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint
open RicciFlowStacksProject.GeometricPieces.HyperbolicQuotient
open scoped Manifold ContDiff
universe u
namespace RicciFlowStacksProject.GeometricPieces

private local instance endpointRegionSigma {P : ConnectedClosedOrientedManifold.{u} 3}
    (D : GeometricDecomposition P) (j : Fin D.components.count) :
    SigmaCompactSpace (region (cutting D) j) := regionSigmaCompact (cutting D) j

/-- For this single family of tori, each complementary region has its complete
model metric. On a hyperbolic region the isometric covering and the lattice
can be based at any specified point of that very open subset of the prime. -/
def geometricRegions {P : ConnectedClosedOrientedManifold.{u} 3} (D : GeometricDecomposition P) : Prop :=
  describesPrime D ∧ ∀ (j : Fin D.components.count), chosenModel D j = .hyperbolic →
    ∀ o : region (cutting D) j, ∃ Γ, quotientPresentation (certifiedGeometry D j).metric o Γ

/-- The oriented connected sum of the factors gives the specified manifold.
The cuts, the components off those cuts and their geometric metrics all belong
to the same decomposition of each factor. -/
def isGeometricPrimeSum (M : ConnectedClosedOrientedManifold.{u} 3)
    (factors : List (ConnectedClosedOrientedManifold.{u} 3)) : Prop :=
  factors ≠ [] ∧ (∀ P ∈ factors, IsPrime P) ∧
  Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
    (finiteConnectedSum factors).toClosedOrientedManifold M.toClosedOrientedManifold) ∧
  ∀ P ∈ factors, ∃ D : GeometricDecomposition P, geometricRegions D

/-- Open a construction certificate without losing the factor, the torus family,
or the particular metric for which the hyperbolic covering is an isometry. -/
theorem read_geometric_prime_sum (M : ConnectedClosedOrientedManifold.{u} 3)
    (C : GeometrizationCertificate M) : ∃ factors, isGeometricPrimeSum M factors := by
  obtain ⟨factors, nonempty, prime, reconstruction, pieces⟩ := read_geometrization_certificate M C
  refine ⟨factors, nonempty, prime, reconstruction, ?_⟩
  intro P hP
  obtain ⟨D, hD⟩ := pieces P hP
  exact ⟨D, hD, hyperbolic_quotient_on_region D⟩

end RicciFlowStacksProject.GeometricPieces
end

/-! # The smooth geometrization theorem -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint
open scoped Manifold ContDiff
namespace RicciFlowStacksProject.GeometricPieces
universe u

/-- Every closed connected oriented smooth three-manifold has a geometric
prime decomposition. The caller supplies just the manifold. -/
theorem geometrization_on_open_components (M : ConnectedClosedOrientedManifold.{u} 3) :
    ∃ factors, isGeometricPrimeSum M factors := by
  obtain ⟨C⟩ := GC.Endpoint.geometrization_certificate M
  exact read_geometric_prime_sum M C

end RicciFlowStacksProject.GeometricPieces
end

/-! # A spherical component fills its entire prime -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology GC.Endpoint
open Set Metric
open scoped Manifold ContDiff
namespace RicciFlowStacksProject.GeometricPieces
universe u
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S³" => sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private local instance sphereRank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

section Spherical
variable {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]

/-- Curvature one gives Ricci curvature twice the metric. Bonnet–Myers
therefore makes a complete spherical component compact in its own topology. -/
theorem spherical_component_compact (G : GC.Geometry.GeometricStructure (𝓡 3) N)
    (model : G.model = .spherical) : CompactSpace N := by
  let : IsManifold (𝓡 3) 1 N := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace (𝓡 3) N
  let : T3Space N := inferInstance
  have sec := (GC.Geometry.hasConstantSectionalCurvature_iff G.metric 1).mp
    (GC.Geometry.hasConstantSectionalCurvature_of_hasThurstonAtlas_spherical (model ▸ G.atlas))
  exact Riemannian.BonnetMyers.bonnet_myers_compactSpace_of_complete_metric G.metric G.complete
    (by simp) (show (0:ℝ) < 1 by norm_num) (Curvature.ricciBound_of_sec G.metric 1 sec)

/-- The projection from the unit round sphere has precisely the orbits of its
finite deck group for fibers. Its derivative preserves the metric on N. -/
def sphericalProjection (g : SmoothRiemannianMetric (𝓡 3) N) (p : S³ → N) : Prop :=
  IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p ∧ IsQuotientCoveringMap p (coveringDeckGroup p) ∧
    Finite (coveringDeckGroup p) ∧
    (∀ z w : S³, p z = p w ↔ ∃ γ : coveringDeckGroup p, γ • z = w) ∧
    ∀ (z : S³) (v w : TangentSpace (𝓡 3) z),
      g.inner (p z) (mfderiv (𝓡 3) (𝓡 3) p z v) (mfderiv (𝓡 3) (𝓡 3) p z w) =
        GC.Geometry.sphericalModelMetric.inner z v w

/-- The spherical atlas and completeness alone supply the metric covering. -/
theorem sphere_covers_complete_region (G : GC.Geometry.GeometricStructure (𝓡 3) N)
    (model : G.model = .spherical) : ∃ p : S³ → N, sphericalProjection G.metric p := by
  have sec := (GC.Geometry.hasConstantSectionalCurvature_iff G.metric 1).mp
    (GC.Geometry.hasConstantSectionalCurvature_of_hasThurstonAtlas_spherical (model ▸ G.atlas))
  obtain ⟨p, localMap, cover, metric⟩ := exists_round_sphere_quotient_cover_of_constant_positive_sectional_curvature
    (n := 3) (by decide) (spherical_component_compact G model) inferInstance inferInstance
    (by simp) G.metric 1 (by norm_num) sec
  refine ⟨p, localMap, cover, finite_coveringDeckGroup_of_compactSpace cover.isCoveringMap, ?_, ?_⟩
  · intro z w
    rw [eq_comm, cover.apply_eq_iff_mem_orbit]
    rfl
  · intro z v w
    simpa only [GC.Geometry.sphericalModelMetric, scaleMetric_inner, one_mul] using metric z v w
end Spherical

private local instance sphSigma {P : ConnectedClosedOrientedManifold.{u} 3}
    (D : GeometricDecomposition P) (j : Fin D.components.count) :
    SigmaCompactSpace (region (cutting D) j) := regionSigmaCompact (cutting D) j
private local instance sphConnected {P : ConnectedClosedOrientedManifold.{u} 3}
    (D : GeometricDecomposition P) (j : Fin D.components.count) :
    ConnectedSpace (region (cutting D) j) :=
  (pieceChart (cutting D) j).toHomeomorph.connectedSpace_iff.mp (D.components.interior_connected j)

/-- A compact geometric region in a connected Hausdorff prime is open and
closed. It exhausts the prime, leaving no place for a cutting torus. -/
theorem compact_region_has_no_cuts {P : ConnectedClosedOrientedManifold.{u} 3}
    (D : GC.Topology.TorusDecomposition P) (j : Fin D.components.count)
    (compact : CompactSpace (region D j)) :
    (region D j : Set P.Carrier) = univ ∧ D.boundary.count = 0 ∧ D.components.count = 1 := by
  have closed : IsClosed (region D j : Set P.Carrier) := isCompact_iff_compactSpace.mpr compact |>.isClosed
  have full := IsClopen.eq_univ ⟨closed, (region D j).isOpen⟩ (region_nonempty D j)
  have cuts : D.boundary.count = 0 := by
    by_contra h
    let i : Fin D.boundary.count := ⟨0, Nat.pos_of_ne_zero h⟩
    let T := D.reconstructionAtlas.torusInPrime D.reconstruction
    let a : Torus := (1,1)
    have hx : T i a ∈ (region D j : Set P.Carrier) := by rw [full]; trivial
    have covered : T i a ∈ ⋃ k, (region D k : Set P.Carrier) := Set.mem_iUnion_of_mem j hx
    rw [(regions_cover_and_disjoint D).1] at covered
    exact covered (Set.mem_iUnion_of_mem i ⟨a,rfl⟩)
  exact ⟨full, cuts, one_region_of_no_cuts D cuts⟩

/-- In the decomposition of this prime, a single spherical model forces the
whole prime to be that one open region; the isometric cover uses its metric. -/
theorem spherical_region_fills_prime {P : ConnectedClosedOrientedManifold.{u} 3}
    (D : GeometricDecomposition P) (j : Fin D.components.count) (model : chosenModel D j = .spherical) :
    (region (cutting D) j : Set P.Carrier) = univ ∧ D.boundary.count = 0 ∧ D.components.count = 1 ∧
    ∃ p : S³ → region (cutting D) j, sphericalProjection (certifiedGeometry D j).metric p := by
  let G := certifiedGeometry D j
  obtain ⟨full,cuts,pieces⟩ := compact_region_has_no_cuts (cutting D) j (spherical_component_compact G model)
  exact ⟨full, cuts, pieces, sphere_covers_complete_region G model⟩

end RicciFlowStacksProject.GeometricPieces
end

/-! # The Euclidean covering of a complete flat component, with a chosen origin -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology GC.Endpoint
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open Bundle Manifold
open scoped Manifold ContDiff
namespace RicciFlowStacksProject.GeometricPieces.FlatCover
universe u
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "I" => (𝓡 3)
local notation "T" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M]
   [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The origin maps to the chosen mark. The Euclidean inner product is the
pullback of the given metric and every actual deck transformation is an isometry. -/
def euclideanProjection (g : SmoothRiemannianMetric I M) (a : M) (p : T → M) : Prop :=
  p 0 = a ∧ IsLocalDiffeomorph I I ∞ p ∧ IsQuotientCoveringMap p (coveringDeckGroup p) ∧
    (∀ γ : coveringDeckGroup p, Isometry (γ.1 : T → T)) ∧
    ∀ x v w : T, g.inner (p x) (mfderiv I I p x v) (mfderiv I I p x w) = inner ℝ v w

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Vanishing curvature makes the exponential at the chosen point a local
isometry on its entire tangent space. Completeness gives a covering of the
whole connected region, including noncompact pieces. -/
theorem euclidean_covers_complete_region (G : GC.Geometry.GeometricStructure I M)
    (model : G.model = .euclidean) (a : M) : ∃ p : T → M, euclideanProjection G.metric a p := by
  classical
  let g := G.metric
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := inferInstance
  let : CompleteSpace M := G.complete.complete
  have hEnorm : IsMetricNorm g := fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have sec := (GC.Geometry.hasConstantSectionalCurvature_iff g 0).mp
    (GC.Geometry.hasConstantSectionalCurvature_of_hasThurstonAtlas_euclidean (model ▸ G.atlas))
  have hR (x : M) (X Y Z : TangentSpace I x) : riemannOp (LeviCivita g) x X Y Z = 0 := by
    simpa only [zero_smul] using riemannOp_of_rm g x 0 (metricRm_of_sec g x 0 (sec x)) X Y Z
  -- Use orthonormal coordinates for the metric at a in the library's flat exponential construction.
  let F : E → M := fun x => expMapIntrinsic g hEnorm a (show TangentSpace I a from x)
  obtain ⟨hF, hmetricF, hcovF, hsurjF⟩ :=
    flat_expMapIntrinsic_isLocalIsometry_isCoveringMap g hEnorm hR a
  let o := ((stdOrthonormalBasis ℝ (TangentSpace I a)).reindex (finCongr finrank_euclideanSpace_fin)).repr
  let e : E ≃L[ℝ] T := o.toLinearEquiv.toContinuousLinearEquiv
  let p : T → M := F ∘ e.symm
  have hl : IsLocalDiffeomorph 𝓘(ℝ, T) I ∞ p := by
    intro x
    exact (e.symm.toDiffeomorph.isLocalDiffeomorph x).comp I M (hF (e.symm x))
  have hmetric : ∀ (x v w : T), g.inner (p x) (mfderiv 𝓘(ℝ, T) I p x v)
      (mfderiv 𝓘(ℝ, T) I p x w) = inner ℝ v w := by
    intro x v w
    have hD (z : T) : mfderiv 𝓘(ℝ, T) I p x z =
        mfderiv 𝓘(ℝ, E) I F (e.symm x) (e.symm z) := by
      have hc := mfderiv_comp x ((hF.contMDiff (e.symm x)).mdifferentiableAt (by simp))
        ((e.symm.toDiffeomorph.contMDiff x).mdifferentiableAt (by simp))
      rw [e.symm.mfderiv_eq] at hc
      exact congrArg (fun D => D z) hc
    change g.inner (F (e.symm x)) (mfderiv 𝓘(ℝ, T) I p x v)
      (mfderiv 𝓘(ℝ, T) I p x w) = inner ℝ v w
    rw [hD v, hD w, hmetricF]
    exact o.symm.inner_map_map v w
  have p0 : p 0 = a := by
    change F (e.symm 0) = a
    rw [map_zero]
    exact expMapIntrinsic_zero g hEnorm a
  exact ⟨p,p0,hl,isQuotientCoveringMap_coveringDeckGroup (hcovF.comp_homeomorph e.symm.toHomeomorph)
    (hsurjF.comp e.symm.surjective),FlatSurface.deck_isometry_of_metric_derivative g p hl hmetric,hmetric⟩

end RicciFlowStacksProject.GeometricPieces.FlatCover
end

/-! # The product developing map on possibly noncompact complete pieces

The parallel-line proof in `SphericalProductDevelopingMap` is applied with a
sigma-compact open source. The surface factor becomes compact by Bonnet–Myers.
-/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff
namespace GC.Geometry.SphericalProduct.OpenPieces
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CI" => SpatialNeckCylinderModel
local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2
local notation "MM3" => DifferentialGeometry.Topology.Morse.MorseModel 3
private local instance sphereDimension : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem developing_from_parallel_line (g : SmoothRiemannianMetric (𝓡 3) M)
    (hg : DifferentialGeometry.RiemannianMetricComplete g) (hscal : ∀ x, metricScalarAt g x = 2)
    (S : ContMDiffVectorSubbundle (I := morseModelThree) (F := MM3)
      (V := TangentSpace morseModelThree) (n := (∞ : WithTop ℕ∞)))
    (hS : S.rank = 1)
    (hpar : Connection.IsParallelSubmoduleFamily
      (g.transContinuousLinearEquiv morseEquivThree) S.fiber) :
    ∃ f : SpatialNeckCylinder → M, IsLocalDiffeomorph CI (𝓡 3) ∞ f ∧
      ∀ (x : SpatialNeckCylinder) (v w : TangentSpace CI x),
        g.inner (f x) (mfderiv CI (𝓡 3) f x v) (mfderiv CI (𝓡 3) f x w) =
          sphericalProductModelMetric.inner x v w := by
  let J := morseModelThree
  let gJ := g.transContinuousLinearEquiv morseEquivThree
  let idJ : M ≃ₘ⟮𝓡 3, J⟯ M := ContinuousLinearEquiv.toTransContinuousLinearEquiv (𝓡 3) M
    morseEquivThree
  have hgJ : DifferentialGeometry.RiemannianMetricComplete gJ :=
    DifferentialGeometry.RiemannianMetricComplete.pullbackCross g idJ.symm hg
  let : LocallyPathConnectedSpace E3 := J.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E3 M
  let : Riemannian.Topology.SemilocallySimplyConnectedSpace M :=
    Riemannian.Topology.manifold_semilocallySimplyConnectedSpace (I := J)
  let : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  obtain ⟨N, topN, csN, mfdN, t2N, σN, h, hconn, hsc, hcompl, F, -, hiso⟩ :=
    exists_global_product_diffeomorph_of_parallel_line (I := J) (M := M) (m := 2) gJ hgJ S hS
      hpar
  let : TopologicalSpace N := topN
  let : ChartedSpace MM2 N := csN
  let : IsManifold 𝓘(ℝ, MM2) ∞ N := mfdN
  let : T2Space N := t2N
  let : SigmaCompactSpace N := σN
  let : ConnectedSpace N := hconn
  let : SimplyConnectedSpace N := hsc
  have hprod : Diffeomorph.pullbackMetricCross (liftedMetric (I := J) gJ) F =
      h.prod (euclideanMetric (E := ℝ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro z u v
    rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.prod_inner]
    have hflat : (euclideanMetric (E := ℝ)).inner z.2 u.2 v.2 = u.2 * v.2 := by
      change inner ℝ u.2 v.2 = _
      rw [RCLike.inner_apply]
      simp only [conj_trivial]
      ring
    rw [hflat]
    exact hiso z.1 z.2 u.1 v.1 u.2 v.2
  have hdim2 : Module.finrank ℝ MM2 = 2 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  have hscalN : ∀ y : N, metricScalarAt h y = 2 := by
    intro y
    have h1 := metricScalarAt_productMetric h (euclideanMetric (E := ℝ)) (y, (0 : ℝ))
    have h2 := metricScalarAt_eq_zero_of_finrank_le_one (euclideanMetric (E := ℝ))
      (by simp) (0 : ℝ)
    have h3 := CheegerGromovCompactness.metricScalar_cross (liftedMetric (I := J) gJ) F
      (y, (0 : ℝ))
    rw [hprod] at h3
    have h4 := metricScalarAt_lifted (I := J) gJ (F (y, 0))
    have h5 := metricScalarAt_transContinuousLinearEquiv g morseEquivThree (proj (F (y, 0)))
    have h6 := hscal (proj (F (y, 0)))
    change metricScalarAt (h.prod (euclideanMetric (E := ℝ))) (y, (0 : ℝ)) =
      metricScalarAt h y + metricScalarAt (euclideanMetric (E := ℝ)) (0 : ℝ) at h1
    linarith
  have hsecN : ∀ (x : N) (X Y : TangentSpace 𝓘(ℝ, MM2) x),
      metricRm04StandardAt h x X Y Y X =
        1 * (h.inner x X X * h.inner x Y Y - h.inner x X Y * h.inner x X Y) := by
    intro x X Y
    rw [metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two h hdim2 x X Y Y X, hscalN,
      h.symm x Y X]
    ring
  have hRic : Riemannian.BonnetMyers.RicciBoundedBelow h
      (((Module.finrank ℝ MM2 : ℝ) - 1) * 1) := by
    intro x v
    rw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two h hdim2, hscalN, hdim2]
    norm_num
  let : NeZero (Module.finrank ℝ MM2) := ⟨by rw [hdim2]; norm_num⟩
  let : CompactSpace N := Riemannian.BonnetMyers.bonnet_myers_compactSpace_of_complete_metric h
    hcompl (by rw [hdim2]) one_pos hRic
  obtain ⟨Φ, hΦ⟩ := exists_isometry_round_sphere_of_constant_positive_sectional_curvature
    (I := 𝓘(ℝ, MM2)) (M := N) (n := 2) (by norm_num) hdim2 h 1 one_pos hsecN
  let Φ' : N ≃ₘ⟮𝓘(ℝ, MM2), 𝓡 2⟯ SpatialNeckSphere := Φ
  have hΦ' : Diffeomorph.pullbackMetricCross (roundMetric (E := E3) (n := 2)) Φ' = h := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Diffeomorph.pullbackMetricCross_inner]
    have hx := hΦ x v w
    rw [one_mul] at hx
    exact hx
  have hround : Diffeomorph.pullbackMetricCross h Φ'.symm = roundMetric (E := E3) (n := 2) :=
    Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hΦ'
  let A : SpatialNeckCylinder ≃ₘ⟮CI, 𝓘(ℝ, MM2).prod 𝓘(ℝ, ℝ)⟯ (N × ℝ) :=
    Φ'.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  let Ψ := A.trans F
  have hΨ : Diffeomorph.pullbackMetricCross (liftedMetric (I := J) gJ) Ψ =
      sphericalProductModelMetric := by
    rw [← Diffeomorph.pullbackMetricCross_trans, hprod, Diffeomorph.pullbackMetricCross_prodCongr,
      hround, Diffeomorph.pullbackMetricCross_refl, sphericalProductModelMetric_eq_prod]
  let f : SpatialNeckCylinder → M := fun x => proj (Ψ x)
  have hf0 : IsLocalDiffeomorph CI J ∞ f :=
    isLocalDiffeomorph_comp (proj_localDiffeo (I := J)) Ψ.isLocalDiffeomorph
  have hf : IsLocalDiffeomorph CI (𝓡 3) ∞ f := by
    have hf' := isLocalDiffeomorph_comp idJ.symm.isLocalDiffeomorph hf0
    exact hf'
  refine ⟨f, hf, fun x v w => ?_⟩
  have hcomp : mfderiv CI (𝓡 3) f x =
      (mfderiv J (𝓡 3) (id : M → M) (f x)).comp (mfderiv CI J f x) :=
    mfderiv_comp x (idJ.symm.mdifferentiable (by simp) (f x)) ((hf0 x).mdifferentiableAt (by simp))
  have hcompΨ : mfderiv CI J f x =
      (mfderiv J J (proj : Riemannian.Topology.UniversalCover M → M) (Ψ x)).comp
        (mfderiv CI J Ψ x) :=
    mfderiv_comp x (hasMFDerivAt_proj (I := J) (Ψ x)).mdifferentiableAt
      (Ψ.mdifferentiable (by simp) x)
  rw [(hasMFDerivAt_proj (I := J) (Ψ x)).mfderiv] at hcompΨ
  rw [hcomp, DifferentialGeometry.Manifold.mfderiv_id_transContinuousLinearEquiv]
  have hJ := SmoothRiemannianMetric.transContinuousLinearEquiv_inner g morseEquivThree (f x)
    (mfderiv CI J f x v) (mfderiv CI J f x w)
  change g.inner (f x) (morseEquivThree.symm (mfderiv CI J f x v))
    (morseEquivThree.symm (mfderiv CI J f x w)) = _
  rw [← hJ, hcompΨ, ← hΨ, Diffeomorph.pullbackMetricCross_inner]
  rfl

omit [SigmaCompactSpace M] [ConnectedSpace M] in
theorem scalar_from_local_products (g : SmoothRiemannianMetric (𝓡 3) M)
    (hA : GC.Geometry.ModelAtlas g sphericalProductModelMetric) (x : M) :
    metricScalarAt g x = 2 := by
  obtain ⟨e, hx, he⟩ := hA x
  let O : TopologicalSpace.Opens SpatialNeckCylinder := ⟨e.source, e.open_source⟩
  let Phi : O → M := fun y => e y
  have hPhi : IsLocalDiffeomorph CI (𝓡 3) ∞ Phi :=
    isLocalDiffeomorph_restrict_open O (fun y => ⟨e, y.2, Set.eqOn_refl _ _⟩)
  have hpull : localPullMetric g Phi hPhi = sphericalProductModelMetric.restrictOpen O := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner]
    rw [show Phi = fun y : O => e (y : SpatialNeckCylinder) from rfl,
      DifferentialGeometry.mfderiv_restrict_open]
    exact he y y.2 v w
  have hy : e.symm x ∈ e.source := e.map_target hx
  have hex : e (e.symm x) = x := e.right_inv hx
  have h1 := metricScalarAt_localPull g Phi hPhi ⟨e.symm x, hy⟩
  rw [hpull, CheegerGromovCompactness.metricScalarAt_restrictOpen] at h1
  change _ = metricScalarAt g (e (e.symm x)) at h1
  rw [hex] at h1
  rw [← h1]
  exact metricScalarAt_sphericalProductModelMetric _

theorem developing_from_local_products (g : SmoothRiemannianMetric (𝓡 3) M)
    (hg : DifferentialGeometry.RiemannianMetricComplete g)
    (hA : GC.Geometry.ModelAtlas g sphericalProductModelMetric) :
    ∃ f : SpatialNeckCylinder → M, IsLocalDiffeomorph CI (𝓡 3) ∞ f ∧
      ∀ (x : SpatialNeckCylinder) (v w : TangentSpace CI x),
        g.inner (f x) (mfderiv CI (𝓡 3) f x v) (mfderiv CI (𝓡 3) f x w) =
          sphericalProductModelMetric.inner x v w := by
  let idJ : M ≃ₘ⟮𝓡 3, morseModelThree⟯ M :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv (𝓡 3) M morseEquivThree
  have hAJ : GC.Geometry.ModelAtlas (g.transContinuousLinearEquiv morseEquivThree)
      sphericalProductModelMetric := hA.pullback idJ.symm
  let : NeZero (Module.finrank ℝ MM3) :=
    ⟨by simp [DifferentialGeometry.Topology.Morse.MorseModel]⟩
  exact developing_from_parallel_line g hg (scalar_from_local_products g hA)
    (ricciLine _ hAJ) rfl (isParallelSubmoduleFamily_ricciLine _ hAJ)



/-- The complete open product region is covered by the entire round cylinder,
with deck orbits as fibers and with the original metric as quotient metric. -/
theorem cylinder_covers_complete_region (G : GC.Geometry.GeometricStructure (𝓡 3) M)
    (model : G.model = .sphericalProduct) :
    ∃ p : SpatialNeckCylinder → M, IsQuotientCoveringMap p (coveringDeckGroup p) ∧
      IsLocalDiffeomorph CI (𝓡 3) ∞ p ∧ ∀ (x : SpatialNeckCylinder) (v w : TangentSpace CI x),
      G.metric.inner (p x) (mfderiv CI (𝓡 3) p x v) (mfderiv CI (𝓡 3) p x w) =
        sphericalProductModelMetric.inner x v w := by
  have atlas : GC.Geometry.HasThurstonAtlas G.metric .sphericalProduct := model ▸ G.atlas
  obtain ⟨p, localMap, metric⟩ := developing_from_local_products G.metric G.complete atlas
  obtain ⟨cover, onto⟩ := isCoveringMap_of_developing G.metric localMap metric
  let : SimplyConnectedSpace SpatialNeckCylinder := DifferentialGeometry.Topology.simplyConnectedSpace_sphereTwo_prod_real
  let : LocallyPathConnectedSpace SpatialNeckSphere := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) SpatialNeckSphere
  let : LocallyPathConnectedSpace SpatialNeckCylinder := inferInstanceAs (LocallyPathConnectedSpace (SpatialNeckSphere × ℝ))
  exact ⟨p, isQuotientCoveringMap_coveringDeckGroup cover onto, localMap, metric⟩
end GC.Geometry.SphericalProduct.OpenPieces
end

/-! # Four global metric coverings, on the very regions that geometrization supplies -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology GC.Endpoint
open GC.Geometry.SphericalProduct DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff
namespace RicciFlowStacksProject.GeometricPieces
universe u
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "CI" => SpatialNeckCylinderModel
variable {P : ConnectedClosedOrientedManifold.{u} 3}

private local instance regionCC (D : GeometricDecomposition P) (j : Fin D.components.count) :
    ConnectedSpace (region (cutting D) j) :=
  (pieceChart (cutting D) j).toHomeomorph.connectedSpace_iff.mp (D.components.interior_connected j)
private local instance regionSC (D : GeometricDecomposition P) (j : Fin D.components.count) :
    SigmaCompactSpace (region (cutting D) j) := regionSigmaCompact (cutting D) j

/-- On the selected Euclidean piece the specified point is the image of zero. -/
theorem euclidean_region_at_mark (D : GeometricDecomposition P) (j : Fin D.components.count)
    (model : chosenModel D j = .euclidean) (a : region (cutting D) j) :
    ∃ p : E → region (cutting D) j, FlatCover.euclideanProjection (certifiedGeometry D j).metric a p := by
  exact FlatCover.euclidean_covers_complete_region (certifiedGeometry D j) model a

/-- A cylinder projection preserving the given metric. Its fibers are the
orbits of a free group of product isometries. On an oriented piece a reversal
of the line direction accompanies a reversal of the sphere. -/
def productProjection {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold (𝓡 3) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 3) N) (p : SpatialNeckCylinder → N) : Prop :=
  IsQuotientCoveringMap p (coveringDeckGroup p) ∧ IsLocalDiffeomorph CI (𝓡 3) ∞ p ∧
  (∀ (x : SpatialNeckCylinder) (v w : TangentSpace CI x),
    g.inner (p x) (mfderiv CI (𝓡 3) p x v) (mfderiv CI (𝓡 3) p x w) =
      GC.Geometry.sphericalProductModelMetric.inner x v w) ∧
  ∃ Γ : Subgroup CylinderIsometry,
    (∀ a b, p a = p b ↔ ∃ γ ∈ Γ, cylinderAct γ a = b) ∧
    (∀ γ ∈ Γ, γ ≠ 1 → ∀ z, cylinderAct γ z ≠ z) ∧
    (∀ γ ∈ Γ, LinearMap.det (γ.1.toLinearEquiv : E →ₗ[ℝ] E) = lineSign γ.2) ∧
    ∀ R : ℝ, {γ : CylinderIsometry | γ ∈ Γ ∧ |γ.2 0| ≤ R}.Finite

/-- Read the isometric product quotient on the actual complementary component. -/
theorem product_region_quotient (D : GeometricDecomposition P) (j : Fin D.components.count)
    (model : chosenModel D j = .sphericalProduct) :
    ∃ p : SpatialNeckCylinder → region (cutting D) j, productProjection (certifiedGeometry D j).metric p := by
  let G := certifiedGeometry D j
  obtain ⟨p,cover,localMap,metric⟩ := OpenPieces.cylinder_covers_complete_region G model
  let Γ := developingDeckGroup p
  have free := developingDeckGroup_free cover.isCoveringMap
  have fibers (a b) : p a = p b ↔ ∃ γ ∈ Γ, cylinderAct γ a = b := by
    constructor
    · exact exists_deck_of_eq G.metric localMap metric cover.isCoveringMap
    · rintro ⟨γ,hγ,rfl⟩
      exact (hγ a).symm
  let q : CylinderQuotientPresentation Γ (region (cutting D) j) :=
    ⟨p,localMap,cover.surjective,fibers⟩
  exact ⟨p,cover,localMap,metric,Γ,fibers,free,
    fun γ hγ => det_eq_lineSign_of_comp_eq localMap (P.orientation.restrictOpen _) γ hγ,
    q.discrete free⟩

/-- These are statements about one family of regions and its original metrics. -/
def elementaryRegionCovers (D : GeometricDecomposition P) : Prop :=
  ∀ j : Fin D.components.count,
    (chosenModel D j = .spherical →
      (region (cutting D) j : Set P.Carrier) = Set.univ ∧ D.boundary.count = 0 ∧ D.components.count = 1 ∧
      ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → region (cutting D) j, sphericalProjection (certifiedGeometry D j).metric p) ∧
    (chosenModel D j = .euclidean → ∀ a : region (cutting D) j, ∃ p : E → region (cutting D) j, FlatCover.euclideanProjection (certifiedGeometry D j).metric a p) ∧
    (chosenModel D j = .sphericalProduct → ∃ p : SpatialNeckCylinder → region (cutting D) j, productProjection (certifiedGeometry D j).metric p)

/-- In addition to all eight local metric atlases, four model labels now have
explicit global covers of the same regions, with the same metrics. -/
theorem geometrization_four_coverings (M : ConnectedClosedOrientedManifold.{u} 3) :
    ∃ factors : List (ConnectedClosedOrientedManifold.{u} 3), factors ≠ [] ∧
      (∀ P ∈ factors, IsPrime P) ∧ Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum factors).toClosedOrientedManifold M.toClosedOrientedManifold) ∧
      ∀ P ∈ factors, ∃ D : GeometricDecomposition P, geometricRegions D ∧ elementaryRegionCovers D := by
  obtain ⟨factors,nonempty,prime,reconstruction,pieces⟩ := geometrization_on_open_components M
  refine ⟨factors,nonempty,prime,reconstruction,?_⟩
  intro P hP
  obtain ⟨D,hD⟩ := pieces P hP
  exact ⟨D,hD,fun j => ⟨spherical_region_fills_prime D j,euclidean_region_at_mark D j,
    product_region_quotient D j⟩⟩

end RicciFlowStacksProject.GeometricPieces
end

/-! # Analytic dependence of pointwise composition near a constant path

An analytic function applied pointwise to a continuous path in a compact
parameter space is analytic in the sup norm near each constant path. -/

noncomputable section
open scoped Topology ENNReal
open Filter Function

namespace RicciFlowStacksProject.AnalyticFlow
universe u v w
variable {K : Type u} [TopologicalSpace K] [CompactSpace K]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def multilinearOnPaths {n : ℕ} (p : E [×n]→L[ℝ] F) :
    MultilinearMap ℝ (fun _ : Fin n => C(K, E)) C(K, F) where
  toFun m := ⟨fun t => p (fun i => m i t),
    p.cont.comp (continuous_pi fun i => (m i).continuous)⟩
  map_update_add' m i a b := by
    ext t
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
    have ev (c : C(K, E)) : (fun j => (update m i c j) t) =
        update (fun j => m j t) i (c t) := by
      funext j
      by_cases h : j = i <;> simp [h, update]
    rw [ev, ev, ev]
    exact p.map_update_add _ _ _ _
  map_update_smul' m i c a := by
    ext t
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply]
    have ev (a : C(K, E)) : (fun j => (update m i a j) t) =
        update (fun j => m j t) i (a t) := by
      funext j
      by_cases h : j = i <;> simp [h, update]
    rw [ev, ev]
    exact p.map_update_smul _ _ _ _

private theorem path_bound {n : ℕ} (p : E [×n]→L[ℝ] F) (m : Fin n → C(K, E)) :
    ‖multilinearOnPaths p m‖ ≤ ‖p‖ * ∏ i, ‖m i‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  exact p.le_opNorm_mul_prod_of_le (fun i => (m i).norm_coe_le_norm t)

/-- Evaluate each multilinear coefficient pointwise on continuous paths. -/
def liftCoefficient {n : ℕ} (p : E [×n]→L[ℝ] F) : C(K, E) [×n]→L[ℝ] C(K, F) :=
  (multilinearOnPaths (K := K) p).mkContinuous ‖p‖ (path_bound (K := K) p)

/-- Lifting to the space of paths does not increase any coefficient norm. -/
theorem liftCoefficient_norm {n : ℕ} (p : E [×n]→L[ℝ] F) :
    ‖liftCoefficient (K := K) p‖ ≤ ‖p‖ :=
  (multilinearOnPaths (K := K) p).mkContinuous_norm_le (norm_nonneg _) (path_bound (K := K) p)

/-- Composition with an analytic map is analytic in the sup norm near a
constant path. The lifted power series has at least the original radius. -/
theorem analytic_composition_on_paths [CompleteSpace F] (f : C(E, F)) {x : E}
    (analytic : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun c : C(K, E) => f.comp c) (ContinuousMap.const K x) := by
  obtain ⟨p, r, hp⟩ := analytic
  let q : FormalMultilinearSeries ℝ C(K, E) C(K, F) := fun n => liftCoefficient (p n)
  have radius : p.radius ≤ q.radius :=
    FormalMultilinearSeries.radius_le_of_le (fun n => liftCoefficient_norm (p n))
  refine ⟨q, r, hp.r_le.trans radius, hp.r_pos, ?_⟩
  intro v hv
  have sum := q.summable (hv.trans_le (hp.r_le.trans radius))
  apply (sum.hasSum_iff).2
  ext t
  have eval := (ContinuousMap.evalCLM ℝ t : C(K, F) →L[ℝ] F).hasSum sum.hasSum
  have ht : v t ∈ Metric.eball (0 : E) r := by
    rw [mem_eball_zero_iff] at hv ⊢
    exact (enorm_le_iff_norm_le.mpr (v.norm_coe_le_norm t)).trans_lt hv
  exact eval.unique (hp.hasSum ht)
end RicciFlowStacksProject.AnalyticFlow
end

/-! # The bounded primitive operator on a unit time interval -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology unitInterval Interval
namespace RicciFlowStacksProject.AnalyticFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Extend the velocity by its endpoint values outside the interval. -/
def prolong (c : C(I, E)) : C(ℝ, E) := c.comp ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
@[simp] theorem prolong_at (c : C(I, E)) (t : I) : prolong c t = c t := by
  simp [prolong, Set.projIcc_of_mem]

private def primitiveLinear : C(I, E) →ₗ[ℝ] C(I, E) where
  toFun c := ⟨fun t => ∫ s in (0 : ℝ)..t.1, prolong c s,
    (intervalIntegral.continuous_primitive
      (fun _ _ => (prolong c).continuous.intervalIntegrable ..) 0).comp continuous_subtype_val⟩
  map_add' c d := by
    ext t
    exact intervalIntegral.integral_add ((prolong c).continuous.intervalIntegrable ..)
      ((prolong d).continuous.intervalIntegrable ..)
  map_smul' k c := by
    ext t
    exact intervalIntegral.integral_smul k (fun s => prolong c s)

omit [CompleteSpace E] in
private theorem primitive_bound (c : C(I, E)) : ‖primitiveLinear c‖ ≤ 1 * ‖c‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t.1)
    (f := fun s => prolong c s) (fun s _ => c.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one s))
  simp only [sub_zero, abs_of_nonneg t.2.1, one_mul] at bound ⊢
  exact bound.trans (mul_le_of_le_one_right (norm_nonneg _) t.2.2)

/-- Integrate a continuous path from 0 to t. In the sup norm this is a
continuous linear map of operator norm at most one. -/
def primitive : C(I, E) →L[ℝ] C(I, E) := primitiveLinear.mkContinuous 1 primitive_bound

omit [CompleteSpace E] in
theorem primitive_norm : ‖primitive (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

omit [CompleteSpace E] in
@[simp] theorem primitive_zero_time (c : C(I, E)) : primitive c 0 = 0 := by
  change (∫ s in (0 : ℝ)..0, prolong c s) = _
  simp

/-- The integral equation differentiates to the differential equation at every
interior time. -/
theorem primitive_derivative (c : C(I, E)) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (prolong (primitive c)) (prolong c t) t := by
  have he : (fun s : ℝ => prolong (primitive c) s) =ᶠ[𝓝 t]
      (fun s => ∫ r in (0 : ℝ)..s, prolong c r) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    change primitive c (Set.projIcc 0 1 zero_le_one s) = _
    rw [Set.projIcc_of_mem _ ⟨hs.1.le, hs.2.le⟩]
    rfl
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  exact intervalIntegral.integral_hasDerivAt_right ((prolong c).continuous.intervalIntegrable ..)
    (prolong c).continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    (prolong c).continuous.continuousAt

/-- At the initial endpoint the fundamental theorem gives the right derivative.
This is the derivative needed for uniqueness of the initial value problem. -/
theorem primitive_right_derivative (c : C(I, E)) {t : ℝ} (ht : t ∈ Ico 0 1) :
    HasDerivWithinAt (prolong (primitive c)) (prolong c t) (Ici t) t := by
  have he : (fun s : ℝ => prolong (primitive c) s) =ᶠ[𝓝[Ici t] t]
      (fun s => ∫ r in (0 : ℝ)..s, prolong c r) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ht.2)] with s hs hs'
    change primitive c (Set.projIcc 0 1 zero_le_one s) = _
    rw [Set.projIcc_of_mem _ ⟨ht.1.trans hs, hs'.le⟩]
    rfl
  apply HasDerivWithinAt.congr_of_eventuallyEq_of_mem _ he (le_refl t)
  exact (intervalIntegral.integral_hasDerivAt_right ((prolong c).continuous.intervalIntegrable ..)
    (prolong c).continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    (prolong c).continuous.continuousAt).hasDerivWithinAt

end RicciFlowStacksProject.AnalyticFlow
end

/-!
# Analytic dependence for a second order equation at a resting trajectory

The parameter is initial position and velocity. The unknown is a continuous
acceleration path. Integrating it once and twice recovers velocity and position.
At a constant geodesic the acceleration and its derivative vanish, making the
partial derivative of the residual in the acceleration variable the identity. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff unitInterval
namespace RicciFlowStacksProject.AnalyticFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private abbrev Inputs (E : Type*) [TopologicalSpace E] := (E × E) × C(I, E)

/-- Pointwise pairing of two paths, as one bounded linear operator. -/
private def pairPaths : C(I, E) × C(I, E) →L[ℝ] C(I, E × E) :=
  let L : C(I, E) × C(I, E) →ₗ[ℝ] C(I, E × E) :=
    { toFun := fun z => z.1.prodMk z.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  L.mkContinuous 1 (fun z => by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
    intro t
    exact max_le_max (z.1.norm_coe_le_norm t) (z.2.norm_coe_le_norm t))

/-- Initial velocity plus the integral of acceleration. -/
private def velocityPath : Inputs E →L[ℝ] C(I, E) :=
  (ContinuousLinearMap.const ℝ I).comp
    ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.fst ℝ (E × E) C(I, E))) +
  primitive.comp (ContinuousLinearMap.snd ℝ (E × E) C(I, E))

/-- Initial position plus the integral of velocity. -/
private def positionPath : Inputs E →L[ℝ] C(I, E) :=
  (ContinuousLinearMap.const ℝ I).comp
    ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.fst ℝ (E × E) C(I, E))) +
  primitive.comp velocityPath

private def phasePath : Inputs E →L[ℝ] C(I, E × E) :=
  pairPaths.comp (positionPath.prod velocityPath)

omit [CompleteSpace E] in
private theorem phase_at_rest (a : E) :
    phasePath ((a, 0), 0) = ContinuousMap.const I (a, 0) := by
  ext t <;> simp [phasePath, pairPaths, positionPath, velocityPath] <;> rfl

private theorem same_zero_derivative_on_paths {D R : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup R] [NormedSpace ℝ R]
    [CompleteSpace R] (F : C(D, R)) {a : D} (analytic : AnalyticAt ℝ F a)
    (zero : HasFDerivAt F (0 : D →L[ℝ] R) a) :
    HasFDerivAt (fun φ : C(I, D) => F.comp φ) (0 : C(I, D) →L[ℝ] C(I, R))
      (ContinuousMap.const I a) := by
  let N (φ : C(I, D)) := F.comp φ
  let c := ContinuousMap.const I a
  have hN : DifferentiableAt ℝ N c := (analytic_composition_on_paths F analytic).differentiableAt
  convert hN.hasFDerivAt using 1
  ext v t
  let ev := (ContinuousMap.evalCLM ℝ t : C(I, R) →L[ℝ] R)
  let input := (ContinuousMap.evalCLM ℝ t : C(I, D) →L[ℝ] D)
  have left := ev.hasFDerivAt.comp c hN.hasFDerivAt
  have right := zero.comp c input.hasFDerivAt
  have eq := left.unique right
  exact (congrArg (fun A : C(I, D) →L[ℝ] R => A v) eq).symm

/-- For an analytic acceleration field F vanishing to first order at (a,0),
there is an analytic choice of acceleration paths for all nearby initial data.
They solve the given second-order equation on the whole unit interval. -/
theorem analytic_acceleration_paths (F : C(E × E, E)) (a : E)
    (analytic : AnalyticAt ℝ F (a, 0)) (rest : F (a, 0) = 0)
    (zero : HasFDerivAt F (0 : E × E →L[ℝ] E) (a, 0)) :
    ∃ A : E × E → C(I, E), AnalyticAt ℝ A (a, 0) ∧ A (a, 0) = 0 ∧
      ∀ᶠ z in 𝓝 (a, (0 : E)), ∀ t : I,
        A z t = F (z.1 + primitive (ContinuousMap.const I z.2 + primitive (A z)) t,
          z.2 + primitive (A z) t) := by
  let u : Inputs E := ((a, 0), 0)
  let N (φ : C(I, E × E)) := F.comp φ
  let residual (z : Inputs E) : C(I, E) := z.2 - N (phasePath z)
  have hN : AnalyticAt ℝ N (phasePath u) :=
    phase_at_rest a ▸ analytic_composition_on_paths F analytic
  have hR : AnalyticAt ℝ residual u :=
    (ContinuousLinearMap.snd ℝ (E × E) C(I, E)).analyticAt u |>.sub
      (hN.comp (phasePath.analyticAt u))
  have dz : HasFDerivAt N (0 : C(I, E × E) →L[ℝ] C(I, E)) (phasePath u) := phase_at_rest a ▸
    same_zero_derivative_on_paths F analytic zero
  let snd := ContinuousLinearMap.snd ℝ (E × E) C(I, E)
  have dr : HasFDerivAt residual snd u := by
    have hp : HasFDerivAt (phasePath (E := E)) phasePath u := (phasePath (E := E)).hasFDerivAt
    have h := (snd.hasFDerivAt (x := u)).sub (dz.comp u hp)
    convert h using 1 <;> simp [residual, snd]
    rfl
  have invert :
      (fderiv ℝ residual u ∘L ContinuousLinearMap.inr ℝ (E × E) C(I, E)).IsInvertible := by
    rw [dr.fderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  let hω : ContDiffAt ℝ ω residual u := hR.contDiffAt
  let A := hω.implicitFunction (by simp) invert
  refine ⟨A, (hω.contDiffAt_implicitFunction (by simp) invert).analyticAt,
    hω.implicitFunction_apply_self (by simp) invert, ?_⟩
  have residual_zero : residual u = 0 := by
    change (0 : C(I, E)) - F.comp (phasePath ((a, 0), 0)) = 0
    rw [phase_at_rest]
    ext t
    simp [rest]
  filter_upwards [hω.eventually_apply_implicitFunction (by simp) invert] with z hz
  rw [residual_zero] at hz
  have eq := sub_eq_zero.mp hz
  exact fun t => congrArg (fun φ : C(I, E) => φ t) eq

/-- The endpoint at t=1 depends analytically on initial position and velocity.
The returned paths also start at the prescribed position and velocity. -/
theorem analytic_endpoint (F : C(E × E, E)) (a : E)
    (analytic : AnalyticAt ℝ F (a, 0)) (rest : F (a, 0) = 0)
    (zero : HasFDerivAt F (0 : E × E →L[ℝ] E) (a, 0)) :
    ∃ q v : E × E → C(I, E), AnalyticAt ℝ (fun z => q z 1) (a, 0) ∧
      ∀ᶠ z in 𝓝 (a, (0 : E)), q z 0 = z.1 ∧ v z 0 = z.2 ∧
        ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (prolong (q z)) (prolong (v z) t) (Ici t) t ∧
          HasDerivWithinAt (prolong (v z)) (F (prolong (q z) t, prolong (v z) t)) (Ici t) t := by
  obtain ⟨A, hA, _, hsolve⟩ := analytic_acceleration_paths F a analytic rest zero
  let q (z : E × E) := positionPath (z, A z)
  let v (z : E × E) := velocityPath (z, A z)
  refine ⟨q, v, (ContinuousMap.evalCLM ℝ (1 : I) : C(I, E) →L[ℝ] E).analyticAt _
    |>.comp ((positionPath (E := E)).analyticAt _ |>.comp (analyticAt_id.prod hA)), ?_⟩
  filter_upwards [hsolve] with z eq
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · simp [q, positionPath]
  · simp [v, velocityPath]
  have deriv (c : E) (f : C(I, E)) :
      HasDerivWithinAt (prolong (ContinuousMap.const I c + primitive f))
        (prolong f t) (Ici t) t := by
    exact (primitive_right_derivative f ht).const_add c
  refine ⟨deriv z.1 (v z), ?_⟩
  have h := deriv z.2 (A z)
  let s : I := ⟨t, ht.1, ht.2.le⟩
  have e : prolong (A z) t = F (prolong (q z) t, prolong (v z) t) := by
    change prolong (A z) s = F (prolong (q z) s, prolong (v z) s)
    simp only [prolong_at]
    exact eq s
  exact e ▸ h

end RicciFlowStacksProject.AnalyticFlow
end

/-! # Identifying the analytic endpoint with a supplied geometric solution -/
noncomputable section
open Set Filter
open scoped Topology ContDiff unitInterval
namespace RicciFlowStacksProject.AnalyticFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two trajectories of a continuously differentiable field agree on the
whole compact time interval once their initial values agree. -/
theorem same_trajectory {V : E → E} (smooth : ContDiff ℝ 1 V) {f g : ℝ → E}
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Icc 0 1))
    (hf : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt f (V (f t)) (Ici t) t)
    (hg : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt g (V (g t)) (Ici t) t)
    (initial : f 0 = g 0) : EqOn f g (Icc 0 1) := by
  let S := f '' Icc 0 1 ∪ g '' Icc 0 1
  have compact : IsCompact S := (isCompact_Icc.image_of_continuousOn cf).union
    (isCompact_Icc.image_of_continuousOn cg)
  have loc : LocallyLipschitzOn S V := by
    intro x _
    obtain ⟨K, U, hu, hL⟩ := smooth.locallyLipschitz x
    exact ⟨K, U, nhdsWithin_le_nhds hu, hL⟩
  obtain ⟨K, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact loc
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => S)
    (fun _ _ => hL) cf hf (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    cg hg (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) initial

/-- Suppose a given endpoint is realized for each small initial velocity by a
solution of the same second-order equation. Uniqueness identifies it with the
analytic endpoint constructed by the implicit function theorem. -/
theorem analytic_geometric_endpoint [CompleteSpace E] (F : C(E × E, E)) (a : E)
    (allAnalytic : ∀ z, AnalyticAt ℝ F z) (rest : F (a, 0) = 0)
    (zero : HasFDerivAt F (0 : E × E →L[ℝ] E) (a, 0)) (endpoint : E → E)
    (geometric : ∀ᶠ u in 𝓝 (0 : E), ∃ g : ℝ → E × E, ContinuousOn g (Icc 0 1) ∧
      g 0 = (a, u) ∧ (g 1).1 = endpoint u ∧ ∀ t ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt g ((g t).2, F (g t)) (Ici t) t) : AnalyticAt ℝ endpoint 0 := by
  obtain ⟨q, v, hq, hsolve⟩ := analytic_endpoint F a (allAnalytic _) rest zero
  have init : Tendsto (fun u : E => (a, u)) (𝓝 0) (𝓝 (a, 0)) :=
    continuousAt_const.prodMk continuousAt_id
  have eq : endpoint =ᶠ[𝓝 0] (fun u => q (a,u) 1) := by
    filter_upwards [geometric, init.eventually hsolve] with u geo sol
    obtain ⟨g, cg, start, last, derivative⟩ := geo
    obtain ⟨q0, v0, ode⟩ := sol
    let f (t : ℝ) := (prolong (q (a,u)) t, prolong (v (a,u)) t)
    let V (z : E × E) := (z.2, F z)
    have smooth : ContDiff ℝ 1 V := by
      rw [contDiff_iff_contDiffAt]
      intro z
      exact (analyticAt_snd.prod (allAnalytic z)).contDiffAt
    have same : EqOn f g (Icc 0 1) := by
      apply same_trajectory smooth
      · exact ((prolong (q (a,u))).continuous.prodMk (prolong (v (a,u))).continuous).continuousOn
      · exact cg
      · exact fun t ht => (ode t ht).1.prodMk (ode t ht).2
      · exact derivative
      · rw [start]
        exact Prod.ext ((prolong_at (q (a,u)) 0).trans q0) ((prolong_at (v (a,u)) 0).trans v0)
    exact last.symm.trans ((congrArg Prod.fst (same (show (1 : ℝ) ∈ Icc 0 1 by simp))).symm.trans
      (prolong_at (q (a,u)) 1))
  exact (hq.comp (analyticAt_const.prod analyticAt_id)).congr eq.symm
end RicciFlowStacksProject.AnalyticFlow
end

/-! # Analytic continuation of the metric identity in five Thurston models -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry Filter GC.Geometry Set
open scoped Topology Manifold ContDiff
namespace RicciFlowStacksProject.ModelContinuation
local notation "E" => ModelCoordinates

/-- The coordinate coframes are analytic in both the base point and the
tangent vector, for each of the five global coordinate models. -/
theorem coframe_analytic (k : CoordinateModel) {p v : E → E} {a : E}
    (hp : AnalyticAt ℝ p a) (hv : AnalyticAt ℝ v a) (i : Fin 3) :
    AnalyticAt ℝ (fun x => coordinateCoframe k (p x) (v x) i) a := by
  have P (j : Fin 3) : AnalyticAt ℝ (fun x => p x j) a :=
    ((EuclideanSpace.proj j : E →L[ℝ] ℝ).analyticAt _).comp hp
  have V (j : Fin 3) : AnalyticAt ℝ (fun x => v x j) a :=
    ((EuclideanSpace.proj j : E →L[ℝ] ℝ).analyticAt _).comp hv
  cases k <;> fin_cases i <;> dsimp [coordinateCoframe] <;> first
    | exact V _
    | exact ((P _).neg.rexp.mul (V _))
    | exact ((P _).rexp.mul (V _))
    | exact (V _).add ((P _).neg.rexp.mul (V _))
    | exact (V _).sub ((P _).mul (V _))

/-- Evaluate the actual model metric on any two analytic vector fields along
an analytic map. -/
theorem coordinate_metric_analytic (k : CoordinateModel) {f v w : E → E} {a : E}
    (hf : AnalyticAt ℝ f a) (hv : AnalyticAt ℝ v a) (hw : AnalyticAt ℝ w a) :
    AnalyticAt ℝ (fun x => (coordinateModelMetric k).inner (f x) (v x) (w x)) a := by
  simp only [coordinateModelMetric_inner, coordinateInner]
  exact Finset.analyticAt_fun_sum _ (fun i _ => (coframe_analytic k hf hv i).mul
    (coframe_analytic k hf hw i))

/-- The original and pulled-back metric coefficients are real analytic. An
isometry identity on a neighborhood of a single point therefore holds on the
entire connected coordinate domain. -/
theorem metric_identity_extends (k : CoordinateModel) {f : E → E} {U : Set E}
    (analytic : AnalyticOnNhd ℝ f U) (connected : IsPreconnected U) {a : E} (ha : a ∈ U)
    (initial : ∀ᶠ x in 𝓝 a, ∀ v w : E, (coordinateModelMetric k).inner (f x)
      (fderiv ℝ f x v) (fderiv ℝ f x w) = (coordinateModelMetric k).inner x v w) :
    ∀ x ∈ U, ∀ v w : E, (coordinateModelMetric k).inner (f x)
      (fderiv ℝ f x v) (fderiv ℝ f x w) = (coordinateModelMetric k).inner x v w := by
  intro x hx v w
  have deriv (y : E) (hy : y ∈ U) (z : E) : AnalyticAt ℝ (fun t => fderiv ℝ f t z) y :=
    ((ContinuousLinearMap.apply ℝ E z).analyticAt _).comp (analytic y hy).fderiv
  have left := fun y hy => coordinate_metric_analytic k (analytic y hy) (deriv y hy v)
    (deriv y hy w)
  have right : AnalyticOnNhd ℝ (fun t : E => (coordinateModelMetric k).inner t v w) U :=
    fun _ _ => coordinate_metric_analytic k analyticAt_id analyticAt_const analyticAt_const
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq left right connected ha
    (initial.mono fun _ ht => ht v w) hx

/-- Positivity now makes the extended derivative injective, and the equal
dimensions make it invertible. Thus the analytic continuation is still a local
diffeomorphism preserving the whole model metric. -/
theorem continued_local_isometry (k : CoordinateModel) {f : E → E} {U : Set E}
    (openU : IsOpen U) (analytic : AnalyticOnNhd ℝ f U) (connected : IsPreconnected U)
    {a : E} (ha : a ∈ U) (initial : ∀ᶠ x in 𝓝 a, ∀ v w : E,
      (coordinateModelMetric k).inner (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) =
        (coordinateModelMetric k).inner x v w) :
    ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x ∧
      ∀ v w : E, (coordinateModelMetric k).inner (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) =
        (coordinateModelMetric k).inner x v w := by
  have metric := metric_identity_extends k analytic connected ha initial
  have invert (y : E) (hy : y ∈ U) : (fderiv ℝ f y).IsInvertible := by
    have inj : Function.Injective (fderiv ℝ f y) := by
      apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective (fderiv ℝ f y).toLinearMap)
      rw [LinearMap.ker_eq_bot']
      intro v hv
      by_contra ne
      have eq := metric y hy v v
      change fderiv ℝ f y v = 0 at hv
      rw [hv, coordinateModelMetric_inner, coordinateModelMetric_inner] at eq
      have zero : coordinateInner k (f y) 0 0 = 0 := by
        simp [coordinateInner, coordinateCoframe_zero]
      rw [zero] at eq
      exact (ne_of_gt (coordinateInner_pos k y v ne)) eq.symm
    exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ f y)
      (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr
        ((LinearMap.injective_iff_surjective (f := (fderiv ℝ f y).toLinearMap)).mp inj)), rfl⟩
  intro x hx
  refine ⟨?_, metric x hx⟩
  apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    openU hx
  · intro y hy
    exact (analytic y hy).contDiffAt.contMDiffAt.contMDiffWithinAt
  · simpa only [mfderiv_eq_fderiv, ContinuousLinearMap.isInvertible_equiv_comp,
      ContinuousLinearMap.isInvertible_comp_equiv] using invert x hx

end RicciFlowStacksProject.ModelContinuation
end

/-! # The geodesic equations of the five global-coordinate Thurston metrics -/
noncomputable section
open DifferentialGeometry GC.Geometry Filter Set Bundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Manifold ContDiff Topology
namespace RicciFlowStacksProject.ModelContinuation
local notation "E" => ModelCoordinates
local notation "ι" => Fin (Module.finrank ℝ ModelCoordinates)

/-- The coordinate Gram matrix in the native geodesic equation has analytic entries. -/
theorem gram_analytic (k : CoordinateModel) (a x : E) (i j : ι) :
    AnalyticAt ℝ (fun y : E => chartGramMatrix (coordinateModelMetric k) a y i j) x := by
  have basis (y : E) (l : ι) : chartBasisVecFiber (I := 𝓡 3) a l y = chartModelBasis E l := by
    change (trivializationAt E (TangentSpace (𝓡 3)) a).symmL ℝ y _ = _
    rw [TangentBundle.symmL_model_space]
    rfl
  simp_rw [chartGramMatrix_apply, basis]
  exact coordinate_metric_analytic k analyticAt_id analyticAt_const analyticAt_const

private theorem det_analytic {D n : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Fintype n] [DecidableEq n] {M : D → Matrix n n ℝ} {a : D}
    (h : ∀ i j, AnalyticAt ℝ (fun x => M x i j) a) :
    AnalyticAt ℝ (fun x => (M x).det) a := by
  simp_rw [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ (fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ (fun i _ => h (σ i) i)))

private theorem inverse_analytic {D n : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Fintype n] [DecidableEq n] {M : D → Matrix n n ℝ} {a : D}
    (h : ∀ i j, AnalyticAt ℝ (fun x => M x i j) a) (hd : (M a).det ≠ 0) (i j : n) :
    AnalyticAt ℝ (fun x => (M x)⁻¹ i j) a := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  apply ((det_analytic h).inv hd).mul
  apply det_analytic
  intro r c
  by_cases eq : r = j
  · subst r
    simp only [Matrix.updateRow_self]
    apply analyticAt_const
  · simpa only [Matrix.updateRow_ne eq] using h r c

/-- The connection coefficients are analytic. The inverse Gram matrix is
analytic because its determinant is positive at the observation point. -/
theorem christoffel_analytic (k : CoordinateModel) (a x : E) (i j l : ι) :
    AnalyticAt ℝ (chartChristoffel (coordinateModelMetric k) a i j l) x := by
  let g := coordinateModelMetric k
  have hx : x ∈ (trivializationAt E (TangentSpace (𝓡 3)) a).baseSet := Set.mem_univ x
  have nonzero := (chartGramMatrix_posDef g a hx).det_pos.ne'
  have H (m n : ι) : AnalyticAt ℝ (chartGramOnE g a m n) x := by
    exact gram_analytic k a x m n
  have deriv (r m n : ι) : AnalyticAt ℝ (partialDeriv r (chartGramOnE g a m n)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (chartModelBasis E r)).analyticAt _).comp (H m n).fderiv
  unfold chartChristoffel
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_sum
  intro r _
  apply AnalyticAt.mul
  · exact inverse_analytic (gram_analytic k a x) nonzero l r
  · exact ((deriv i r j).add (deriv j r i)).sub (deriv r i j)

/-- The actual acceleration in the geodesic equation, in the single global chart. -/
def coordinateAcceleration (k : CoordinateModel) (z : E × E) : E :=
  -chartChristoffelContraction (coordinateModelMetric k) 0 z.2 z.2 z.1

/-- The native acceleration is real analytic in position and velocity. -/
theorem acceleration_analytic (k : CoordinateModel) (z : E × E) :
    AnalyticAt ℝ (coordinateAcceleration k) z := by
  unfold coordinateAcceleration
  apply AnalyticAt.neg
  simp_rw [chartChristoffelContraction_def]
  apply Finset.analyticAt_fun_sum
  intro l _
  apply AnalyticAt.fun_smul _ analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  have coord (r : ι) : AnalyticAt ℝ (fun y : E × E => chartCoord r y.2) z :=
    (((chartModelBasis E).coord r).toContinuousLinearMap.analyticAt _).comp analyticAt_snd
  exact (((christoffel_analytic k 0 z.1 i j l).comp analyticAt_fst).mul (coord i)).mul (coord j)

/-- Quadratic dependence on velocity makes both the acceleration and its
whole first derivative vanish at a resting state. -/
theorem resting_acceleration (k : CoordinateModel) (a : E) :
    coordinateAcceleration k (a, 0) = 0 ∧
      HasFDerivAt (coordinateAcceleration k) (0 : E × E →L[ℝ] E) (a, 0) := by
  let F := coordinateAcceleration k
  have rest : F (a, 0) = 0 := by
    simp only [F, coordinateAcceleration, chartChristoffelContraction_zero_left, neg_zero]
  refine ⟨rest, ?_⟩
  have D := (acceleration_analytic k (a, 0)).differentiableAt.hasFDerivAt
  suffices h : fderiv ℝ F (a, 0) = 0 by
    exact h ▸ D
  apply ContinuousLinearMap.ext
  intro u
  let q (s : ℝ) := a + s • u.1
  have dq : HasDerivAt q u.1 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const u.1).const_add a
  have dv : HasDerivAt (fun s : ℝ => s • u.2) u.2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const u.2
  let c (s : ℝ) := (q s, s • u.2)
  have dc : HasDerivAt c u 0 := dq.prodMk dv
  have c0 : c 0 = (a,0) := by simp [c,q]
  have hleft : HasDerivAt (fun s => F (c s)) (fderiv ℝ F (a,0) u) 0 :=
    by
      have h : HasFDerivAt F (fderiv ℝ F (a,0)) (c 0) := by rw [c0]; exact D
      exact h.comp_hasDerivAt 0 dc
  have dr : DifferentiableAt ℝ (fun s : ℝ => F (q s, u.2)) 0 :=
    (acceleration_analytic k _).differentiableAt.comp 0
      (dq.differentiableAt.prodMk (differentiableAt_const _))
  have ds : HasDerivAt (fun s : ℝ => s*s) 0 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))
    change HasDerivAt (fun s : ℝ => s*s) (1*0+0*1) 0 at h
    simpa only [mul_zero,zero_mul,add_zero] using h
  have hright := ds.smul dr.hasDerivAt
  have eq (s : ℝ) : F (c s) = (s*s) • F (q s, u.2) := by
    simp only [F, c, coordinateAcceleration, chartChristoffelContraction_smul_smul, smul_neg]
  have hzero : HasDerivAt (fun s => F (c s)) 0 0 := by
    simp_rw [eq]
    change HasDerivAt (fun s : ℝ => (s*s) • F (q s, u.2))
      ((0*0 : ℝ) • deriv (fun s : ℝ => F (q s,u.2)) 0 + (0 : ℝ) • F (q 0,u.2)) 0 at hright
    simpa only [mul_zero, zero_smul, add_zero] using hright
  exact hleft.unique hzero

end RicciFlowStacksProject.ModelContinuation
end

/-! # Analyticity of the actual Riemannian exponential in the five coordinate models -/
noncomputable section
open DifferentialGeometry GC.Geometry Set Filter
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open scoped Manifold ContDiff Topology
namespace RicciFlowStacksProject.ModelContinuation
local notation "E" => ModelCoordinates

/-- At every center the exponential of the given Riemannian metric is analytic
near the zero tangent vector. Its defining maximal geodesic solves the same
initial value problem as the endpoint constructed in the path space. -/
theorem model_exponential_analytic (k : CoordinateModel) (a : E) :
    AnalyticAt ℝ (fun u : E => expMap (coordinateModelMetric k) a u) 0 := by
  let g := coordinateModelMetric k
  let F : C(E × E, E) := ⟨coordinateAcceleration k,
    continuous_iff_continuousAt.mpr (fun z => (acceleration_analytic k z).continuousAt)⟩
  obtain ⟨rest, zero⟩ := resting_acceleration k a
  apply AnalyticFlow.analytic_geometric_endpoint F a (acceleration_analytic k) rest zero
  obtain ⟨r, hr, properties⟩ := exists_maximalGeodesic_local_properties g a
  obtain ⟨d, hd, equation⟩ := radial_maximalGeodesic_hasGeodesicEquationAt_of_small g a
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hr hd)] with u hu
  have small : ‖u‖ < min r d := by simpa only [Metric.mem_ball, dist_zero_right] using hu
  obtain ⟨s, t, hs, ht, cont, vel, _⟩ := properties (small.trans_le (min_le_left _ _))
  let γ : ℝ → E := maximalGeodesic g a u
  have data (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
      HasDerivAt γ (deriv γ l) l ∧ HasDerivAt (deriv γ) (F (γ l, deriv γ l)) l := by
    have hc : ContinuousAt γ l := cont.continuousAt <| isOpen_Ioo.mem_nhds
      ⟨hs.trans_le hl.1, hl.2.trans_lt ht⟩
    have hgeom : HasGeodesicEquationAt (I := 𝓡 3) g γ l :=
      equation (small.trans_le (min_le_right _ _)) l ⟨by linarith [hl.1], by linarith [hl.2]⟩
    have mem : γ l ∈ (chartAt E (0 : E)).source := Set.mem_univ _
    have hp := (hasGeodesicEquationAt_fixedChart_eventually_hasDerivAt g 0 hc mem hgeom).self_of_nhds
    have hv := hasGeodesicEquationAt_fixedChart_hasDerivAt_velocity g 0 hc mem hgeom
    exact ⟨hp, hv⟩
  have h0 : deriv γ 0 = u := by
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 1 = u at vel
    rw [mfderiv_eq_fderiv] at vel
    change fderiv ℝ γ 0 1 = u at vel
    simpa only [fderiv_apply_one_eq_deriv] using vel
  refine ⟨fun l => (γ l, deriv γ l), ?_, ?_, rfl, ?_⟩
  · exact fun l hl => ((data l hl).1.continuousAt.prodMk
      (data l hl).2.continuousAt).continuousWithinAt
  · exact Prod.ext (maximalGeodesic_zero g a u) h0
  · exact fun l hl => ((data l (Ico_subset_Icc_self hl)).1.prodMk
      (data l (Ico_subset_Icc_self hl)).2).hasDerivWithinAt

end RicciFlowStacksProject.ModelContinuation
end

/-! # The exponential and logarithm on a single analytic normal neighborhood -/
noncomputable section
open DifferentialGeometry GC.Geometry Filter Set Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Topology Manifold ContDiff
namespace RicciFlowStacksProject.ModelContinuation
local notation "E" => ModelCoordinates

/-- The first variation at zero initial velocity is the identity. -/
theorem model_exponential_derivative (k : CoordinateModel) (a : E) :
    HasFDerivAt (fun v : E => expMap (coordinateModelMetric k) a v)
      (ContinuousLinearMap.id ℝ E) 0 := by
  have d := mfderiv_expMap_at_zero (coordinateModelMetric k) a
  rw [mfderiv_eq_fderiv] at d
  have hd : fderiv ℝ (fun v : E => expMap (coordinateModelMetric k) a v) 0 =
      ContinuousLinearMap.id ℝ E := ContinuousLinearMap.ext (fun v =>
        congrArg (fun L : E →L[ℝ] E => L v) d)
  exact hd ▸ (model_exponential_analytic k a).differentiableAt.hasFDerivAt

/-- The forward chart is the actual exponential on a ball of tangent vectors;
the logarithm is its analytic inverse everywhere on the chart image. -/
theorem analytic_normal_ball (k : CoordinateModel) (a : E) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph E E), 0 < r ∧ e.source = ball 0 r ∧
      (e : E → E) = expMap (coordinateModelMetric k) a ∧ e 0 = a ∧
      AnalyticOnNhd ℝ e e.source ∧ AnalyticOnNhd ℝ e.symm e.target := by
  let exp := fun v : E => expMap (coordinateModelMetric k) a v
  have analytic : AnalyticAt ℝ exp 0 := model_exponential_analytic k a
  have regular : ContDiffAt ℝ ω exp 0 := analytic.contDiffAt
  let idE := ContinuousLinearEquiv.refl ℝ E
  have diff : HasFDerivAt exp (idE : E →L[ℝ] E) 0 := model_exponential_derivative k a
  let h := regular.toOpenPartialHomeomorph exp diff (by simp)
  have zero : (0 : E) ∈ h.source := regular.mem_toOpenPartialHomeomorph_source diff (by simp)
  have inverse : AnalyticAt ℝ (h.symm : E → E) (h 0) :=
    (regular.to_localInverse diff (by simp)).analyticAt
  have good : ∀ᶠ v in 𝓝 (0 : E), v ∈ h.source ∧ AnalyticAt ℝ exp v ∧
      AnalyticAt ℝ (h.symm : E → E) (h v) := by
    filter_upwards [h.open_source.mem_nhds zero, analytic.eventually_analyticAt,
      (h.continuousAt zero).eventually inverse.eventually_analyticAt] with v hv ha hb
    exact ⟨hv, ha, hb⟩
  obtain ⟨r, hr, subset⟩ := Metric.mem_nhds_iff.mp good
  let e := h.restrOpen (ball 0 r) isOpen_ball
  have src : e.source = ball 0 r := inter_eq_right.mpr (fun x hx => (subset hx).1)
  refine ⟨r,e,hr,src,rfl,expMap_zero _ a,fun v hv => (subset (src ▸ hv)).2.1, ?_⟩
  intro x hx
  have hv : e.symm x ∈ ball 0 r := src ▸ e.map_target hx
  have hh : AnalyticAt ℝ (e.symm : E → E) (e (e.symm x)) := (subset hv).2.2
  rwa [e.right_inv hx] at hh

/-- The formula taking a tangent vector through A and exponentiating at b
is analytic on exactly the part of the chart on which both normal charts apply. -/
theorem normal_candidate_analytic {a b : OpenPartialHomeomorph E E}
    (logA : AnalyticOnNhd ℝ (a.symm : E → E) a.target)
    (expB : AnalyticOnNhd ℝ (b : E → E) b.source) (A : E →L[ℝ] E) :
    AnalyticOnNhd ℝ (fun x => b (A (a.symm x))) (a.target ∩ (A ∘ a.symm) ⁻¹' b.source) :=
  fun x hx => (expB _ hx.2).comp ((A.analyticAt _).comp (logA x hx.1))

end RicciFlowStacksProject.ModelContinuation
end

/-! # A local isometry in normal coordinates is its tangent isometry -/
noncomputable section
open DifferentialGeometry GC.Geometry Set Filter Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Topology Manifold ContDiff
namespace RicciFlowStacksProject.ModelContinuation
local notation "E" => ModelCoordinates

/-- The radial geodesic at a center, parametrized through its initial velocity. -/
def ray (k : CoordinateModel) (a v : E) (s : ℝ) := expMap (coordinateModelMetric k) a (s • v)

private theorem ray_start (k : CoordinateModel) (a v : E) :
    ray k a v 0 = a ∧ HasDerivAt (ray k a v) v 0 := by
  refine ⟨?_, ?_⟩
  · unfold ray
    rw [zero_smul]
    exact expMap_zero _ a
  have dv : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have de : HasFDerivAt (expMap (coordinateModelMetric k) a) (ContinuousLinearMap.id ℝ E)
      ((0 : ℝ) • v) := by rw [zero_smul]; exact model_exponential_derivative k a
  exact de.comp_hasDerivAt 0 dv

/-- Radial paths for all sufficiently small initial velocities remain in any
prescribed neighborhood of the center on the entire time interval. -/
theorem small_rays (k : CoordinateModel) (a : E) {U : Set E} (hU : U ∈ 𝓝 a) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ s ∈ Ioo (-1 : ℝ) 2,
      ray k a v s ∈ U ∧ IsGeodesicAt (coordinateModelMetric k) (ray k a v) s := by
  let g := coordinateModelMetric k
  let exp : E → E := expMap g a
  have analytic : AnalyticAt ℝ exp 0 := model_exponential_analytic k a
  have h0 : exp 0 = a := expMap_zero _ _
  have good : ∀ᶠ w in 𝓝 (0 : E), AnalyticAt ℝ exp w ∧ exp w ∈ U :=
    analytic.eventually_analyticAt.and (analytic.continuousAt (h0 ▸ hU))
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp good
  obtain ⟨d,hd,equation⟩ := radial_maximalGeodesic_hasGeodesicEquationAt_of_small g a
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min (half_pos hr) hd)] with v hv
  have small : ‖v‖ < min (r/2) d := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have stays (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 2) : s • v ∈ ball 0 r := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs]
    have bound : |s| ≤ 2 := (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩).le
    exact (mul_le_mul_of_nonneg_right bound (norm_nonneg v)).trans_lt
      (by linarith [small.trans_le (min_le_left _ _)])
  have cont : ContinuousOn (ray k a v) (Ioo (-1 : ℝ) 2) := by
    intro s hs
    have line : ContinuousAt (fun l : ℝ => l • v) s := by fun_prop
    exact ((inside (stays s hs)).1.continuousAt.comp (f := fun l : ℝ => l • v) line).continuousWithinAt
  have geo : IsGeodesicOn g (ray k a v) (Ioo (-1 : ℝ) 2) := by
    have eq : ray k a v = maximalGeodesic g a v := funext fun s => expMap_smul g a v s
    rw [eq]
    exact equation (small.trans_le (min_le_right _ _))
  exact fun s hs => ⟨(inside (stays s hs)).2,
    Geometry.isGeodesicAt_of_isGeodesicOn g (isOpen_Ioo.mem_nhds hs) geo cont⟩

private theorem geodesic_phase (k : CoordinateModel) {γ : ℝ → E} {t : ℝ}
    (h : IsGeodesicAt (coordinateModelMetric k) γ t) :
    HasDerivAt (fun s => (γ s, deriv γ s)) (deriv γ t, coordinateAcceleration k (γ t,deriv γ t)) t := by
  have eq := h.hasGeodesicEquationAt (coordinateModelMetric k)
  have ht : γ t ∈ (chartAt E (0 : E)).source := Set.mem_univ _
  have x := (hasGeodesicEquationAt_fixedChart_eventually_hasDerivAt _ 0 h.continuousAt ht eq).self_of_nhds
  have v := hasGeodesicEquationAt_fixedChart_hasDerivAt_velocity _ 0 h.continuousAt ht eq
  exact x.prodMk v

/-- A local isometry sends short radial geodesics to the radial geodesics
with the transported initial velocities, including their time-one endpoints. -/
theorem intertwines_exponential (k : CoordinateModel)
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) E E ∞) (a : E) (ha : a ∈ e.source)
    (metric : ∀ x ∈ e.source, ∀ v w : TangentSpace (𝓡 3) x,
      (coordinateModelMetric k).inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)
        (mfderiv (𝓡 3) (𝓡 3) e x w) = (coordinateModelMetric k).inner x v w) :
    ∀ᶠ v in 𝓝 (0 : E), e (expMap (coordinateModelMetric k) a v) =
      expMap (coordinateModelMetric k) (e a) (fderiv ℝ (e : E → E) a v) := by
  let g := coordinateModelMetric k
  let A := fderiv ℝ (e : E → E) a
  have mapAt : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ e e.source :=
    fun x => e.isLocalDiffeomorphAt _ _ _ x.2
  have src := small_rays k a (e.open_source.mem_nhds ha)
  have dst := small_rays k (e a) (show Set.univ ∈ 𝓝 (e a) from univ_mem)
  have push : Tendsto A (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using A.continuous.tendsto 0
  filter_upwards [src, push.eventually dst] with v hv hw
  let x (t : ℝ) := e (ray k a v t)
  let y := ray k (e a) (A v)
  let V (z : E × E) := (z.2, coordinateAcceleration k z)
  have regular : ContDiff ℝ 1 V := contDiff_iff_contDiffAt.mpr
    fun z => (analyticAt_snd.prod (acceleration_analytic k z)).contDiffAt
  have phases (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => (x s, deriv x s)) (V (x t, deriv x t)) t ∧
      HasDerivAt (fun s => (y s, deriv y s)) (V (y t, deriv y t)) t := by
    have ht' : t ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hs, hγ⟩ := hv t ht'
    exact ⟨geodesic_phase k (isGeodesicAt_map_of_local_isometry_on g g e.open_source mapAt
      (fun p hp v w => (metric p hp v w).symm) hs hγ), geodesic_phase k (hw t ht').2⟩
  obtain ⟨sx, dx⟩ := ray_start k a v
  obtain ⟨sy, dy⟩ := ray_start k (e a) (A v)
  have diff : HasFDerivAt (e : E → E) A a :=
    (mdifferentiableAt_iff_differentiableAt.mp (e.mdifferentiableAt (by simp) ha)).hasFDerivAt
  have start : (x 0, deriv x 0) = (y 0, deriv y 0) := by
    apply Prod.ext
    · exact (congrArg e sx).trans sy.symm
    · have h : HasFDerivAt (e : E → E) A (ray k a v 0) := by rw [sx]; exact diff
      exact (h.comp_hasDerivAt 0 dx).deriv.trans dy.deriv.symm
  have same := AnalyticFlow.same_trajectory regular
    (fun t ht => (phases t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (phases t ht).2.continuousAt.continuousWithinAt)
    (fun t ht => (phases t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => (phases t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt) start
  have he := congrArg Prod.fst (same (show (1 : ℝ) ∈ Icc 0 1 by simp))
  change e (expMap g a ((1 : ℝ) • v)) = expMap g (e a) ((1 : ℝ) • A v) at he
  simpa only [one_smul] using he

end RicciFlowStacksProject.ModelContinuation
end

/-! # A common neighborhood for all local isometry germs fixing the origin -/
noncomputable section
open DifferentialGeometry GC.Geometry Set Filter Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Topology Manifold ContDiff
open RicciFlowStacksProject.MetricDevelopment
namespace RicciFlowStacksProject.ModelContinuation
local notation "E" => ModelCoordinates

/-- A fixed Euclidean ball maps inside the prescribed tangent ball under every
isometry of one positive quadratic form. Compactness of a single sphere gives
a positive lower bound that works for every such linear map. -/
theorem uniform_tangent_ball (k : CoordinateModel) {r : ℝ} (hr : 0 < r) :
    ∃ d > (0 : ℝ), d ≤ r ∧ ∀ A : E →L[ℝ] E,
      (∀ v, coordinateInner k 0 (A v) (A v) = coordinateInner k 0 v v) →
      MapsTo A (ball 0 d) (ball 0 r) := by
  let B := coordinateBilinear k 0
  let Q (v : E) := B v v
  have Qeq (v : E) : Q v = coordinateInner k 0 v v := coordinateBilinear_apply _ _ _ _
  have continuousQ : Continuous Q := B.continuous₂.comp (continuous_id.prodMk continuous_id)
  have pos (v : E) (hv : v ∈ sphere 0 r) : 0 < Q v := by
    rw [Qeq]
    apply coordinateInner_pos k 0 v
    rintro rfl
    have h : (0 : ℝ) = r := by simpa only [mem_sphere_zero_iff_norm, norm_zero] using hv
    exact hr.ne h
  obtain ⟨c, hc, lower⟩ := (isCompact_sphere (0 : E) r).exists_forall_le' continuousQ.continuousOn pos
  have atZero : Q 0 = 0 := by simp [Q]
  have near : ∀ᶠ v in 𝓝 (0 : E), Q v < c :=
    continuousQ.continuousAt.eventually_lt continuousAt_const (atZero ▸ hc)
  obtain ⟨s,hs,small⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨min s r, lt_min hs hr, min_le_right _ _, ?_⟩
  intro A iso v hv
  have hv' := small (Metric.ball_subset_ball (min_le_left _ _) hv)
  have eq : Q (A v) = Q v := by simpa only [Qeq] using iso v
  by_contra hn
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hn
  have hAv : 0 < ‖A v‖ := hr.trans_le hn
  let t := r / ‖A v‖
  have ht : 0 ≤ t := div_nonneg hr.le hAv.le
  have ht1 : t ≤ 1 := (div_le_one hAv).mpr hn
  have onSphere : t • A v ∈ sphere 0 r := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact div_mul_cancel₀ r hAv.ne'
  have scale : Q (t • A v) = t*t*Q (A v) := by
    change B (t • A v) (t • A v) = _
    rw [ContinuousLinearMap.map_smul₂,ContinuousLinearMap.map_smul]
    change t * (t * Q (A v)) = _
    ring
  have nonneg : 0 ≤ Q (A v) := by
    rcases eq_or_ne (A v) 0 with z | nz
    · rw [z,atZero]
    · rw [Qeq]; exact (coordinateInner_pos k 0 _ nz).le
  have le : Q (t • A v) ≤ Q (A v) := by
    rw [scale]
    exact mul_le_of_le_one_left nonneg ((mul_le_mul_of_nonneg_right ht1 ht).trans (by simpa only [one_mul] using ht1))
  exact (not_lt_of_ge ((lower _ onSphere).trans le)) (eq ▸ hv')

/-- The normal formula supplies an analytic continuation across one fixed
connected neighborhood for *every* metric isometry germ fixing the origin. -/
theorem extend_origin_germs (k : CoordinateModel) :
    ∃ U : Set E, IsOpen U ∧ (0 : E) ∈ U ∧ IsPreconnected U ∧
      ∀ (e : PartialDiffeomorph (𝓡 3) (𝓡 3) E E ∞), (0 : E) ∈ e.source → e 0 = 0 →
        isometricPatch (coordinateModelMetric k) (coordinateModelMetric k) e →
        ∃ f : E → E, f =ᶠ[𝓝 0] (e : E → E) ∧ AnalyticOnNhd ℝ f U ∧
          ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x ∧ ∀ v w : E,
            (coordinateModelMetric k).inner (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) =
              (coordinateModelMetric k).inner x v w := by
  obtain ⟨r, h, hr, src, hexp, hzero, forward, backward⟩ := analytic_normal_ball k 0
  obtain ⟨d,hd,dr,control⟩ := uniform_tangent_ball k hr
  let c := h.restrOpen (ball 0 d) isOpen_ball
  have srcC : c.source = ball 0 d := inter_eq_right.mpr (src ▸ ball_subset_ball dr)
  have h0 : (0 : E) ∈ c.source := srcC ▸ mem_ball_self hd
  have c0 : c 0 = 0 := hzero
  have zeroIn : (0 : E) ∈ c.target := c0 ▸ c.map_source h0
  have cn : IsPreconnected c.target := by
    rw [← c.image_source_eq_target]
    exact (srcC ▸ (convex_ball (0 : E) d).isPreconnected).image c c.continuousOn
  refine ⟨c.target,c.open_target,zeroIn,cn,?_⟩
  intro e he fix iso
  let A := fderiv ℝ (e : E → E) 0
  have native x (hx : x ∈ e.source) (v w : E) :
      (coordinateModelMetric k).inner (e x) (fderiv ℝ (e : E → E) x v)
        (fderiv ℝ (e : E → E) x w) = (coordinateModelMetric k).inner x v w := by
    have val := iso x hx v w
    rw [mfderiv_eq_fderiv] at val
    exact val
  have Aiso (v : E) : coordinateInner k 0 (A v) (A v) = coordinateInner k 0 v v := by
    have eq := native 0 he v v
    rw [fix, coordinateModelMetric_inner, coordinateModelMetric_inner] at eq
    exact eq
  let f (x : E) := h (A (h.symm x))
  have far : AnalyticOnNhd ℝ f c.target := by
    intro x hx
    have u : c.symm x ∈ ball 0 d := srcC ▸ c.map_target hx
    exact normal_candidate_analytic backward forward A x ⟨hx.1, src ▸ control A Aiso u⟩
  have origin : h.symm 0 = 0 := by simpa only [hzero] using h.left_inv h0.1
  have natural := intertwines_exponential k e 0 he iso
  rw [fix] at natural
  have eq : f =ᶠ[𝓝 0] (e : E → E) := by
    have tend : Tendsto (h.symm : E → E) (𝓝 0) (𝓝 0) := by
      have ht := h.symm.continuousAt zeroIn.1
      change Tendsto (h.symm : E → E) (𝓝 0) (𝓝 (h.symm 0)) at ht
      rwa [origin] at ht
    filter_upwards [tend.eventually natural, c.open_target.mem_nhds zeroIn] with x hx hc
    rw [← hexp] at hx
    change e (h (h.symm x)) = h (A (h.symm x)) at hx
    rw [h.right_inv hc.1] at hx
    exact hx.symm
  have initial : ∀ᶠ x in 𝓝 (0 : E), ∀ v w : E, (coordinateModelMetric k).inner (f x)
      (fderiv ℝ f x v) (fderiv ℝ f x w) = (coordinateModelMetric k).inner x v w := by
    filter_upwards [eq,eq.fderiv (𝕜 := ℝ),e.open_source.mem_nhds he] with x hx hdx hsrc v w
    rw [hx,hdx]
    exact native x hsrc v w
  exact ⟨f,eq,far,continued_local_isometry k c.open_target far cn zeroIn initial⟩

end RicciFlowStacksProject.ModelContinuation
end

/-! # A common open ball for isometry germs at different centers and targets -/
noncomputable section
open DifferentialGeometry GC.Geometry Set Filter Metric
open scoped Topology Manifold ContDiff
open RicciFlowStacksProject.MetricDevelopment
namespace RicciFlowStacksProject.ModelContinuation
local notation "E" => ModelCoordinates
local notation "Patch" => PartialDiffeomorph (𝓡 3) (𝓡 3) E E ∞

/-- An analytic local isometry on the given open domain. -/
structure MetricMapOn (k : CoordinateModel) (f : E → E) (U : Set E) : Prop where
  analytic : AnalyticOnNhd ℝ f U
  smoothLocal : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x
  metric : ∀ x ∈ U, ∀ v w : E, (coordinateModelMetric k).inner (f x)
    (fderiv ℝ f x v) (fderiv ℝ f x w) = (coordinateModelMetric k).inner x v w

theorem MetricMapOn.mono {k : CoordinateModel} {f : E → E} {U V : Set E}
    (hf : MetricMapOn k f V) (hUV : U ⊆ V) : MetricMapOn k f U :=
  ⟨fun x hx => hf.analytic x (hUV hx), fun x hx => hf.smoothLocal x (hUV hx),
    fun x hx => hf.metric x (hUV hx)⟩

theorem MetricMapOn.comp {k : CoordinateModel} {f g : E → E} {U V : Set E}
    (hf : MetricMapOn k f U) (hg : MetricMapOn k g V) (image : MapsTo f U V) :
    MetricMapOn k (g ∘ f) U := by
  refine ⟨fun x hx => (hg.analytic _ (image hx)).comp (hf.analytic x hx),
    fun x hx => (hf.smoothLocal x hx).comp (𝓡 3) E (hg.smoothLocal _ (image hx)), ?_⟩
  intro x hx v w
  rw [fderiv_comp x (hg.analytic _ (image hx)).differentiableAt (hf.analytic x hx).differentiableAt]
  exact (hg.metric _ (image hx) _ _).trans (hf.metric x hx v w)

private theorem shift_full (k : CoordinateModel) (a b : E) :
    MetricMapOn k (coordinateShift k a b) univ := by
  refine ⟨fun x _ => ?_, fun x _ => (coordinateShiftDiffeomorph k a b).isLocalDiffeomorph x, ?_⟩
  · exact analyticAt_const.add (((coordinateShiftLinear k a b).analyticAt _).comp
      (analyticAt_id.sub analyticAt_const))
  · intro x _ v w
    rw [(coordinateShift_hasFDerivAt k a b x).fderiv,coordinateModelMetric_inner,
      coordinateModelMetric_inner]
    exact coordinateShift_preserves_inner k a b x v w

private theorem shift_patch (k : CoordinateModel) (a b : E) :
    isometricPatch (coordinateModelMetric k) (coordinateModelMetric k)
      (coordinateShiftDiffeomorph k a b).toPartialDiffeomorph := by
  intro x _ v w
  rw [mfderiv_eq_fderiv]
  exact (shift_full k a b).metric x trivial v w

/-- The affine model symmetry which takes the first point to the origin depends
continuously on both the center and the point to which it is applied. -/
theorem recenter_continuous (k : CoordinateModel) :
    Continuous (fun z : E × E => coordinateShift k z.1 0 z.2) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph.isEmbedding.continuous_iff.mpr
  apply continuous_pi
  intro i
  cases k <;> fin_cases i <;> simp [coordinateShift,coordinateShiftLinear] <;> fun_prop

set_option maxHeartbeats 1600000 in
/-- For each center a there is a single connected neighborhood V on which all
local isometry germs based at any x in V extend, including all possible image points. -/
theorem common_chart_for_germs (k : CoordinateModel) (a : E) :
    ∃ V : Set E, IsOpen V ∧ a ∈ V ∧ IsPreconnected V ∧ ∀ x ∈ V, ∀ e : Patch,
      x ∈ e.source → isometricPatch (coordinateModelMetric k) (coordinateModelMetric k) e →
      ∃ f : E → E, f =ᶠ[𝓝 x] (e : E → E) ∧ MetricMapOn k f V := by
  obtain ⟨U,ho,h0,_,extend⟩ := extend_origin_germs k
  have near : (fun z : E × E => coordinateShift k z.1 0 z.2) ⁻¹' U ∈ 𝓝 (a,a) :=
    (recenter_continuous k).continuousAt.preimage_mem_nhds <|
      ho.mem_nhds (by simpa only [coordinateShift_self] using h0)
  obtain ⟨P,hP,Q,hQ,inside⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hP hQ)
  let V := ball a r
  refine ⟨V,isOpen_ball,mem_ball_self hr,(convex_ball a r).isPreconnected,?_⟩
  intro x hx e he iso
  let b := e x
  let T := coordinateShiftDiffeomorph k 0 x
  let S := coordinateShiftDiffeomorph k b 0
  let n := (T.toPartialDiffeomorph.trans e).trans S.toPartialDiffeomorph
  have T0 : T 0 = x := coordinateShift_self k 0 x
  have S0 : S (e x) = 0 := coordinateShift_self k b 0
  have zeroN : (0 : E) ∈ n.source := by
    refine ⟨⟨Set.mem_univ _, ?_⟩, Set.mem_univ _⟩
    change T 0 ∈ e.source
    rwa [T0]
  have fixed : n 0 = 0 := by change S (e (T 0)) = 0; rwa [T0]
  have ni : isometricPatch (coordinateModelMetric k) (coordinateModelMetric k) n :=
    ((shift_patch k 0 x).trans iso).trans (shift_patch k b 0)
  obtain ⟨f,eq,an,hm⟩ := extend n zeroN fixed ni
  let recenter := coordinateShift k x 0
  let restore := coordinateShift k 0 b
  let F := restore ∘ f ∘ recenter
  have ret : Tendsto recenter (𝓝 x) (𝓝 0) := by
    simpa only [coordinateShift_self] using (coordinateShift_contDiff k x 0).continuous.tendsto x
  have germ : F =ᶠ[𝓝 x] (e : E → E) := by
    filter_upwards [ret.eventually eq] with z hz
    change f (recenter z) = coordinateShift k b 0 (e (coordinateShift k 0 x (coordinateShift k x 0 z))) at hz
    change restore (f (recenter z)) = e z
    rw [hz,coordinateShift_inverse]
    exact coordinateShift_inverse k b 0 _
  have mid : MetricMapOn k f U :=
    ⟨an,fun p hp => (hm p hp).1,fun p hp => (hm p hp).2⟩
  have start : MetricMapOn k recenter V := (shift_full k x 0).mono (subset_univ _)
  have map : MapsTo recenter V U := by
    intro z hz
    exact @inside (x,z) (show x ∈ P ∧ z ∈ Q from ⟨(sub hx).1,(sub hz).2⟩)
  exact ⟨F,germ,(start.comp mid map).comp (shift_full k 0 b) (mapsTo_univ _ _)⟩

end RicciFlowStacksProject.ModelContinuation
end

/-! # Every local isometry germ of a coordinate model extends over the whole model -/
noncomputable section
open DifferentialGeometry GC.Geometry Set Filter TopCat TopologicalSpace Opposite CategoryTheory
open scoped Topology Manifold ContDiff
open RicciFlowStacksProject.GermContinuation RicciFlowStacksProject.MetricDevelopment
namespace RicciFlowStacksProject.ModelContinuation
local notation "E" => ModelCoordinates
local notation "X" => TopCat.of ModelCoordinates
local notation "Patch" => PartialDiffeomorph (𝓡 3) (𝓡 3) E E ∞

private def represented (k : CoordinateModel) : PrelocalPredicate (fun _ : X => E) where
  pred {U} f := ∃ q : E → E, MetricMapOn k q (U : Set E) ∧ ∀ x : U, f x = q x
  res {U V} i f hf := by
    obtain ⟨q,hq,eq⟩ := hf
    exact ⟨q,hq.mono i.le,fun x => eq ⟨x.1,i.le x.2⟩⟩

private abbrev maps (k : CoordinateModel) := (represented k).sheafify
private abbrev Sec (k : CoordinateModel) (U : Opens X) := (sections (maps k)).obj (op U)

private noncomputable def total {k : CoordinateModel} {U : Opens X} (s : Sec k U) (x : E) : E :=
  open Classical in if h : x ∈ U then s.1 ⟨x,h⟩ else 0
private theorem total_on {k : CoordinateModel} {U : Opens X} (s : Sec k U) {x : E} (hx : x ∈ U) :
    total s x = s.1 ⟨x,hx⟩ := by simp [total,hx]

private def fromMap {k : CoordinateModel} (U : Opens X) (f : E → E) (hf : MetricMapOn k f U) :
    Sec k U := ⟨fun x => f x.1, (represented k).sheafifyOf ⟨f,hf,fun _ => rfl⟩⟩

private theorem total_fromMap {k : CoordinateModel} (U : Opens X) (f : E → E)
    (hf : MetricMapOn k f U) {x : E} (hx : x ∈ U) :
    total (fromMap U f hf) =ᶠ[𝓝 x] f := by
  filter_upwards [U.isOpen.mem_nhds hx] with z hz
  exact total_on _ hz

private theorem realized {k : CoordinateModel} {U : Opens X} (s : Sec k U) :
    MetricMapOn k (total s) U := by
  have localData (x : E) (hx : x ∈ U) :
      AnalyticAt ℝ (total s) x ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (total s) x ∧
        ∀ v w : E, (coordinateModelMetric k).inner (total s x) (fderiv ℝ (total s) x v)
          (fderiv ℝ (total s) x w) = (coordinateModelMetric k).inner x v w := by
    obtain ⟨W, hW, i, q, hq, eq⟩ := s.2 ⟨x,hx⟩
    have germ : total s =ᶠ[𝓝 x] q := by
      filter_upwards [W.isOpen.mem_nhds hW] with y hy
      exact (total_on s (i.le hy)).trans (eq ⟨y,hy⟩)
    refine ⟨(hq.analytic x hW).congr germ.symm,
      DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_eventuallyEq germ
        (hq.smoothLocal x hW), fun v w => ?_⟩
    rw [germ.self_of_nhds, germ.fderiv_eq]
    exact hq.metric x hW v w
  exact ⟨fun x hx => (localData x hx).1,fun x hx => (localData x hx).2.1,
    fun x hx => (localData x hx).2.2⟩

private theorem chart_at {k : CoordinateModel} {U : Opens X} {f : E → E} (hf : MetricMapOn k f U)
    {x : E} (hx : x ∈ U) : ∃ e : Patch, x ∈ e.source ∧
      isometricPatch (coordinateModelMetric k) (coordinateModelMetric k) e ∧
      f =ᶠ[𝓝 x] (e : E → E) := by
  obtain ⟨p,hp,agree⟩ := hf.smoothLocal x hx
  let e := DifferentialGeometry.Topology.PartialDiffeomorph.restrict p U U.isOpen
  have near (z : E) (hz : z ∈ p.source) : f =ᶠ[𝓝 z] (p : E → E) := by
    filter_upwards [p.open_source.mem_nhds hz] with y hy
    exact agree hy
  refine ⟨e,⟨hp,hx⟩,?_,near x hp⟩
  intro z hz v w
  have eq : (e : E → E) =ᶠ[𝓝 z] f := (near z hz.1).symm
  rw [mfderiv_eq_fderiv]
  change (coordinateModelMetric k).inner (e z) (fderiv ℝ (e : E → E) z v)
    (fderiv ℝ (e : E → E) z w) = _
  rw [eq.self_of_nhds, eq.fderiv_eq]
  exact hf.metric z hz.2 v w

private theorem germs_iff {k : CoordinateModel} {U V : Opens X} (s : Sec k U) (t : Sec k V)
    {x : E} (hu : x ∈ U) (hv : x ∈ V) :
    (sections (maps k)).germ U x hu s = (sections (maps k)).germ V x hv t ↔
      total s =ᶠ[𝓝 x] total t := by
  let F := sections (maps k)
  constructor
  · intro eq
    obtain ⟨W,hw,i,j,he⟩ := F.germ_eq x hu hv s t eq
    filter_upwards [W.isOpen.mem_nhds hw] with y hy
    rw [total_on s (i.le hy),total_on t (j.le hy)]
    exact congrArg (fun f : Sec k W => f.1 ⟨y,hy⟩) he
  · intro eq
    obtain ⟨P,sub,ho,hin⟩ := mem_nhds_iff.mp eq
    let W : Opens X := ⟨P ∩ ((U : Set E) ∩ V), ho.inter (U.isOpen.inter V.isOpen)⟩
    apply F.germ_ext W (show x ∈ W from ⟨hin,hu,hv⟩)
      (homOfLE (show W ≤ U from fun _ hy => hy.2.1))
      (homOfLE (show W ≤ V from fun _ hy => hy.2.2))
    apply Subtype.ext
    funext y
    exact (total_on s y.2.2.1).symm.trans ((sub y.2.1).trans (total_on t y.2.2.2))

private theorem extendable (k : CoordinateModel) : extendsOnNeighborhoods (sections (maps k)) := by
  intro a
  obtain ⟨V,ho,ha,conn,extend⟩ := common_chart_for_germs k a
  let U : Opens X := ⟨V,ho⟩
  refine ⟨U,ha,fun x hx => ⟨?_,?_⟩⟩
  · intro s t eq
    have globalEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (realized s).analytic
      (realized t).analytic conn hx ((germs_iff s t hx hx).mp eq)
    apply Subtype.ext
    funext y
    exact (total_on s y.2).symm.trans ((globalEq y.2).trans (total_on t y.2))
  · intro germ
    obtain ⟨W,hw,t,he⟩ := (sections (maps k)).exists_germ_eq germ
    obtain ⟨p,hp,hi,eq⟩ := chart_at (realized t) hw
    obtain ⟨f,hf,map⟩ := extend x hx p hp hi
    let s := fromMap U f map
    exact ⟨s, ((germs_iff s t hx hw).mpr
      ((total_fromMap U f map hx).trans (hf.trans eq.symm))).trans he⟩

/-- No domain or candidate for a continued isometry is supplied. Starting
with one local isometry at any marked point of the model, continue it to a
single global map preserving the original Riemannian metric. -/
theorem global_metric_map (k : CoordinateModel) (e : Patch) (x : E) (hx : x ∈ e.source)
    (iso : isometricPatch (coordinateModelMetric k) (coordinateModelMetric k) e) :
    ∃ f : E → E, f =ᶠ[𝓝 x] (e : E → E) ∧ MetricMapOn k f univ := by
  obtain ⟨V,ho,hin,_,ext⟩ := common_chart_for_germs k x
  obtain ⟨q,he,hq⟩ := ext x hin e hx iso
  let U : Opens X := ⟨V,ho⟩
  let s := fromMap U q hq
  obtain ⟨t,ht,_⟩ := unique_global_extension (maps k) (extendable k) x
    ((sections (maps k)).germ U x hin s)
  exact ⟨total t,((germs_iff t s (by simp) hin).mp ht).trans
    ((total_fromMap U q hq hin).trans he),realized t⟩

end RicciFlowStacksProject.ModelContinuation
end

/-! # The global isometry group realizes precisely the local metric germs -/
noncomputable section
open DifferentialGeometry GC.Geometry Filter Set
open scoped Topology Manifold ContDiff
open RicciFlowStacksProject.MetricDevelopment
namespace RicciFlowStacksProject.ModelContinuation
local notation "E" => ModelCoordinates

private theorem identity_map (k : CoordinateModel) : MetricMapOn k id univ := by
  refine ⟨fun _ _ => analyticAt_id,fun x _ => (Diffeomorph.refl (𝓡 3) E ∞).isLocalDiffeomorph x,?_⟩
  intro x _ v w
  simp

/-- An actual subgroup of permutations of the native model. Both directions
are everywhere defined and preserve its original metric. -/
def symmetryGroup (k : CoordinateModel) : Subgroup (Equiv.Perm E) where
  carrier := {d | MetricMapOn k (d : E → E) univ ∧ MetricMapOn k (d.symm : E → E) univ}
  one_mem' := ⟨identity_map k,identity_map k⟩
  mul_mem' {_f _g} hf hg :=
    ⟨hg.1.comp hf.1 (mapsTo_univ _ _), hf.2.comp hg.2 (mapsTo_univ _ _)⟩
  inv_mem' {_f} hf := ⟨hf.2,hf.1⟩

private theorem inverse_map {k : CoordinateModel} (d : E ≃ₘ⟮𝓡 3,𝓡 3⟯ E)
    (hd : MetricMapOn k (d : E → E) univ) : MetricMapOn k (d.symm : E → E) univ := by
  have forward : isometricPatch (coordinateModelMetric k) (coordinateModelMetric k)
      d.toPartialDiffeomorph := by
    intro x _ v w
    rw [mfderiv_eq_fderiv]
    exact hd.metric x trivial v w
  have inv : isometricPatch (coordinateModelMetric k) (coordinateModelMetric k)
      d.symm.toPartialDiffeomorph := forward.symm
  refine ⟨?_,fun x _ => d.symm.isLocalDiffeomorph x,?_⟩
  · intro x _
    obtain ⟨V,_,hin,_,extend⟩ := common_chart_for_germs k x
    obtain ⟨f,eq,hf⟩ := extend x hin d.symm.toPartialDiffeomorph (mem_univ x) inv
    exact (hf.analytic x hin).congr eq
  · intro x _ v w
    have h := inv x (mem_univ x) v w
    rw [mfderiv_eq_fderiv] at h
    exact h

/-- Every local isometry germ extends to a unique global symmetry. -/
theorem coordinate_model_symmetries (k : CoordinateModel) :
    ModelSymmetries (symmetryGroup k) (coordinateModelMetric k) := by
  refine ⟨fun γ x => γ.property.1.smoothLocal x trivial,?_,?_,?_⟩
  · intro γ x v w
    rw [mfderiv_eq_fderiv]
    exact γ.property.1.metric x trivial v w
  · intro e iso x hx
    obtain ⟨f,agree,hf⟩ := global_metric_map k e x hx iso
    have metric : CompleteModels.preservesMetric (coordinateModelMetric k) (coordinateModelMetric k) f := by
      intro x v w
      rw [mfderiv_eq_fderiv]
      exact hf.metric x trivial v w
    obtain ⟨d,df,_,_⟩ := CompleteModels.developing_is_global _ _ (coordinateModelMetric_complete k)
      (fun y => hf.smoothLocal y trivial) metric
    have same : (d : E → E) = f := funext df
    have hd : MetricMapOn k (d : E → E) univ := same ▸ hf
    let γ : symmetryGroup k := ⟨d.toEquiv,hd,inverse_map d hd⟩
    refine ⟨γ,?_⟩
    change (e : E → E) =ᶠ[𝓝 x] (d : E → E)
    simpa only [same] using agree.symm
  · intro γ δ x agree
    apply Subtype.ext
    apply Equiv.ext
    intro z
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq γ.property.1.analytic
      δ.property.1.analytic isPreconnected_univ (mem_univ x) agree (mem_univ z)

end RicciFlowStacksProject.ModelContinuation
end

/-! # Developing the given manifold in any universe -/
noncomputable section
open DifferentialGeometry GC.Geometry Filter Set TopologicalSpace
open scoped Topology Manifold ContDiff
namespace RicciFlowStacksProject.MetricDevelopment

/-- Membership in a countable basis determines a point of a Hausdorff
second-countable space. This lets us transport the given manifold into the
universe used by its model and return the resulting cover to the original. -/
theorem small_of_second_countable (X : Type*) [TopologicalSpace X] [SecondCountableTopology X]
    [T0Space X] : Small.{0} X := by
  let B := countableBasis X
  let : Countable B := (countable_countableBasis X).to_subtype
  let f : X → Set B := fun x => {b | x ∈ b.1}
  apply small_of_injective.{0} (f := f)
  intro x y eq
  exact ((isBasis_countableBasis X).inseparable_iff.mpr fun b hb =>
    (show (⟨b,hb⟩ : B) ∈ f x ↔ ⟨b,hb⟩ ∈ f y from eq ▸ Iff.rfl)).eq

open DifferentialGeometry.Topology.Handle
local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- The covering projection lands in the supplied manifold itself, including
when its carrier lives in a larger universe than the fixed model. -/
theorem cover_on_given_manifold {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold (𝓡 3) ∞ X] [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X]
    {Γ : Type} [Group Γ] [MulAction Γ E]
    (g : SmoothRiemannianMetric (𝓡 3) X) (h : SmoothRiemannianMetric (𝓡 3) E)
    (atlas : CompleteModelAtlas g h) (model : ModelSymmetries Γ h) :
    ∃ p : E → X, IsCoveringMap p ∧ Function.Surjective p ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p ∧ CompleteModels.preservesMetric h g p := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  let : Small.{0} X := small_of_second_countable X
  let A := Shrink.{0} X
  let a : A ≃ X := (equivShrink X).symm
  let : TopologicalSpace A := TopologicalSpace.induced a inferInstance
  let t : A ≃ₜ X := a.toHomeomorphOfIsInducing ⟨rfl⟩
  let : ChartedSpace E A := chartedSpaceOfHomeomorph t
  let : IsManifold (𝓡 3) ∞ A := isManifoldOfHomeomorph (𝓡 3) t
  let : T2Space A := t.isEmbedding.t2Space
  let : SigmaCompactSpace A := t.isClosedEmbedding.sigmaCompactSpace
  let : ConnectedSpace A := t.symm.connectedSpace_iff.mp inferInstance
  let d : A ≃ₘ⟮𝓡 3,𝓡 3⟯ X := {
    toEquiv := t.toEquiv
    contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph t (𝓡 3) ∞
    contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph t (𝓡 3) ∞ }
  let pulled := Diffeomorph.pullbackMetricCross g d
  obtain ⟨q,cover,onto,localMap,metric⟩ := cover_from_metric_atlas pulled h (atlas.pullback d) model
  let p := (d : A → X) ∘ q
  refine ⟨p,?_,d.surjective.comp onto,fun x => (localMap x).comp (𝓡 3) X (d.isLocalDiffeomorph _),?_⟩
  · exact cover.homeomorph_comp d.toHomeomorph
  · intro x v w
    have chain : mfderiv (𝓡 3) (𝓡 3) p x =
        mfderiv (𝓡 3) (𝓡 3) d (q x) ∘L mfderiv (𝓡 3) (𝓡 3) q x :=
      mfderiv_comp x (d.mdifferentiable (by simp) _) ((localMap x).mdifferentiableAt (by simp))
    rw [chain]
    exact (Diffeomorph.pullbackMetricCross_inner g d (q x) _ _).symm.trans (metric x v w)

end RicciFlowStacksProject.MetricDevelopment
end

/-! # The smooth isometric quotient for every region of geometrization -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions GC.Geometry GC.Endpoint Set
open RicciFlowStacksProject.MetricDevelopment RicciFlowStacksProject.ModelContinuation
open scoped Manifold ContDiff
namespace RicciFlowStacksProject.GeometricPieces
universe u
local notation "E" => EuclideanSpace ℝ (Fin 3)
private local instance sphereDimension : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨by simp⟩
private local instance cylinderDimension : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
  ⟨by simp⟩
variable {X : Type u} [TopologicalSpace X] [ChartedSpace E X] [IsManifold (𝓡 3) ∞ X]
  [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X]

section Quotient
variable {V A Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace A] {J : ModelWithCorners ℝ V A} [TopologicalSpace Y] [ChartedSpace A Y]
  [IsManifold J ∞ Y] [T2Space Y] [SigmaCompactSpace Y]

/-- The quotient metric lives on the orbit space of the covering transformations.
It pulls back to the specified model metric and corresponds to the given region metric. -/
def ModelQuotient (h : SmoothRiemannianMetric J Y) (g : SmoothRiemannianMetric (𝓡 3) X) : Prop :=
  ∃ (p : Y → X) (hp : IsLocalDiffeomorph J (𝓡 3) ∞ p), IsCoveringMap p ∧ Function.Surjective p ∧
    CompleteModels.preservesMetric h g p ∧
    (∀ (γ : coveringDeckGroup p) (y : Y), γ • y = y → γ = 1) ∧
    ProperlyDiscontinuousSMul (coveringDeckGroup p) Y ∧
    (∀ y z, p y = p z ↔ ∃ γ : coveringDeckGroup p, γ • y = z) ∧
    (∀ (γ : coveringDeckGroup p) (y z : Y),
      riemannianEDistOf h (γ • y) (γ • z) = riemannianEDistOf h y z) ∧
    ∃ hc hd, CompleteModels.SmoothOrbitMetric h g hp hc hd

omit [SigmaCompactSpace X] in
theorem model_quotient_of_projection [NeZero (Module.finrank ℝ V)] [J.Boundaryless]
    [SimplyConnectedSpace Y] (h : SmoothRiemannianMetric J Y) (g : SmoothRiemannianMetric (𝓡 3) X)
    (complete : RiemannianMetricComplete h) (p : Y → X)
    (hp : IsLocalDiffeomorph J (𝓡 3) ∞ p) (metric : CompleteModels.preservesMetric h g p) :
    ModelQuotient h g := by
  obtain ⟨cover,onto,free,proper,orbits,isom,_⟩ :=
    CompleteModels.quotient_from_model h g complete hp metric
  exact ⟨p,hp,cover,onto,metric,free,proper,orbits,isom,
    CompleteModels.smooth_quotient_from_model h g complete hp metric⟩
end Quotient

/-- All five metrics are the native metrics in their fixed global coordinates. -/
theorem coordinate_region_quotient (G : GeometricStructure (𝓡 3) X) (k : CoordinateModel)
    (label : G.model = k.thurstonModel) : ModelQuotient (coordinateModelMetric k) G.metric := by
  have localAtlas : CoordinateModelAtlas G.metric k := by
    have att : HasThurstonAtlas G.metric k.thurstonModel := label ▸ G.atlas
    cases k <;> exact att
  have atlas := (coordinateModelAtlas_iff_modelAtlas G.metric k _ (coordinateModelMetric_inner k)).mp localAtlas
  obtain ⟨p,_,_,hp,metric⟩ := cover_on_given_manifold G.metric _ ⟨G.complete,atlas⟩
    (coordinate_model_symmetries k)
  exact model_quotient_of_projection _ _ (coordinateModelMetric_complete k) p hp metric

/-- The model is determined by the label of the decomposition, including its
standard scale. Only the fixed model varies in these eight clauses. -/
def QuotientOfNamedModel (g : SmoothRiemannianMetric (𝓡 3) X) : ThurstonModel → Prop
  | .spherical => ModelQuotient sphericalModelMetric g
  | .euclidean => ModelQuotient euclideanModelMetric g
  | .hyperbolic => ModelQuotient (coordinateModelMetric .hyperbolic) g
  | .sphericalProduct => ModelQuotient sphericalProductModelMetric g
  | .hyperbolicProduct => ModelQuotient (coordinateModelMetric .hyperbolicProduct) g
  | .universalSL2 => ModelQuotient (coordinateModelMetric .universalSL2) g
  | .nil => ModelQuotient (coordinateModelMetric .nil) g
  | .sol => ModelQuotient (coordinateModelMetric .sol) g

/-- On every complete connected region the named model covers the region in
its original metric, and its smooth quotient recovers that same geometry. -/
theorem quotient_of_chosen_geometry (G : GeometricStructure (𝓡 3) X) :
    QuotientOfNamedModel G.metric G.model := by
  cases label : G.model with
  | spherical =>
    obtain ⟨p,hp,_,_,_,hm⟩ := sphere_covers_complete_region G label
    exact model_quotient_of_projection _ _ sphericalModel_complete p hp hm
  | euclidean =>
    obtain ⟨p,_,hp,_,_,hm⟩ := FlatCover.euclidean_covers_complete_region G label (Classical.arbitrary X)
    apply model_quotient_of_projection _ _ euclideanModel_complete p hp
    intro x v w
    exact (hm x v w).trans (DifferentialGeometry.euclideanMetric_inner x v w).symm
  | sphericalProduct =>
    let : SimplyConnectedSpace SpatialNeckCylinder := simplyConnectedSpace_sphereTwo_prod_real
    obtain ⟨p,_,hp,hm⟩ := SphericalProduct.OpenPieces.cylinder_covers_complete_region G label
    exact model_quotient_of_projection _ _ sphericalProductModel_complete p hp hm
  | hyperbolic => exact coordinate_region_quotient G .hyperbolic label
  | hyperbolicProduct => exact coordinate_region_quotient G .hyperbolicProduct label
  | universalSL2 => exact coordinate_region_quotient G .universalSL2 label
  | nil => exact coordinate_region_quotient G .nil label
  | sol => exact coordinate_region_quotient G .sol label

private local instance quotientRegionSigma {P : ConnectedClosedOrientedManifold.{u} 3}
    (D : GeometricDecomposition P) (j : Fin D.components.count) :
    SigmaCompactSpace (region (cutting D) j) := regionSigmaCompact _ _
private local instance quotientRegionConnected {P : ConnectedClosedOrientedManifold.{u} 3}
    (D : GeometricDecomposition P) (j : Fin D.components.count) :
    ConnectedSpace (region (cutting D) j) :=
  (pieceChart (cutting D) j).toHomeomorph.connectedSpace_iff.mp (D.components.interior_connected j)

/-- These quotients are on the actual components of the one family of cuts.
The original prime decomposition and the finite-volume hyperbolic conclusion
are retained on the same witnesses. -/
theorem geometrization_all_eight_quotients (M : ConnectedClosedOrientedManifold.{u} 3) :
    ∃ factors : List (ConnectedClosedOrientedManifold.{u} 3), factors ≠ [] ∧
      (∀ P ∈ factors, IsPrime P) ∧ Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum factors).toClosedOrientedManifold M.toClosedOrientedManifold) ∧
      ∀ P ∈ factors, ∃ D : GeometricDecomposition P, geometricRegions D ∧ elementaryRegionCovers D ∧
        ∀ j : Fin D.components.count, QuotientOfNamedModel (certifiedGeometry D j).metric (chosenModel D j) := by
  obtain ⟨L,nonempty,prime,restore,pieces⟩ := geometrization_four_coverings M
  refine ⟨L,nonempty,prime,restore,?_⟩
  intro P hP
  obtain ⟨D,hg,extra⟩ := pieces P hP
  refine ⟨D,hg,extra,?_⟩
  intro j
  exact quotient_of_chosen_geometry (certifiedGeometry D j)

end RicciFlowStacksProject.GeometricPieces
end

/-! # Orient a smoothing using topologically positive coordinate charts

A transition is positive if its local Brouwer degree is +1. No derivatives
appear in the input, so replacing the smooth atlas leaves this choice intact.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.LocalDegree DifferentialGeometry.Topology.Manifold
open Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlowStacksProject.ChartOrientation
universe u
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [TopologicalSpace M]

/-- An oriented topological atlas. Choose a chart at every point, with all
transition germs on all overlaps of positive local degree (parity zero). -/
structure PositiveAtlas (M : Type u) [TopologicalSpace M] where
  chart : M → OpenPartialHomeomorph M E
  center : ∀ x, x ∈ (chart x).source
  positive : ∀ p q x (hp : x ∈ (chart p).source) (hq : x ∈ (chart q).source),
    chartOrientationParity (d := 2) (chart p) (chart q) x hp hq = 0

/-- The orientation sign of any coordinate chart at a point of its domain. -/
def chartSign (A : PositiveAtlas M) (c : OpenPartialHomeomorph M E) (x : c.source) : ZMod 2 :=
  chartOrientationParity (d := 2) (A.chart x) c x (A.center _) x.2

private theorem chartSign_from (A : PositiveAtlas M) (c : OpenPartialHomeomorph M E)
    (p : M) (x : c.source) (hx : x.val ∈ (A.chart p).source) :
    chartSign A c x = chartOrientationParity (A.chart p) c x hx x.2 := by
  unfold chartSign
  rw [← chartOrientationParity_add (A.chart x) (A.chart p) c x (A.center _) hx x.2,
    A.positive, zero_add]

/-- In a fixed chart its sign stays constant near any chosen point. -/
theorem chartSign_locallyConstant [LocallyConnectedSpace M] (A : PositiveAtlas M)
    (c : OpenPartialHomeomorph M E) : IsLocallyConstant (chartSign A c) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr ?_
  intro x
  let U := c.source ∩ (A.chart x).source
  have hxU : x.val ∈ U := ⟨x.2, A.center _⟩
  have hU : IsOpen U := c.open_source.inter (A.chart x).open_source
  let V := connectedComponentIn U x.val
  have hV : V ⊆ U := connectedComponentIn_subset _ _
  have hxV : x.val ∈ V := mem_connectedComponentIn hxU
  refine ⟨Subtype.val ⁻¹' V, (hU.connectedComponentIn).preimage continuous_subtype_val, hxV, ?_⟩
  intro y hy
  rw [chartSign_from A c x y (hV hy).2, chartSign_from A c x x hxU.2]
  exact chartOrientationParity_eq_of_isPreconnected _ _ isPreconnected_connectedComponentIn
    (fun _ hz => (hV hz).2) (fun _ hz => (hV hz).1) hy hxV

/- The next coordinate calculation uses the local-degree argument in the paper library’s
`Topology/ThreeManifold/OrientationParity.lean`. -/
private theorem embeddingOrientationParity_eq_of_differentiableAt {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hf : ContinuousOn f U) (hfi : InjOn f U) (x : U) (hd : DifferentiableAt ℝ f x)
    (hdet : LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0) :
    embeddingOrientationParity hU hf hfi x =
      if 0 < LinearMap.det (fderiv ℝ f x).toLinearMap then 0 else 1 := by
  have hfd : fderiv ℝ (fun w => f w - f x) x = fderiv ℝ f x := fderiv_sub_const _
  unfold embeddingOrientationParity
  rw [euclideanLocalDegree_eq_sign_det_fderiv _ (hd.sub_const _) (by rwa [hfd]), hfd]
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · simp [sign_neg hneg, not_lt.mpr hneg.le]
  · simp [sign_pos hpos, hpos]

/-- Derivative criterion for chart parity, in dimension three. The local degree
of an invertible derivative is the sign of its determinant. -/
private theorem smooth_chart_parity [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    (p : M) (x : (chartAt E p).source) :
    chartOrientationParity (d := 2) (chartAt E x.val) (chartAt E p) x.val
        (mem_chart_source E x.val) x.2 =
      if 0 < LinearMap.det ((preferredChartTangentEquiv (𝓡 3) p x.val x.2).toLinearEquiv : E →ₗ[ℝ] E)
      then 0 else 1 := by
  let c := chartAt E p
  let e := preferredChartTangentEquiv (𝓡 3) p x.val x.2
  have he : (e.toLinearEquiv : E →ₗ[ℝ] E) = (mfderiv (𝓡 3) (𝓡 3) c x.val).toLinearMap := by
    apply LinearMap.ext
    intro v
    change mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) p) x.val v = mfderiv (𝓡 3) (𝓡 3) c x.val v
    congr 2
  have hmd : MDifferentiableAt (𝓡 3) (𝓡 3) c x.val := by
    simpa [c, extChartAt] using (mdifferentiableAt_extChartAt (I := 𝓡 3) x.2)
  have hw : writtenInExtChartAt (𝓡 3) (𝓡 3) x.val c = c ∘ (chartAt E x.val).symm := by
    funext z
    simp [writtenInExtChartAt]
  have hd : DifferentiableAt ℝ (c ∘ (chartAt E x.val).symm) (chartAt E x.val x.val) := by
    have h := hmd.differentiableWithinAt_writtenInExtChartAt
    rw [hw] at h
    simpa [differentiableWithinAt_univ] using h
  have hfd : fderiv ℝ (c ∘ (chartAt E x.val).symm) (chartAt E x.val x.val) = mfderiv (𝓡 3) (𝓡 3) c x.val := by
    rw [hmd.mfderiv_abuse, hw]
    simp
  have hdet : LinearMap.det (fderiv ℝ (c ∘ (chartAt E x.val).symm) (chartAt E x.val x.val)).toLinearMap ≠ 0 := by
    rw [hfd, ← he]
    exact e.toLinearEquiv.isUnit_det'.ne_zero
  unfold chartOrientationParity
  exact (embeddingOrientationParity_eq_of_differentiableAt (d := 2) _ _ _ _ hd hdet).trans
    (congrArg (fun L : E →L[ℝ] E => if 0 < LinearMap.det L.toLinearMap then (0 : ZMod 2) else 1) hfd |>.trans
      (by rw [← he]))

private def signed (b : ZMod 2) : Orientation ℝ E (Fin 3) :=
  let positive := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
  if b = 0 then positive else -positive

private def tangentSign [ChartedSpace E M] (A : PositiveAtlas M) (x : M) : ZMod 2 :=
  chartSign A (chartAt E x) ⟨x, mem_chart_source E x⟩

private theorem coordinate_orientation [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    (A : PositiveAtlas M) (p : M) (x : (chartAt E p).source) :
    Orientation.map (Fin 3) (tangentChartEquiv (𝓡 3) M p x.val x.2) (signed (tangentSign A x.val)) =
      signed (chartSign A (chartAt E p) x) := by
  let e := (preferredChartTangentEquiv (𝓡 3) p x.val x.2).toLinearEquiv
  rw [tangentChartEquiv_eq_preferredChartTangentEquiv]
  have hc : tangentSign A x.val + (if 0 < LinearMap.det (e : E →ₗ[ℝ] E) then 0 else 1) =
      chartSign A (chartAt E p) x := by
    rw [← smooth_chart_parity p x]
    exact chartOrientationParity_add (A.chart x.val) (chartAt E x.val) (chartAt E p) x.val
      (A.center _) (mem_chart_source E x.val) x.2
  change Orientation.map (Fin 3) e (signed (tangentSign A x.val)) = signed (chartSign A (chartAt E p) x)
  rw [← hc]
  have card : Fintype.card (Fin 3) = Module.finrank ℝ E := by simp
  rcases lt_or_gt_of_ne e.isUnit_det'.ne_zero with hn | hp
  · simp only [ite_eq_right (not_lt.mpr hn.le)]
    have flips : ∀ b : ZMod 2, signed (b + 1) = - signed b := by
      intro b
      have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      have wraps : (1 + 1 : ZMod 2) = 0 := by decide
      rcases two b with rfl | rfl <;> simp [signed, wraps]
      exact (neg_neg ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation : Orientation ℝ E (Fin 3))).symm
    exact ((Orientation.map_eq_neg_iff_det_neg _ e card).2 hn).trans (flips _).symm
  · simp only [ite_eq_left hp, add_zero]
    exact (Orientation.map_eq_iff_det_pos _ e card).2 hp

/-- In every smooth atlas on the given topological space, the prescribed
positive topological charts determine an orientation of its tangent spaces. -/
def tangentOrientation [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    (A : PositiveAtlas M) : ManifoldOrientation (𝓡 3) M 3 where
  dimension_eq := by simp
  orientation x := signed (tangentSign A x)
  locally_constant p x hx := by
    let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
    let c := chartAt E p
    have hx' : x ∈ c.source := hx
    obtain ⟨U, hU, hxc, hconst⟩ := (chartSign_locallyConstant A c).exists_open ⟨x, hx'⟩
    have hsub : Subtype.val '' U ⊆ c.source := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    refine ⟨Subtype.val '' U, c.open_source.isOpenMap_subtype_val U hU, ⟨⟨x,hx'⟩,hxc,rfl⟩, hsub, ?_⟩
    rintro y ⟨y',hy,rfl⟩
    exact (coordinate_orientation A p y').trans
      ((congrArg signed (hconst y' hy)).trans (coordinate_orientation A p ⟨x,hx'⟩).symm)

/-- The oriented topological charts also give all the ordinary charts needed
for three-dimensional smoothing on the original carrier. -/
@[instance_reducible] def PositiveAtlas.charts (A : PositiveAtlas M) : ChartedSpace E M where
  atlas := Set.range A.chart
  chartAt := A.chart
  mem_chart_source := A.center
  chart_mem_atlas p := ⟨p,rfl⟩

/-- A tangent orientation yields topologically positive charts on the same space.
The domains are restricted to neighborhoods where the chosen charts respect
the orientation at every point. -/
theorem positive_atlas_of_tangent [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    (o : ManifoldOrientation (𝓡 3) M 3) : Nonempty (PositiveAtlas M) := by
  classical
  let O := DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TangentOrientationSection.ofManifoldOrientation o
  choose c U hU center oriented using
    DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.exists_open_orientedChartSimplex O
  have inside (p y : M) (hy : y ∈ U p) : y ∈ (c p).source := by
    obtain ⟨T, hT⟩ := oriented p y hy
    exact hT ▸ T.center_mem
  let chart (p : M) := (c p).restrOpen (U p) (hU p)
  refine ⟨⟨chart, fun p => ⟨inside p p (center p), center p⟩, ?_⟩⟩
  intro p q x hp hq
  have hp' : x ∈ (c p).source ∩ U p := hp
  have hq' : x ∈ (c q).source ∩ U q := hq
  obtain ⟨S, hS⟩ := oriented p x hp'.2
  obtain ⟨T, hT⟩ := oriented q x hq'.2
  have h := DifferentialGeometry.Topology.OrientedChartSimplex.chartOrientationParity_eq_zero S T
  calc
    chartOrientationParity (chart p) (chart q) x hp hq =
        chartOrientationParity S.chart T.chart x S.center_mem T.center_mem :=
      chartOrientationParity_congr _ _ _ _ _ _ _ _ _
        (by rw [hS]; exact Filter.Eventually.of_forall (fun _ => rfl))
        (by rw [hT]; exact Filter.Eventually.of_forall (fun _ => rfl))
    _ = 0 := h

/-- Orientability is the same condition in any compatible smooth atlas. -/
theorem topological_iff_tangent [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M] :
    Nonempty (PositiveAtlas M) ↔ Nonempty (ManifoldOrientation (𝓡 3) M 3) := by
  constructor
  · rintro ⟨A⟩
    exact ⟨tangentOrientation A⟩
  · rintro ⟨o⟩
    exact positive_atlas_of_tangent o

end RicciFlowStacksProject.ChartOrientation
end

/-! # The eight quotient metrics from the original topological atlas -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint
open RicciFlowStacksProject.ChartOrientation
open scoped Manifold ContDiff
namespace RicciFlowStacksProject.GeometricPieces
universe u
local notation "E" => EuclideanSpace ℝ (Fin 3)
private local instance topQuotientRegionSigma {P : ConnectedClosedOrientedManifold.{u} 3}
    (D : GeometricDecomposition P) (j : Fin D.components.count) :
    SigmaCompactSpace (region (cutting D) j) := regionSigmaCompact _ _

/-- Choose a smoothing on the same topological carrier and use the orientation
of its given topological charts. Reconstruct the manifold by a homeomorphism;
every component of the chosen torus complement is the indicated smooth isometric quotient. -/
theorem topological_all_eight_quotients (M : Type u) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (A : PositiveAtlas M) :
    ∃ L : List (ConnectedClosedOrientedManifold.{u} 3), L ≠ [] ∧ (∀ P ∈ L, IsPrime P) ∧
      Nonempty ((finiteConnectedSum L).Carrier ≃ₜ M) ∧ ∀ P ∈ L, ∃ D : GeometricDecomposition P,
        geometricRegions D ∧ elementaryRegionCovers D ∧ ∀ j : Fin D.components.count,
          QuotientOfNamedModel (certifiedGeometry D j).metric (chosenModel D j) := by
  let := A.charts
  obtain ⟨C,sm⟩ := PiecewiseLinear.exists_isManifold_three (M := M)
  let := C
  let := sm
  let N : ConnectedClosedOrientedManifold.{u} 3 := {Carrier := M, orientation := tangentOrientation A}
  obtain ⟨L,nonempty,prime,⟨restore⟩,regions⟩ := geometrization_all_eight_quotients N
  exact ⟨L,nonempty,prime,⟨restore.val.toHomeomorph⟩,regions⟩

end RicciFlowStacksProject.GeometricPieces
end

#print axioms RicciFlowStacksProject.GeometricPieces.geometrization_all_eight_quotients
#print axioms RicciFlowStacksProject.GeometricPieces.topological_all_eight_quotients
#print axioms RicciFlowStacksProject.GeometricPieces.quotient_of_chosen_geometry
#print axioms RicciFlowStacksProject.GeometricPieces.coordinate_region_quotient
#print axioms RicciFlowStacksProject.GeometricPieces.model_quotient_of_projection
#print axioms RicciFlowStacksProject.GeometricPieces.geometrization_four_coverings
#print axioms RicciFlowStacksProject.GeometricPieces.geometrization_on_open_components
#print axioms RicciFlowStacksProject.ModelContinuation.coordinate_model_symmetries
#print axioms RicciFlowStacksProject.ModelContinuation.global_metric_map
#print axioms RicciFlowStacksProject.ModelContinuation.common_chart_for_germs
#print axioms RicciFlowStacksProject.ModelContinuation.extend_origin_germs
#print axioms RicciFlowStacksProject.ModelContinuation.uniform_tangent_ball
#print axioms RicciFlowStacksProject.ModelContinuation.intertwines_exponential
#print axioms RicciFlowStacksProject.ModelContinuation.analytic_normal_ball
#print axioms RicciFlowStacksProject.ModelContinuation.model_exponential_analytic
#print axioms RicciFlowStacksProject.ModelContinuation.christoffel_analytic
#print axioms RicciFlowStacksProject.MetricDevelopment.cover_on_given_manifold
#print axioms RicciFlowStacksProject.MetricDevelopment.cover_from_metric_atlas
#print axioms RicciFlowStacksProject.MetricDevelopment.metric_atlas_isometry
#print axioms RicciFlowStacksProject.MetricDevelopment.small_of_second_countable
#print axioms RicciFlowStacksProject.CompleteModels.developing_is_global
#print axioms RicciFlowStacksProject.CompleteModels.smooth_quotient_from_model
#print axioms RicciFlowStacksProject.CompleteModels.quotient_from_model
#print axioms GC.Endpoint.geometrization_certificate
#print axioms RicciFlowStacksProject.ChartOrientation.topological_iff_tangent
