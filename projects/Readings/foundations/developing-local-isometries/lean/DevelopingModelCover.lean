import DifferentialGeometry.Geometry.Metric.LocalIsometryCovering
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import DifferentialGeometry.Geometry.Metric.UniversalCover.Completeness
import DifferentialGeometry.Geometry.Metric.UniversalCover.Flat
import DifferentialGeometry.Geometry.Thurston.Descent
import DifferentialGeometry.Geometry.Thurston.ModelAtlas
import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
import DifferentialGeometry.Topology.Covering.DeckDiffeomorph
import DifferentialGeometry.Topology.Covering.QuotientDiffeomorph
import DifferentialGeometry.Topology.Covering.SimplyConnectedCover
import DifferentialGeometry.Topology.Covering.Smooth.LocalDiffeomorph
import DifferentialGeometry.Topology.FiberBundle.Separation
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.UnitFillingSmooth
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic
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

#print axioms RicciFlowStacksProject.MetricDevelopment.develop_isometrically
#print axioms RicciFlowStacksProject.MetricDevelopment.complete_atlas_isometry
#print axioms RicciFlowStacksProject.MetricDevelopment.isometricPatch.symm
#print axioms RicciFlowStacksProject.MetricDevelopment.isometricPatch.trans
#print axioms RicciFlowStacksProject.MetricDevelopment.charts_of_metric_atlas
#print axioms RicciFlowStacksProject.MetricDevelopment.metric_atlas_isometry
#print axioms RicciFlowStacksProject.MetricDevelopment.lift_metric_atlas
#print axioms RicciFlowStacksProject.MetricDevelopment.cover_from_metric_atlas
#print axioms RicciFlowStacksProject.MetricDevelopment.metric_atlas_quotient
#print axioms RicciFlowStacksProject.CompleteModels.developing_is_global
#print axioms RicciFlowStacksProject.CompleteModels.quotient_from_model
#print axioms RicciFlowStacksProject.CompleteModels.smooth_quotient_from_model
