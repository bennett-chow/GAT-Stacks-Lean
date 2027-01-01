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
    (over : EtaleSpace.base ∘ σ = id)
    (x : X) : ∃ (V : Opens X) (_hx : x ∈ V) (f : (sections P).obj (op V)),
      ∀ y (hy : y ∈ V), σ y = ⟨y, (sections P).germ V y hy f⟩ := by
  have hb (y : X) : (σ y).base = y := congrFun over y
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
theorem realize_germ_lift (σ : C(X, (sections P).EtaleSpace)) (over : EtaleSpace.base ∘ σ = id) :
    ∃ f : (sections P).obj (op ⊤), globalGerms (sections P) f = σ := by
  let f (x : (⊤ : Opens X)) := value P (σ x.1)
  have hf : P.pred f := by
    apply P.locality
    intro x
    obtain ⟨V, hx, s, hs⟩ := nearby_representative P σ over x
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
  obtain ⟨V, hx, s, hs⟩ := nearby_representative P σ over x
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
  obtain ⟨σ, ⟨ha, over⟩, unique⟩ := unique_germ_lift (sections P) extend a s
  obtain ⟨f, hf⟩ := realize_germ_lift P σ over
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

#print axioms RicciFlowStacksProject.GermContinuation.unique_germ_lift
#print axioms RicciFlowStacksProject.GermContinuation.realize_germ_lift
#print axioms RicciFlowStacksProject.GermContinuation.unique_global_extension
#print axioms RicciFlowStacksProject.GermContinuation.sections_of_branches
#print axioms RicciFlowStacksProject.GermContinuation.extension_of_branches
#print axioms RicciFlowStacksProject.GermContinuation.ModelCharts.coordinate_branches
#print axioms RicciFlowStacksProject.GermContinuation.ModelCharts.developing_map
#print axioms RicciFlowStacksProject.GermContinuation.ModelCharts.local_homeomorphism
