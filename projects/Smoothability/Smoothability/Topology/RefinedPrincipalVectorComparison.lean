/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.PrincipalVectorComparison
public import Smoothability.Topology.PrincipalThomTransport
public import Smoothability.Topology.CocycleMapRefinementGauge

/-! # Original vector and Thom transport from principal maps on distinct covers

The source and target principal bundles keep their original cocycle covers. Their
actual map supplies gauges on a common refinement; the vector maps are then glued
in the original chart coordinates. The product-intersection cover is constructed
internally by the primary distinct-cover endpoint.
-/

public section
noncomputable section
open Bundle CategoryTheory Topology TauCeti TopologicalSpace
open scoped Bundle

namespace Smoothability.OrientedMetricBundleChart

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  {E' : B → Type} [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]
  [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
  {P : ∀ x, QuadraticForm ℝ (E x)} {oE : ∀ x, Orientation ℝ (E x) (Fin 4)}
  {P' : ∀ x, QuadraticForm ℝ (E' x)} {oE' : ∀ x, Orientation ℝ (E' x) (Fin 4)}

local notation "V₄" => Fin 4 → ℝ
local notation "SO₄" => TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)

variable {ι κ Λ : Type}
  (U : ι → Opens B) (hU : ⋃ i, (U i : Set B) = Set.univ)
  (V : κ → Opens B) (hV : ⋃ j, (V j : Set B) = Set.univ)
  (e : ι → OrientedMetricBundleChart F E P oE)
  (f : κ → OrientedMetricBundleChart F' E' P' oE')
  (he : ∀ i, (U i : Set B) ⊆ (e i).chart.baseSet)
  (hf : ∀ j, (V j : Set B) ⊆ (f j).chart.baseSet)
  (W : Λ → Opens B) (r : Λ → ι) (s : Λ → κ)
  (hr : ∀ a, (W a : Set B) ⊆ U (r a))
  (hs : ∀ a, (W a : Set B) ⊆ V (s a))

local notation "g" => transitionCochain U e he
local notation "h" => transitionCochain V f hf
local notation "hg" => transitionCochain_isCocycle U e he
local notation "hh" => transitionCochain_isCocycle V f hf

variable
  (A : C((cechCocycleBundleCore U (transitionCochain U e he)
    (transitionCochain_isCocycle U e he) hU).TotalSpace,
    (cechCocycleBundleCore V (transitionCochain V f hf)
      (transitionCochain_isCocycle V f hf) hV).TotalSpace))
  (hproj : ∀ p : (cechCocycleBundleCore U (transitionCochain U e he)
      (transitionCochain_isCocycle U e he) hU).TotalSpace, (A p).proj = p.proj)
  (hact : ∀ (p : (cechCocycleBundleCore U (transitionCochain U e he)
      (transitionCochain_isCocycle U e he) hU).TotalSpace) (a : SO₄),
    A (cechCocycleBundleRightTranslation U hU (transitionCochain U e he)
      (transitionCochain_isCocycle U e he) a p) =
      cechCocycleBundleRightTranslation V hV (transitionCochain V f hf)
        (transitionCochain_isCocycle V f hf) a (A p))

local notation "β" => cechCocycleBundleMapRefinementChartGauge
  U hU g hg V hV h hh W r s hr hs A hproj

include hact in
/-- Restricting the original principal map to two original charts gives the actual
vector transition equation on an arbitrary common refinement. -/
theorem refinedPrincipalGauge_transition (i j : Λ) (x : B)
    (hi : x ∈ W i) (hj : x ∈ W j) :
    (f (s i)).transition (f (s j)) x (hf _ (hs i hi)) (hf _ (hs j hj)) * β i ⟨x, hi⟩ =
      β j ⟨x, hj⟩ *
        (e (r i)).transition (e (r j)) x (he _ (hr i hi)) (he _ (hr j hj)) := by
  let a : Fin 2 → Λ := ![i, j]
  let y : cechOverlap (fun i => (W i : Set B)) a :=
    ⟨x, by intro k; fin_cases k <;> assumption⟩
  have ht := congrArg (fun c : CechContinuousCochain (fun i => (W i : Set B)) SO₄ 1 => c a y)
    (cechCocycleBundleMapRefinementGauge_transform U hU g hg V hV h hh
      W r s hr hs A hproj hact)
  rw [cechGaugeTransform_apply] at ht
  change (f (s i)).transition (f (s j)) x (hf _ (hs i hi)) (hf _ (hs j hj)) =
    β j ⟨x, hj⟩ *
      (e (r i)).transition (e (r j)) x (he _ (hr i hi)) (he _ (hr j hj)) *
        (β i ⟨x, hi⟩)⁻¹ at ht
  exact (eq_mul_inv_iff_mul_eq).mp ht

/-- The actual refined principal gauge acts between the original restricted vector charts. -/
@[expose] def refinedPrincipalLocalHomeomorph (i : Λ) :
    (π F E) ⁻¹' (W i : Set B) ≃ₜ (π F' E') ⁻¹' (W i : Set B) :=
  chartGaugeComparisonHomeomorph (e (r i)).chart (f (s i)).chart (W i)
    (fun _ hx => he _ (hr i hx)) (fun _ hx => hf _ (hs i hx))
    (e (r i)).model (f (s i)).model (β i)

include hact in
/-- The actual local vector maps agree, using only the original principal map's action law. -/
theorem refinedPrincipalLocalHomeomorph_agree (i j : Λ) (p : TotalSpace F E)
    (hi : p.proj ∈ W i) (hj : p.proj ∈ W j) :
    (refinedPrincipalLocalHomeomorph U hU V hV e f he hf W r s hr hs A hproj i ⟨p, hi⟩).val =
      (refinedPrincipalLocalHomeomorph U hU V hV e f he hf W r s hr hs A hproj j ⟨p, hj⟩).val := by
  rcases p with ⟨x, v⟩
  unfold refinedPrincipalLocalHomeomorph
  rw [chartGaugeComparisonHomeomorph_fiber (e (r i)) (f (s i)) (W i)
    (fun _ hx => he _ (hr i hx)) (fun _ hx => hf _ (hs i hx)) (β i) ⟨x, hi⟩ v,
    chartGaugeComparisonHomeomorph_fiber (e (r j)) (f (s j)) (W j)
      (fun _ hx => he _ (hr j hx)) (fun _ hx => hf _ (hs j hx)) (β j) ⟨x, hj⟩ v]
  rw [gaugeFiberEquiv_eq_of_transition (e (r i)) (e (r j)) (f (s i)) (f (s j)) x
    (he _ (hr i hi)) (he _ (hr j hj)) (hf _ (hs i hi)) (hf _ (hs j hj)) _ _
    (refinedPrincipalGauge_transition U hU V hV e f he hf W r s hr hs A hproj hact i j x hi hj)]

/-- Local refined comparison preserves the original projection. -/
theorem refinedPrincipalLocalHomeomorph_proj (i : Λ) (p : (π F E) ⁻¹' (W i : Set B)) :
    (refinedPrincipalLocalHomeomorph U hU V hV e f he hf W r s hr hs A hproj i p).val.proj =
      p.val.proj :=
  chartGaugeComparisonHomeomorph_proj _ _ _ _ _ _ _ _ p

variable (hW : ⋃ i, (W i : Set B) = Set.univ)

/-- Gluing the gauges of the original principal map yields a homeomorphism of the
original vector bundles even when their normalized charts have different covers. -/
@[expose] def refinedPrincipalVectorHomeomorph : TotalSpace F E ≃ₜ TotalSpace F' E' :=
  homeomorphOfOpenBaseCover
    ⟨π F E, FiberBundle.continuous_proj F E⟩
    ⟨π F' E', FiberBundle.continuous_proj F' E'⟩ W
    (refinedPrincipalLocalHomeomorph U hU V hV e f he hf W r s hr hs A hproj)
    (refinedPrincipalLocalHomeomorph_agree U hU V hV e f he hf W r s hr hs A hproj hact) hW
    (refinedPrincipalLocalHomeomorph_proj U hU V hV e f he hf W r s hr hs A hproj)

/-- The global original map equals every local original chart formula. -/
theorem refinedPrincipalVectorHomeomorph_apply (i : Λ) (p : (π F E) ⁻¹' (W i : Set B)) :
    refinedPrincipalVectorHomeomorph U hU V hV e f he hf W r s hr hs A hproj hact hW p.val =
      (refinedPrincipalLocalHomeomorph U hU V hV e f he hf W r s hr hs A hproj i p).val :=
  homeomorphOfOpenBaseCover_apply
    ⟨π F E, FiberBundle.continuous_proj F E⟩
    ⟨π F' E', FiberBundle.continuous_proj F' E'⟩ W
    (refinedPrincipalLocalHomeomorph U hU V hV e f he hf W r s hr hs A hproj)
    (refinedPrincipalLocalHomeomorph_agree U hU V hV e f he hf W r s hr hs A hproj hact) hW
    (refinedPrincipalLocalHomeomorph_proj U hU V hV e f he hf W r s hr hs A hproj) i p

/-- The global original fibre equivalence, computed in a covering refined chart. -/
@[expose] def refinedPrincipalFiberEquiv (x : B) : E x ≃ₗ[ℝ] E' x :=
  gaugeFiberEquiv (e (r (cechCoverIndex W hW x))) (f (s (cechCoverIndex W hW x))) x
    (he _ (hr _ (cechCoverIndex_mem W hW x)))
    (hf _ (hs _ (cechCoverIndex_mem W hW x)))
    (β (cechCoverIndex W hW x) ⟨x, cechCoverIndex_mem W hW x⟩)

/-- The global homeomorphism acts by the specified original fibre equivalence. -/
theorem refinedPrincipalVectorHomeomorph_mk (x : B) (v : E x) :
    refinedPrincipalVectorHomeomorph U hU V hV e f he hf W r s hr hs A hproj hact hW
      (TotalSpace.mk x v) =
      TotalSpace.mk x
        (refinedPrincipalFiberEquiv U hU V hV e f he hf W r s hr hs A hproj hW x v) := by
  rw [refinedPrincipalVectorHomeomorph_apply U hU V hV e f he hf W r s hr hs A hproj hact hW
    (cechCoverIndex W hW x) ⟨TotalSpace.mk x v, cechCoverIndex_mem W hW x⟩]
  exact chartGaugeComparisonHomeomorph_fiber
    (e (r (cechCoverIndex W hW x))) (f (s (cechCoverIndex W hW x)))
    (W (cechCoverIndex W hW x)) (fun _ hx => he _ (hr _ hx))
    (fun _ hx => hf _ (hs _ hx)) (β _) ⟨x, cechCoverIndex_mem W hW x⟩ v

include hact in
/-- The fibre map can be computed in any common-refinement member containing its base. -/
theorem refinedPrincipalFiberEquiv_eq_gauge (i : Λ) (x : B) (hi : x ∈ W i) :
    refinedPrincipalFiberEquiv U hU V hV e f he hf W r s hr hs A hproj hW x =
      gaugeFiberEquiv (e (r i)) (f (s i)) x (he _ (hr i hi)) (hf _ (hs i hi)) (β i ⟨x, hi⟩) := by
  apply LinearEquiv.ext
  intro v
  apply TotalSpace.mk_injective (F := F') x
  have ht := refinedPrincipalVectorHomeomorph_apply U hU V hV e f he hf W r s hr hs A hproj hact hW
    i ⟨TotalSpace.mk x v, hi⟩
  rw [refinedPrincipalVectorHomeomorph_mk] at ht
  exact ht.trans (chartGaugeComparisonHomeomorph_fiber
    (e (r i)) (f (s i)) (W i) (fun _ hx => he _ (hr i hx))
    (fun _ hx => hf _ (hs i hx)) (β i) ⟨x, hi⟩ v)

include hact in
/-- The induced fibre map matches the original source and target frames via the
actual principal gauge, even though those frames come from different original covers. -/
theorem refinedPrincipalFiberEquiv_frame (i : Λ) (x : B) (hi : x ∈ W i) (v : V₄) :
    refinedPrincipalFiberEquiv U hU V hV e f he hf W r s hr hs A hproj hW x
      (((e (r i)).frame ⟨x, he _ (hr i hi)⟩).frame v) =
      ((f (s i)).frame ⟨x, hf _ (hs i hi)⟩).frame ((β i ⟨x, hi⟩ : V₄ ≃ₗ[ℝ] V₄) v) := by
  rw [refinedPrincipalFiberEquiv_eq_gauge U hU V hV e f he hf W r s hr hs A hproj hact hW i x hi]
  change ((f (s i)).coordinates x (hf _ (hs i hi))).symm
    ((β i ⟨x, hi⟩ : V₄ ≃ₗ[ℝ] V₄)
      ((e (r i)).coordinates x (he _ (hr i hi))
        (((e (r i)).coordinates x (he _ (hr i hi))).symm v))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The global comparison preserves the actual original base projection. -/
theorem refinedPrincipalVectorHomeomorph_proj (p : TotalSpace F E) :
    (refinedPrincipalVectorHomeomorph U hU V hV e f he hf W r s hr hs A hproj hact hW p).proj =
      p.proj := by
  rcases p with ⟨x, v⟩
  rw [refinedPrincipalVectorHomeomorph_mk]

/-- The original fibre map preserves the specified quadratic forms. -/
theorem refinedPrincipalFiberEquiv_metric (x : B) (v : E x) :
    P' x (refinedPrincipalFiberEquiv U hU V hV e f he hf W r s hr hs A hproj hW x v) = P x v :=
  gaugeFiberEquiv_metric _ _ _ _ _ _ v

/-- The original fibre map preserves the specified orientations. -/
theorem refinedPrincipalFiberEquiv_orientation (x : B) :
    Orientation.map (Fin 4)
      (refinedPrincipalFiberEquiv U hU V hV e f he hf W r s hr hs A hproj hW x) (oE x) = oE' x :=
  gaugeFiberEquiv_orientation _ _ _ _ _ _

include hU hV in
/-- The pairwise intersections of two open covers cover the original space. -/
theorem _root_.Smoothability.openCoverIntersection_covers :
    ⋃ a : ι × κ, ((U a.1 ⊓ V a.2 : Opens B) : Set B) = Set.univ := by
  apply Set.iUnion_eq_univ_iff.mpr
  intro x
  obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.mp hU x
  obtain ⟨j, hj⟩ := Set.iUnion_eq_univ_iff.mp hV x
  exact ⟨(i, j), hi, hj⟩

/-- Each intersection member lies in its original left cover member. -/
theorem _root_.Smoothability.openCoverIntersection_subset_left (a : ι × κ) :
    ((U a.1 ⊓ V a.2 : Opens B) : Set B) ⊆ U a.1 :=
  fun _ hx => hx.1

/-- Each intersection member lies in its original right cover member. -/
theorem _root_.Smoothability.openCoverIntersection_subset_right (a : ι × κ) :
    ((U a.1 ⊓ V a.2 : Opens B) : Set B) ⊆ V a.2 :=
  fun _ hx => hx.2

local notation "UV" => (fun a : ι × κ => U (Prod.fst a) ⊓ V (Prod.snd a))
local notation "hrUV" => openCoverIntersection_subset_left U V
local notation "hsUV" => openCoverIntersection_subset_right U V
local notation "hUV" => openCoverIntersection_covers U hU V hV

/-- An actual equivariant principal map on distinct original chart covers induces
an original vector homeomorphism; the intersection refinement is constructed internally. -/
@[expose] def principalVectorHomeomorphOfCovers : TotalSpace F E ≃ₜ TotalSpace F' E' :=
  refinedPrincipalVectorHomeomorph U hU V hV e f he hf UV Prod.fst Prod.snd
    hrUV hsUV A hproj hact hUV

/-- The original fibre equivalences induced by the same original principal map. -/
@[expose] def principalFiberEquivOfCovers (x : B) : E x ≃ₗ[ℝ] E' x :=
  refinedPrincipalFiberEquiv U hU V hV e f he hf UV Prod.fst Prod.snd
    hrUV hsUV A hproj hUV x

/-- The global map across distinct covers has its specified original fibre formula. -/
theorem principalVectorHomeomorphOfCovers_mk (x : B) (v : E x) :
    principalVectorHomeomorphOfCovers U hU V hV e f he hf A hproj hact (TotalSpace.mk x v) =
      TotalSpace.mk x (principalFiberEquivOfCovers U hU V hV e f he hf A hproj x v) :=
  refinedPrincipalVectorHomeomorph_mk U hU V hV e f he hf UV Prod.fst Prod.snd
    hrUV hsUV A hproj hact hUV x v

/-- The global original comparison lies over the unchanged base. -/
theorem principalVectorHomeomorphOfCovers_proj (p : TotalSpace F E) :
    (principalVectorHomeomorphOfCovers U hU V hV e f he hf A hproj hact p).proj = p.proj :=
  refinedPrincipalVectorHomeomorph_proj U hU V hV e f he hf UV Prod.fst Prod.snd
    hrUV hsUV A hproj hact hUV p

include hact in
/-- Any source and target chart containing the base give the same original fibre map. -/
theorem principalFiberEquivOfCovers_eq_gauge (i : ι) (j : κ) (x : B)
    (hi : x ∈ U i) (hj : x ∈ V j) :
    principalFiberEquivOfCovers U hU V hV e f he hf A hproj x =
      gaugeFiberEquiv (e i) (f j) x (he i hi) (hf j hj)
        (cechCocycleBundleMapRefinementChartGauge U hU g hg V hV h hh UV Prod.fst Prod.snd
          hrUV hsUV A hproj (i, j) ⟨x, hi, hj⟩) :=
  refinedPrincipalFiberEquiv_eq_gauge U hU V hV e f he hf UV Prod.fst Prod.snd
    hrUV hsUV A hproj hact hUV (i, j) x ⟨hi, hj⟩

include hact in
/-- The distinct-cover comparison intertwines the actual source and target frames. -/
theorem principalFiberEquivOfCovers_frame (i : ι) (j : κ) (x : B)
    (hi : x ∈ U i) (hj : x ∈ V j) (v : V₄) :
    principalFiberEquivOfCovers U hU V hV e f he hf A hproj x
      (((e i).frame ⟨x, he i hi⟩).frame v) =
      ((f j).frame ⟨x, hf j hj⟩).frame
        ((cechCocycleBundleMapRefinementChartGauge U hU g hg V hV h hh UV
          Prod.fst Prod.snd hrUV hsUV A hproj (i, j) ⟨x, hi, hj⟩ : V₄ ≃ₗ[ℝ] V₄) v) :=
  refinedPrincipalFiberEquiv_frame U hU V hV e f he hf UV Prod.fst Prod.snd
    hrUV hsUV A hproj hact hUV (i, j) x ⟨hi, hj⟩ v

include hact in
/-- The original fibre map is independent of the common refinement used to compute it. -/
theorem refinedPrincipalFiberEquiv_eq_ofCovers (x : B) :
    refinedPrincipalFiberEquiv U hU V hV e f he hf W r s hr hs A hproj hW x =
      principalFiberEquivOfCovers U hU V hV e f he hf A hproj x := by
  let i := cechCoverIndex W hW x
  have hi : x ∈ W i := cechCoverIndex_mem W hW x
  rw [refinedPrincipalFiberEquiv_eq_gauge U hU V hV e f he hf W r s hr hs A hproj hact hW i x hi,
    principalFiberEquivOfCovers_eq_gauge U hU V hV e f he hf A hproj hact
      (r i) (s i) x (hr i hi) (hs i hi)]
  rfl

/-- The original global map is independent of the covering common refinement. -/
theorem refinedPrincipalVectorHomeomorph_eq_ofCovers :
    refinedPrincipalVectorHomeomorph U hU V hV e f he hf W r s hr hs A hproj hact hW =
      principalVectorHomeomorphOfCovers U hU V hV e f he hf A hproj hact := by
  apply Homeomorph.ext
  intro p
  rcases p with ⟨x, v⟩
  rw [refinedPrincipalVectorHomeomorph_mk, principalVectorHomeomorphOfCovers_mk,
    refinedPrincipalFiberEquiv_eq_ofCovers U hU V hV e f he hf W r s hr hs A hproj hact hW x]

/-- The distinct-cover comparison preserves the given original quadratic forms. -/
theorem principalFiberEquivOfCovers_metric (x : B) (v : E x) :
    P' x (principalFiberEquivOfCovers U hU V hV e f he hf A hproj x v) = P x v :=
  refinedPrincipalFiberEquiv_metric U hU V hV e f he hf UV Prod.fst Prod.snd
    hrUV hsUV A hproj hUV x v

/-- The distinct-cover comparison preserves the given original orientations. -/
theorem principalFiberEquivOfCovers_orientation (x : B) :
    Orientation.map (Fin 4) (principalFiberEquivOfCovers U hU V hV e f he hf A hproj x)
      (oE x) = oE' x :=
  refinedPrincipalFiberEquiv_orientation U hU V hV e f he hf UV Prod.fst Prod.snd
    hrUV hsUV A hproj hUV x

local notation "HUV" => principalVectorHomeomorphOfCovers U hU V hV e f he hf A hproj hact
local notation "LUV" => principalFiberEquivOfCovers U hU V hV e f he hf A hproj
local notation "hHUV" => principalVectorHomeomorphOfCovers_mk U hU V hV e f he hf A hproj hact

/-- The original principal map across distinct chart covers induces the original Thom-pair iso. -/
@[expose] def principalThomPairIsoOfCovers : thomPair F E ≅ thomPair F' E' :=
  GlobalVectorThomTransport.thomPairIso HUV LUV hHUV

/-- Its ambient map is the homeomorphism built from that same original principal map. -/
theorem principalThomPairIsoOfCovers_hom_fst_apply (p : TotalSpace F E) :
    TopPair.Hom.fst (principalThomPairIsoOfCovers U hU V hV e f he hf A hproj hact).hom p = HUV p :=
  GlobalVectorThomTransport.thomPairIso_hom_fst_apply HUV LUV hHUV p

/-- Its inverse ambient map is the inverse of the same original vector homeomorphism. -/
theorem principalThomPairIsoOfCovers_inv_fst_apply (p : TotalSpace F' E') :
    TopPair.Hom.fst (principalThomPairIsoOfCovers U hU V hV e f he hf A hproj hact).inv p =
      (HUV).symm p :=
  GlobalVectorThomTransport.thomPairIso_inv_fst_apply HUV LUV hHUV p

/-- The actual original punctured-fibre comparison for the distinct-cover principal map. -/
@[expose] def principalFiberThomPairIsoOfCovers (x : B) :
    TopPair.ofSubset (X := TopCat.of (E x)) ({0}ᶜ : Set (E x)) ≅
      TopPair.ofSubset (X := TopCat.of (E' x)) ({0}ᶜ : Set (E' x)) :=
  GlobalVectorThomTransport.fiberPairIso HUV LUV hHUV x

/-- Forward distinct-cover transport commutes with the actual original fibre inclusions. -/
theorem fiberThomPairMap_comp_principalThomPairIsoOfCovers_hom (x : B) :
    fiberThomPairMap F E x ≫ (principalThomPairIsoOfCovers U hU V hV e f he hf A hproj hact).hom =
      (principalFiberThomPairIsoOfCovers U hU V hV e f he hf A hproj hact x).hom ≫
        fiberThomPairMap F' E' x :=
  GlobalVectorThomTransport.fiberThomPairMap_comp_hom HUV LUV hHUV x

/-- Inverse distinct-cover transport commutes with the actual original fibre inclusions. -/
theorem fiberThomPairMap_comp_principalThomPairIsoOfCovers_inv (x : B) :
    fiberThomPairMap F' E' x ≫ (principalThomPairIsoOfCovers U hU V hV e f he hf A hproj hact).inv =
      (principalFiberThomPairIsoOfCovers U hU V hV e f he hf A hproj hact x).inv ≫
        fiberThomPairMap F E x :=
  GlobalVectorThomTransport.fiberThomPairMap_comp_inv HUV LUV hHUV x

section Canonical

variable (a : F ≃ₗ[ℝ] F') [CompactSpace B] [VectorBundle ℝ F E] [VectorBundle ℝ F' E']

/-- Canonical original mod-two Thom transport across distinct original chart covers. -/
theorem principalThomPairIsoOfCovers_modTwoThomClass_four (hF : Module.finrank ℝ F = 4) :
    let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
    let : FiniteDimensional ℝ F' := a.finiteDimensional
    TopPair.singularCohomologyMap
      (principalThomPairIsoOfCovers U hU V hV e f he hf A hproj hact).hom 4
      ((a.finrank_eq.symm.trans hF) ▸ modTwoThomClass F' E') = hF ▸ modTwoThomClass F E :=
  GlobalVectorThomTransport.modTwoThomClass_four_transport HUV LUV hHUV a hF

/-- The original relative squares of canonical Thom classes are intertwined by the
actual principal map on the two distinct original covers. -/
theorem principalThomPairIsoOfCovers_relativeSqTwoFour_modTwoThomClass
    (hF : Module.finrank ℝ F = 4) :
    let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
    let : FiniteDimensional ℝ F' := a.finiteDimensional
    TopPair.singularCohomologyMap
      (principalThomPairIsoOfCovers U hU V hV e f he hf A hproj hact).hom 6
      (relativeSqTwoFour (thomPair F' E')
        ((a.finrank_eq.symm.trans hF) ▸ modTwoThomClass F' E')) =
      relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E) :=
  GlobalVectorThomTransport.relativeSqTwoFour_modTwoThomClass_transport HUV LUV hHUV a hF

include hproj hact in
/-- Vanishing of the original Thom square is preserved and reflected across distinct covers. -/
theorem principalThomPairIsoOfCovers_relativeSqTwoFour_modTwoThomClass_eq_zero_iff
    (hF : Module.finrank ℝ F = 4) :
    let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
    let : FiniteDimensional ℝ F' := a.finiteDimensional
    relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E) = 0 ↔
      relativeSqTwoFour (thomPair F' E')
        ((a.finrank_eq.symm.trans hF) ▸ modTwoThomClass F' E') = 0 :=
  GlobalVectorThomTransport.relativeSqTwoFour_modTwoThomClass_eq_zero_iff HUV LUV hHUV a hF

end Canonical
end Smoothability.OrientedMetricBundleChart
