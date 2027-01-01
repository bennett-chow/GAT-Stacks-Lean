/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OrientedMetricBundleChart
public import Smoothability.Topology.OpenBaseCoverHomeomorph

/-! # The gauge of an actual principal map in original vector coordinates -/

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

local notation "V" => Fin 4 → ℝ
local notation "SO₄" => TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)

/-- The original fibre equivalence in the specified source and target metric coordinates. -/
@[expose] def gaugeFiberEquiv (e : OrientedMetricBundleChart F E P oE)
    (f : OrientedMetricBundleChart F' E' P' oE')
    (x : B) (he : x ∈ e.chart.baseSet) (hf : x ∈ f.chart.baseSet) (b : SO₄) :
    E x ≃ₗ[ℝ] E' x :=
  ((e.coordinates x he).toLinearEquiv.trans (b : V ≃ₗ[ℝ] V)).trans
    (f.coordinates x hf).toLinearEquiv.symm

/-- The actual gauge fibre map preserves the two given original quadratic forms. -/
theorem gaugeFiberEquiv_metric (e : OrientedMetricBundleChart F E P oE)
    (f : OrientedMetricBundleChart F' E' P' oE')
    (x : B) (he : x ∈ e.chart.baseSet) (hf : x ∈ f.chart.baseSet) (b : SO₄) (v : E x) :
    P' x (gaugeFiberEquiv e f x he hf b v) = P x v := by
  change P' x ((f.coordinateIsometry x hf).symm
    ((b : V ≃ₗ[ℝ] V) (e.coordinateIsometry x he v))) = P x v
  rw [(f.coordinateIsometry x hf).symm.map_app,
    TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup
      (TauCeti.QuadraticMap.specialOrthogonalGroup_le_orthogonalGroup _ b.property),
    (e.coordinateIsometry x he).map_app]

/-- The same original gauge fibre map preserves the two given fibre orientations. -/
theorem gaugeFiberEquiv_orientation (e : OrientedMetricBundleChart F E P oE)
    (f : OrientedMetricBundleChart F' E' P' oE')
    (x : B) (he : x ∈ e.chart.baseSet) (hf : x ∈ f.chart.baseSet) (b : SO₄) :
    Orientation.map (Fin 4) (gaugeFiberEquiv e f x he hf b) (oE x) = oE' x := by
  unfold gaugeFiberEquiv
  rw [Orientation.map_trans, Orientation.map_trans]
  have heo : Orientation.map (Fin 4) (e.coordinates x he).toLinearEquiv (oE x) =
      Module.Basis.orientation (Pi.basisFun ℝ (Fin 4)) := e.orientation x he
  rw [heo, specialOrthogonalGroup_preserves_orientation b _ (by simp),
    ← Orientation.map_symm, Equiv.symm_apply_eq]
  exact (f.orientation x hf).symm

/-- The local original homeomorphism acts by this exact fibre linear equivalence. -/
theorem chartGaugeComparisonHomeomorph_fiber
    (e : OrientedMetricBundleChart F E P oE) (f : OrientedMetricBundleChart F' E' P' oE')
    (U : Set B) (he : U ⊆ e.chart.baseSet) (hf : U ⊆ f.chart.baseSet)
    (b : C(U, SO₄)) (x : U) (v : E x.val) :
    (chartGaugeComparisonHomeomorph e.chart f.chart U he hf e.model f.model b
      ⟨TotalSpace.mk x.val v, x.property⟩).val =
      TotalSpace.mk x.val (gaugeFiberEquiv e f x.val (he x.property) (hf x.property) (b x) v) := by
  apply congrArg (Subtype.val : (π F' E' ⁻¹' U) → TotalSpace F' E')
    (a₂ := ⟨TotalSpace.mk x.val (gaugeFiberEquiv e f x.val
      (he x.property) (hf x.property) (b x) v), x.property⟩)
  apply (f.chart.preimageHomeomorph hf).injective
  rw [chartGaugeComparisonHomeomorph_chart, Trivialization.preimageHomeomorph_apply]
  apply Prod.ext
  · rfl
  · change f.model.symm ((b x : V ≃ₗ[ℝ] V) (e.model ((e.chart ⟨x.val, v⟩).2))) =
      f.chart.continuousLinearEquivAt ℝ x.val (hf x.property)
        (gaugeFiberEquiv e f x.val (he x.property) (hf x.property) (b x) v)
    apply f.model.injective
    change f.model (f.model.symm _) =
      f.coordinates x.val (hf x.property)
        ((f.coordinates x.val (hf x.property)).symm
          ((b x : V ≃ₗ[ℝ] V) (e.coordinates x.val (he x.property) v)))
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    rfl

/-- The gauge equation makes the original fibre maps agree on a double overlap. -/
theorem gaugeFiberEquiv_eq_of_transition
    (e₁ e₂ : OrientedMetricBundleChart F E P oE)
    (f₁ f₂ : OrientedMetricBundleChart F' E' P' oE')
    (x : B) (he₁ : x ∈ e₁.chart.baseSet) (he₂ : x ∈ e₂.chart.baseSet)
    (hf₁ : x ∈ f₁.chart.baseSet) (hf₂ : x ∈ f₂.chart.baseSet)
    (b₁ b₂ : SO₄)
    (h : f₁.transition f₂ x hf₁ hf₂ * b₁ = b₂ * e₁.transition e₂ x he₁ he₂) :
    gaugeFiberEquiv e₁ f₁ x he₁ hf₁ b₁ = gaugeFiberEquiv e₂ f₂ x he₂ hf₂ b₂ := by
  apply LinearEquiv.ext
  intro v
  apply (f₂.coordinates x hf₂).injective
  have hv := congrArg (fun g : SO₄ => (g : V ≃ₗ[ℝ] V) (e₁.coordinates x he₁ v)) h
  change f₂.coordinates x hf₂ ((f₁.coordinates x hf₁).symm
      ((b₁ : V ≃ₗ[ℝ] V) (e₁.coordinates x he₁ v))) =
    (b₂ : V ≃ₗ[ℝ] V)
      (e₂.coordinates x he₂ ((e₁.coordinates x he₁).symm
        (e₁.coordinates x he₁ v))) at hv
  rw [ContinuousLinearEquiv.symm_apply_apply] at hv
  change f₂.coordinates x hf₂ ((f₁.coordinates x hf₁).symm
      ((b₁ : V ≃ₗ[ℝ] V) (e₁.coordinates x he₁ v))) =
    f₂.coordinates x hf₂ ((f₂.coordinates x hf₂).symm
      ((b₂ : V ≃ₗ[ℝ] V) (e₂.coordinates x he₂ v)))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact hv

variable {ι : Type} (U : ι → Opens B) (hU : ⋃ i, (U i : Set B) = Set.univ)
  (e : ι → OrientedMetricBundleChart F E P oE)
  (f : ι → OrientedMetricBundleChart F' E' P' oE')
  (he : ∀ i, (U i : Set B) ⊆ (e i).chart.baseSet)
  (hf : ∀ i, (U i : Set B) ⊆ (f i).chart.baseSet)

local notation "g" => transitionCochain U e he
local notation "h" => transitionCochain U f hf
local notation "hg" => transitionCochain_isCocycle U e he
local notation "hh" => transitionCochain_isCocycle U f hf
local notation "Z" => cechCocycleBundleCore U g hg hU
local notation "Z'" => cechCocycleBundleCore U h hh hU

variable (A : C((cechCocycleBundleCore U (transitionCochain U e he)
    (transitionCochain_isCocycle U e he) hU).TotalSpace,
    (cechCocycleBundleCore U (transitionCochain U f hf)
      (transitionCochain_isCocycle U f hf) hU).TotalSpace))
  (hproj : ∀ p : (cechCocycleBundleCore U (transitionCochain U e he)
      (transitionCochain_isCocycle U e he) hU).TotalSpace, (A p).proj = p.proj)
  (hact : ∀ (p : (cechCocycleBundleCore U (transitionCochain U e he)
      (transitionCochain_isCocycle U e he) hU).TotalSpace) (a : SO₄),
    A (cechCocycleBundleRightTranslation U hU (transitionCochain U e he)
      (transitionCochain_isCocycle U e he) a p) =
      cechCocycleBundleRightTranslation U hU (transitionCochain U f hf)
        (transitionCochain_isCocycle U f hf) a (A p))

local notation "β" => cechCocycleBundleMapChartGauge U hU g hg h hh A hproj

include hact in
/-- The gauge extracted from the original principal map satisfies the actual vector transition
square, with no separately supplied compatibility grant. -/
theorem principalGauge_transition (i j : ι) (x : B) (hi : x ∈ U i) (hj : x ∈ U j) :
    (f i).transition (f j) x (hf i hi) (hf j hj) * β i ⟨x, hi⟩ =
      β j ⟨x, hj⟩ * (e i).transition (e j) x (he i hi) (he j hj) := by
  let a : Fin 2 → ι := ![i, j]
  let y : cechOverlap (fun i => (U i : Set B)) a :=
    ⟨x, by intro k; fin_cases k <;> assumption⟩
  have ht := congrArg (fun c : CechContinuousCochain (fun i => (U i : Set B)) SO₄ 1 => c a y)
    (cechCocycleBundleMapGauge_transform U hU g hg h hh A hproj hact)
  rw [cechGaugeTransform_apply] at ht
  change (f i).transition (f j) x (hf i hi) (hf j hj) =
    β j ⟨x, hj⟩ * (e i).transition (e j) x (he i hi) (he j hj) * (β i ⟨x, hi⟩)⁻¹ at ht
  exact (eq_mul_inv_iff_mul_eq).mp ht

/-- The actual principal gauge acts between the two original restricted vector charts. -/
@[expose] def principalLocalHomeomorph (i : ι) :
    (π F E) ⁻¹' (U i : Set B) ≃ₜ (π F' E') ⁻¹' (U i : Set B) :=
  chartGaugeComparisonHomeomorph (e i).chart (f i).chart (U i) (he i) (hf i)
    (e i).model (f i).model (β i)

include hact in
/-- The derived principal transition equation makes the actual local vector maps agree. -/
theorem principalLocalHomeomorph_agree (i j : ι) (p : TotalSpace F E)
    (hi : p.proj ∈ U i) (hj : p.proj ∈ U j) :
    (principalLocalHomeomorph U hU e f he hf A hproj i ⟨p, hi⟩).val =
      (principalLocalHomeomorph U hU e f he hf A hproj j ⟨p, hj⟩).val := by
  rcases p with ⟨x, v⟩
  unfold principalLocalHomeomorph
  rw [chartGaugeComparisonHomeomorph_fiber (e i) (f i) (U i) (he i) (hf i)
    (β i) ⟨x, hi⟩ v,
    chartGaugeComparisonHomeomorph_fiber (e j) (f j) (U j) (he j) (hf j) (β j) ⟨x, hj⟩ v]
  rw [gaugeFiberEquiv_eq_of_transition (e i) (e j) (f i) (f j) x
    (he i hi) (he j hj) (hf i hi) (hf j hj) _ _
    (principalGauge_transition U hU e f he hf A hproj hact i j x hi hj)]

/-- The original local comparison preserves the unchanged base projection. -/
theorem principalLocalHomeomorph_proj (i : ι) (p : (π F E) ⁻¹' (U i : Set B)) :
    (principalLocalHomeomorph U hU e f he hf A hproj i p).val.proj = p.val.proj :=
  chartGaugeComparisonHomeomorph_proj _ _ _ _ _ _ _ _ p

/-- Gluing the actual principal gauges gives a homeomorphism of the original vector bundles. -/
@[expose] def principalVectorHomeomorph : TotalSpace F E ≃ₜ TotalSpace F' E' :=
  homeomorphOfOpenBaseCover
    ⟨π F E, FiberBundle.continuous_proj F E⟩
    ⟨π F' E', FiberBundle.continuous_proj F' E'⟩ U
    (principalLocalHomeomorph U hU e f he hf A hproj)
    (principalLocalHomeomorph_agree U hU e f he hf A hproj hact) hU
    (principalLocalHomeomorph_proj U hU e f he hf A hproj)

/-- The global map equals each actual local map on the original restricted bundle. -/
theorem principalVectorHomeomorph_apply (i : ι) (p : (π F E) ⁻¹' (U i : Set B)) :
    principalVectorHomeomorph U hU e f he hf A hproj hact p.val =
      (principalLocalHomeomorph U hU e f he hf A hproj i p).val :=
  homeomorphOfOpenBaseCover_apply
    ⟨π F E, FiberBundle.continuous_proj F E⟩
    ⟨π F' E', FiberBundle.continuous_proj F' E'⟩ U
    (principalLocalHomeomorph U hU e f he hf A hproj)
    (principalLocalHomeomorph_agree U hU e f he hf A hproj hact) hU
    (principalLocalHomeomorph_proj U hU e f he hf A hproj) i p

/-- The global original fibre map is given in any one covering chart. -/
@[expose] def principalFiberEquiv (x : B) : E x ≃ₗ[ℝ] E' x :=
  gaugeFiberEquiv (e (cechCoverIndex U hU x)) (f (cechCoverIndex U hU x)) x
    (he _ (cechCoverIndex_mem U hU x)) (hf _ (cechCoverIndex_mem U hU x))
    (β (cechCoverIndex U hU x) ⟨x, cechCoverIndex_mem U hU x⟩)

/-- The global homeomorphism acts by the specified original fibre linear equivalences. -/
theorem principalVectorHomeomorph_mk (x : B) (v : E x) :
    principalVectorHomeomorph U hU e f he hf A hproj hact (TotalSpace.mk x v) =
      TotalSpace.mk x (principalFiberEquiv U hU e f he hf A hproj x v) := by
  rw [principalVectorHomeomorph_apply U hU e f he hf A hproj hact
    (cechCoverIndex U hU x) ⟨TotalSpace.mk x v, cechCoverIndex_mem U hU x⟩]
  exact chartGaugeComparisonHomeomorph_fiber
    (e (cechCoverIndex U hU x)) (f (cechCoverIndex U hU x))
    (U (cechCoverIndex U hU x)) (he _) (hf _) (β _)
    ⟨x, cechCoverIndex_mem U hU x⟩ v

include hact in
/-- Every covering chart gives the same global original fibre map. -/
theorem principalFiberEquiv_eq_gauge (i : ι) (x : B) (hi : x ∈ U i) :
    principalFiberEquiv U hU e f he hf A hproj x =
      gaugeFiberEquiv (e i) (f i) x (he i hi) (hf i hi) (β i ⟨x, hi⟩) := by
  apply LinearEquiv.ext
  intro v
  apply TotalSpace.mk_injective (F := F') x
  have ht := principalVectorHomeomorph_apply U hU e f he hf A hproj hact
    i ⟨TotalSpace.mk x v, hi⟩
  rw [principalVectorHomeomorph_mk] at ht
  exact ht.trans (chartGaugeComparisonHomeomorph_fiber
    (e i) (f i) (U i) (he i) (hf i) (β i) ⟨x, hi⟩ v)

include hact in
/-- The principal-induced fibre map takes each original chart frame to the target frame
acted on by the very gauge extracted from the actual principal map. -/
theorem principalFiberEquiv_frame (i : ι) (x : B) (hi : x ∈ U i) (v : V) :
    principalFiberEquiv U hU e f he hf A hproj x (((e i).frame ⟨x, he i hi⟩).frame v) =
      ((f i).frame ⟨x, hf i hi⟩).frame ((β i ⟨x, hi⟩ : V ≃ₗ[ℝ] V) v) := by
  rw [principalFiberEquiv_eq_gauge U hU e f he hf A hproj hact i x hi]
  change ((f i).coordinates x (hf i hi)).symm
    ((β i ⟨x, hi⟩ : V ≃ₗ[ℝ] V)
      ((e i).coordinates x (he i hi) (((e i).coordinates x (he i hi)).symm v))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The global vector homeomorphism preserves the original base projection. -/
theorem principalVectorHomeomorph_proj (p : TotalSpace F E) :
    (principalVectorHomeomorph U hU e f he hf A hproj hact p).proj = p.proj := by
  rcases p with ⟨x, v⟩
  rw [principalVectorHomeomorph_mk]

/-- The global fibre map preserves the specified original quadratic forms. -/
theorem principalFiberEquiv_metric (x : B) (v : E x) :
    P' x (principalFiberEquiv U hU e f he hf A hproj x v) = P x v :=
  gaugeFiberEquiv_metric _ _ _ _ _ _ v

/-- The global fibre map preserves the specified original fibre orientations. -/
theorem principalFiberEquiv_orientation (x : B) :
    Orientation.map (Fin 4) (principalFiberEquiv U hU e f he hf A hproj x) (oE x) =
      oE' x :=
  gaugeFiberEquiv_orientation _ _ _ _ _ _

end Smoothability.OrientedMetricBundleChart
