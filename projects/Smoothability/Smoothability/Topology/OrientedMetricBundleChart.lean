/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.LinearChartGaugeComparison
public import Smoothability.Topology.OrientedMetricFrame
public import Smoothability.LinearAlgebra.OrientedIsometry
public import Smoothability.Topology.CocycleChartSection

/-! # Original oriented metric charts and their actual special orthogonal transitions -/

public section
noncomputable section
open Bundle CategoryTheory Topology TauCeti
open scoped Bundle

namespace Smoothability

variable {B : Type} [TopologicalSpace B]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  (P : ∀ x, QuadraticForm ℝ (E x)) (oE : ∀ x, Orientation ℝ (E x) (Fin 4))

/-- An original linear bundle chart whose specified normalized coordinates preserve
an actual fibre quadratic form and orientation. This does not assert that such charts
exist for an arbitrary tangent bundle. -/
structure OrientedMetricBundleChart where
  /-- The chart on the original total space. -/
  chart : Trivialization F (π F E)
  /-- Fibre linearity of the original chart. -/
  [linear : chart.IsLinear ℝ]
  /-- The specified identification of its model with real four-space. -/
  model : F ≃L[ℝ] (Fin 4 → ℝ)
  /-- The coordinates preserve the given quadratic form. -/
  metric : ∀ x (hx : x ∈ chart.baseSet) (v : E x),
    realCliffordForm 4 0 (model (chart.continuousLinearEquivAt ℝ x hx v)) = P x v
  /-- The coordinates preserve the given orientation. -/
  orientation : ∀ x (hx : x ∈ chart.baseSet),
    Orientation.map (Fin 4)
      ((chart.continuousLinearEquivAt ℝ x hx).trans model).toLinearEquiv (oE x) =
      Module.Basis.orientation (Pi.basisFun ℝ (Fin 4))

attribute [instance] OrientedMetricBundleChart.linear

namespace OrientedMetricBundleChart
variable {F E P oE}
local notation "V" => Fin 4 → ℝ
local notation "Q" => realCliffordForm 4 0
local notation "o₀" => Module.Basis.orientation (Pi.basisFun ℝ (Fin 4))
local notation "SO₄" => TauCeti.QuadraticMap.specialOrthogonalGroup Q

/-- The normalized coordinates are the original fibre chart followed by its model map. -/
@[expose] def coordinates (e : OrientedMetricBundleChart F E P oE)
    (x : B) (hx : x ∈ e.chart.baseSet) : E x ≃L[ℝ] V :=
  (e.chart.continuousLinearEquivAt ℝ x hx).trans e.model

/-- Original chart coordinates, with their specified metric, form an actual isometry. -/
@[expose] def coordinateIsometry (e : OrientedMetricBundleChart F E P oE)
    (x : B) (hx : x ∈ e.chart.baseSet) : (P x).IsometryEquiv Q where
  toLinearEquiv := (e.coordinates x hx).toLinearEquiv
  map_app' := e.metric x hx

/-- The actual change from the first original coordinates to the second lies in SO(4). -/
@[expose] def transition (e f : OrientedMetricBundleChart F E P oE)
    (x : B) (he : x ∈ e.chart.baseSet) (hf : x ∈ f.chart.baseSet) : SO₄ :=
  ⟨((e.coordinates x he).symm.trans (f.coordinates x hf)).toLinearEquiv, by
    let g : TauCeti.QuadraticMap.orthogonalGroup Q :=
      ⟨((e.coordinateIsometry x he).symm.trans (f.coordinateIsometry x hf)).toLinearEquiv,
        TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr
          ((e.coordinateIsometry x he).symm.trans (f.coordinateIsometry x hf)).map_app⟩
    apply (orthogonalGroup_mem_special_iff_orientation
      (nondegenerate_realCliffordForm 4 0) g o₀ (by simp)).mpr
    change Orientation.map (Fin 4)
      ((e.coordinates x he).toLinearEquiv.symm.trans
        (f.coordinates x hf).toLinearEquiv) o₀ = o₀
    have heo : Orientation.map (Fin 4) (e.coordinates x he).toLinearEquiv (oE x) = o₀ :=
      e.orientation x he
    rw [Orientation.map_trans, ← Orientation.map_symm]
    rw [show (Orientation.map (Fin 4) (e.coordinates x he).toLinearEquiv).symm o₀ = oE x
      from (Equiv.symm_apply_eq _).mpr heo.symm]
    exact f.orientation x hf⟩

/-- The special orthogonal change acts by the original normalized coordinate change. -/
theorem transition_apply (e f : OrientedMetricBundleChart F E P oE)
    (x : B) (he : x ∈ e.chart.baseSet) (hf : x ∈ f.chart.baseSet) (v : V) :
    (e.transition f x he hf : V ≃ₗ[ℝ] V) v =
      f.coordinates x hf ((e.coordinates x he).symm v) := rfl

/-- Hence the transition equation holds on every actual original fibre vector. -/
theorem transition_coordinates (e f : OrientedMetricBundleChart F E P oE)
    (x : B) (he : x ∈ e.chart.baseSet) (hf : x ∈ f.chart.baseSet) (v : E x) :
    (e.transition f x he hf : V ≃ₗ[ℝ] V) (e.coordinates x he v) =
      f.coordinates x hf v := by
  rw [transition_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- Original transitions satisfy the cocycle multiplication with the principal convention. -/
theorem transition_mul (e f g : OrientedMetricBundleChart F E P oE)
    (x : B) (he : x ∈ e.chart.baseSet) (hf : x ∈ f.chart.baseSet)
    (hg : x ∈ g.chart.baseSet) :
    f.transition g x hf hg * e.transition f x he hf = e.transition g x he hg := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change g.coordinates x hg ((f.coordinates x hf).symm
    (f.coordinates x hf ((e.coordinates x he).symm v))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- Reversing the two original charts gives the inverse group transition. -/
theorem transition_inv (e f : OrientedMetricBundleChart F E P oE)
    (x : B) (he : x ∈ e.chart.baseSet) (hf : x ∈ f.chart.baseSet) :
    (e.transition f x he hf)⁻¹ = f.transition e x hf he := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rfl

private theorem continuous_transition_apply (e f : OrientedMetricBundleChart F E P oE)
    (v : V) : Continuous (fun x : ↥(e.chart.baseSet ∩ f.chart.baseSet) =>
      (e.transition f x.val x.property.1 x.property.2 : V ≃ₗ[ℝ] V) v) := by
  have hp : Continuous (fun x : ↥(e.chart.baseSet ∩ f.chart.baseSet) =>
      e.chart.toOpenPartialHomeomorph.symm (x.val, e.model.symm v)) :=
    e.chart.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      ((continuous_subtype_val : Continuous
        (fun x : ↥(e.chart.baseSet ∩ f.chart.baseSet) => x.val)).prodMk continuous_const)
      (fun x => by
        exact e.chart.mem_target.mpr x.property.1)
  have hf : Continuous (fun x : ↥(e.chart.baseSet ∩ f.chart.baseSet) =>
      f.chart (e.chart.toOpenPartialHomeomorph.symm (x.val, e.model.symm v))) :=
    f.chart.continuousOn.comp_continuous hp (fun x => by
      apply f.chart.mem_source.mpr
      rw [e.chart.proj_symm_apply' x.property.1]
      exact x.property.2)
  apply (f.model.continuous.comp hf.snd).congr
  intro x
  dsimp only [Function.comp_apply]
  erw [transition_apply, e.chart.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ)
    x.val x.property.1]
  rfl

/-- The actual SO(4) transition is continuous in the original matrix-induced group topology. -/
theorem continuous_transition (e f : OrientedMetricBundleChart F E P oE) :
    Continuous (fun x : ↥(e.chart.baseSet ∩ f.chart.baseSet) =>
      e.transition f x.val x.property.1 x.property.2) := by
  let : DecidableEq (Fin 4) := Classical.decEq _
  have hm (e f : OrientedMetricBundleChart F E P oE) :
      Continuous (fun x : ↥(e.chart.baseSet ∩ f.chart.baseSet) =>
        (_root_.QuadraticMap.specialOrthogonalToGeneralLinear Q
          (e.transition f x.val x.property.1 x.property.2) :
            Matrix (Fin 4) (Fin 4) ℝ)) := by
    apply continuous_matrix
    intro i j
    simp only [_root_.QuadraticMap.specialOrthogonalToGeneralLinear_apply]
    exact (continuous_apply i).comp (continuous_transition_apply e f (Pi.single j 1))
  apply (TauCeti.QuadraticMap.isEmbedding_specialOrthogonalToGeneralLinear Q).continuous_iff.mpr
  rw [Units.continuous_iff]
  constructor
  · exact hm e f
  · have hs : Continuous (fun x : ↥(e.chart.baseSet ∩ f.chart.baseSet) =>
        (⟨x.val, x.property.symm⟩ : ↥(f.chart.baseSet ∩ e.chart.baseSet))) :=
      continuous_subtype_val.subtype_mk _
    apply ((hm f e).comp hs).congr
    intro x
    dsimp only [Function.comp_apply]
    rw [← map_inv, transition_inv]

/-- The continuous transition cochain is constructed from the original metric charts. -/
@[expose] def transitionCochain {ι : Type} (U : ι → TopologicalSpace.Opens B)
    (e : ι → OrientedMetricBundleChart F E P oE)
    (he : ∀ i, (U i : Set B) ⊆ (e i).chart.baseSet) :
    CechContinuousCochain (fun i => (U i : Set B)) SO₄ 1 :=
  fun a => ⟨fun x => (e (a 0)).transition (e (a 1)) x.val
      (he _ (x.property 0)) (he _ (x.property 1)),
    ((e (a 0)).continuous_transition (e (a 1))).comp
      (continuous_subtype_val.subtype_mk
        (fun x => ⟨he _ (x.property 0), he _ (x.property 1)⟩))⟩

/-- The actual coordinate transition cochain satisfies the original principal cocycle law. -/
theorem transitionCochain_isCocycle {ι : Type} (U : ι → TopologicalSpace.Opens B)
    (e : ι → OrientedMetricBundleChart F E P oE)
    (he : ∀ i, (U i : Set B) ⊆ (e i).chart.baseSet) :
    IsCechOneCocycle (fun i => (U i : Set B)) (transitionCochain U e he) := by
  intro a x
  exact transition_mul (e (a 0)) (e (a 1)) (e (a 2)) x.val
    (he _ (x.property 0)) (he _ (x.property 1)) (he _ (x.property 2))

/-- The group transition is precisely the normalized original `coordChangeL`. -/
theorem transition_eq_coordChangeL (e f : OrientedMetricBundleChart F E P oE)
    (x : B) (he : x ∈ e.chart.baseSet) (hf : x ∈ f.chart.baseSet) :
    (e.transition f x he hf : V ≃ₗ[ℝ] V) =
      (e.model.symm.trans ((e.chart.coordChangeL ℝ f.chart x).trans f.model)).toLinearEquiv := by
  rw [← e.chart.comp_continuousLinearEquivAt_eq_coord_change f.chart ⟨he, hf⟩]
  rfl

/-- The inverse normalized chart is an actual oriented metric frame of the original fibre. -/
@[expose] def frame (e : OrientedMetricBundleChart F E P oE) (x : e.chart.baseSet) :
    OrientedMetricFrame F E Q P o₀ oE where
  proj := x.val
  frame := (e.coordinateIsometry x.val x.property).symm
  map_orientation := by
    change Orientation.map (Fin 4) (e.coordinates x.val x.property).toLinearEquiv.symm o₀ = _
    rw [← Orientation.map_symm, Equiv.symm_apply_eq]
    exact (e.orientation x.val x.property).symm

/-- The original normalized frames vary continuously in the intrinsic evaluation topology. -/
theorem continuous_frame (e : OrientedMetricBundleChart F E P oE) : Continuous e.frame := by
  apply (OrientedMetricFrame.continuous_iff _).mpr
  refine ⟨continuous_subtype_val, fun v => ?_⟩
  have hc := (e.chart.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    ((continuous_subtype_val : Continuous (fun x : e.chart.baseSet => x.val)).prodMk
      (continuous_const : Continuous (fun _ : e.chart.baseSet => e.model.symm v)))
    (fun x => e.chart.mem_target.mpr x.property))
  apply hc.congr
  intro x
  dsimp only [Function.comp_apply]
  erw [e.chart.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) x.val x.property]
  rfl

/-- Original chart frames satisfy the same right-action transition as the principal sections. -/
theorem frame_transition (e f : OrientedMetricBundleChart F E P oE)
    (x : B) (he : x ∈ e.chart.baseSet) (hf : x ∈ f.chart.baseSet) (v : V) :
    (e.frame ⟨x, he⟩).frame v =
      (f.frame ⟨x, hf⟩).frame ((e.transition f x he hf : V ≃ₗ[ℝ] V) v) := by
  change (e.coordinates x he).symm v =
    (f.coordinates x hf).symm ((e.transition f x he hf : V ≃ₗ[ℝ] V) v)
  rw [transition_apply, ContinuousLinearEquiv.symm_apply_apply]

end OrientedMetricBundleChart
end Smoothability
