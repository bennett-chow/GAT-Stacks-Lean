/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.MetricFrameBundle
public import Smoothability.Topology.SpinCocycleBundle
public import TauCeti.Topology.VectorBundle.EulerClass

/-! # Actual frame evaluation from a lifted normalized chart cocycle

The frame is an intrinsic isometry of the original fibre. Its evaluation uses
the original vector total-space topology and retains its exact chart formula.
No compactness, simple connectivity or existence of a Spin lift is assumed
beyond the displayed genuine lifted cocycle.
-/

public section
noncomputable section
open Bundle CategoryTheory Set TauCeti TopologicalSpace
open scoped Bundle

namespace Smoothability.OrientedMetricBundleChart

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  {P : ∀ x, QuadraticForm ℝ (E x)} {oE : ∀ x, Orientation ℝ (E x) (Fin 4)}
  {ι : Type} (U : ι → Opens B) (hU : ⋃ i, (U i : Set B) = univ)
  (e : ι → OrientedMetricBundleChart F E P oE)
  (he : ∀ i, (U i : Set B) ⊆ (e i).chart.baseSet)
  (l : CechContinuousCochain (fun i => (U i : Set B)) (spinGroup (realCliffordForm 4 0)) 1)
  (hl : IsCechOneCocycle (fun i => (U i : Set B)) l)
  (hp : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set B)) a),
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom (l a x) =
      transitionCochain U e he a x)

local notation "V₄" => Fin 4 → ℝ
local notation "SO₄" => TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)
local notation "L" => cechCocycleBundleCore U l hl hU
local notation "g" => transitionCochain U e he
local notation "hg" => transitionCochain_isCocycle U e he
local notation "q" => spinCechBundleProjection U hU 4 g hg l hl hp

/-- A point of the actual lifted cocycle bundle is an actual linear frame of
the original vector fibre, via the full intrinsic metric-frame identification. -/
@[expose] def spinFrame (p : (L).TotalSpace) : V₄ ≃ₗ[ℝ] E p.proj :=
  (frameBundleHomeomorph U hU e he (q p)).frame.toLinearEquiv

/-- The lifted frame preserves the actual specified fibre quadratic form. -/
theorem spinFrame_metric (p : (L).TotalSpace) (v : V₄) :
    P p.proj (spinFrame U hU e he l hl hp p v) = realCliffordForm 4 0 v :=
  (frameBundleHomeomorph U hU e he (q p)).frame.map_app v

/-- The lifted frame preserves the actual specified original fibre orientation. -/
theorem spinFrame_orientation (p : (L).TotalSpace) :
    Orientation.map (Fin 4) (spinFrame U hU e he l hl hp p)
      (Module.Basis.orientation (Pi.basisFun ℝ (Fin 4))) = oE p.proj :=
  (frameBundleHomeomorph U hU e he (q p)).map_orientation

/-- Evaluation is jointly continuous in the original vector total space. -/
theorem continuous_spinFrame_evaluation :
    Continuous (fun p : (L).TotalSpace × V₄ =>
      (⟨p.1.proj, spinFrame U hU e he l hl hp p.1 p.2⟩ : TotalSpace F E)) :=
  (continuous_intrinsicFrame_evaluation U hU e he).comp
    (((frameBundleHomeomorph U hU e he).continuous.comp (q).continuous).prodMap continuous_id)

/-- The actual continuous evaluation into the original vector bundle. -/
@[expose] def spinFrameMap : TopCat.of ((L).TotalSpace × V₄) ⟶ TopCat.of (TotalSpace F E) :=
  TopCat.ofHom ⟨fun p => ⟨p.1.proj, spinFrame U hU e he l hl hp p.1 p.2⟩,
    continuous_spinFrame_evaluation U hU e he l hl hp⟩

/-- Frame evaluation lies over the original base point. -/
theorem spinFrameMap_proj (p : (L).TotalSpace × V₄) :
    (spinFrameMap U hU e he l hl hp p).proj = p.1.proj := rfl

/-- The original nonzero-vector condition is preserved and reflected. -/
theorem spinFrameMap_nonzero (p : (L).TotalSpace × V₄) :
    (spinFrameMap U hU e he l hl hp p).2 ≠ 0 ↔ p.2 ≠ 0 :=
  (spinFrame U hU e he l hl hp p.1).map_ne_zero_iff

/-- Evaluation maps the actual product nonzero locus into the original zero complement. -/
theorem spinFrameMap_mapsTo :
    MapsTo (spinFrameMap U hU e he l hl hp) {p : (L).TotalSpace × V₄ | p.2 ≠ 0}
      (zeroSectionCompl F E) :=
  fun p hp' => mem_zeroSectionCompl.mpr
    ((spinFrameMap_nonzero U hU e he l hl hp p).mpr hp')

/-- Frame evaluation is a map of the original total-space/nonzero-vector pairs. -/
@[expose] def spinThomMap :
    TopPair.ofSubset (X := TopCat.of ((L).TotalSpace × V₄)) {p | p.2 ≠ 0} ⟶ thomPair F E :=
  TopPair.ofSubsetMap (spinFrameMap U hU e he l hl hp)
    (spinFrameMap_mapsTo U hU e he l hl hp)

/-- The actual trivial bundle over the Spin total space has its original product pair. -/
@[expose] def spinTrivialThomProductIso :
    thomPair V₄ (Bundle.Trivial (L).TotalSpace V₄) ≅
      TopPair.ofSubset (X := TopCat.of ((L).TotalSpace × V₄)) {p | p.2 ≠ 0} :=
  TopPair.ofSubsetIso (Bundle.Trivial.homeomorphProd (L).TotalSpace V₄)
    (fun _ => mem_zeroSectionCompl)

/-- The actual trivial bundle on Spin frames maps to the original vector Thom pair. -/
@[expose] def spinTrivialThomMap :
    thomPair V₄ (Bundle.Trivial (L).TotalSpace V₄) ⟶ thomPair F E :=
  (spinTrivialThomProductIso U hU l hl).hom ≫ spinThomMap U hU e he l hl hp

/-- In every supplied original chart, the frame evaluates by the actual local
Spin action. No representation or chart-compatibility equation is supplied as a premise. -/
theorem spinFrame_coordinates (i : ι) (p : (L).TotalSpace) (hi : p.proj ∈ U i) (v : V₄) :
    (e i).coordinates p.proj (he i hi) (spinFrame U hU e he l hl hp p v) =
      ((L).localTriv i p).2 • v := by
  have hc := frameBundleHomeomorph_coordinates U hU e he i (q p) hi v
  have hq := spinCechBundleProjection_localTriv U hU 4 g hg l hl hp i p hi
  have haction : ((CliffordAlgebra.realCliffordSpinProjectionZero 4
      ((L).localTriv i p).2 : SO₄) : V₄ ≃ₗ[ℝ] V₄) v = ((L).localTriv i p).2 • v := by
    rw [CliffordAlgebra.realCliffordSpinProjectionZero_apply,
      CliffordAlgebra.realCliffordSpinDoubleCoverZero_rightHom,
      CliffordAlgebra.coe_spinToSpecialOrthogonal_apply, CliffordAlgebra.spinGroup_smul_apply]
  exact hc.trans ((congrArg (fun a : B × SO₄ => (a.2 : V₄ ≃ₗ[ℝ] V₄) v) hq).trans haction)

/-- Principal Spin translation is precomposition by the actual Clifford vector action. -/
theorem spinFrame_rightTranslation (p : (L).TotalSpace)
    (s : spinGroup (realCliffordForm 4 0)) (v : V₄) :
    spinFrame U hU e he l hl hp (cechCocycleBundleRightTranslation U hU l hl s p) v =
      spinFrame U hU e he l hl hp p (s • v) := by
  let i := cechCoverIndex U hU p.proj
  have hi := cechCoverIndex_mem U hU p.proj
  apply ((e i).coordinates p.proj (he i hi)).injective
  refine (spinFrame_coordinates U hU e he l hl hp i
    (cechCocycleBundleRightTranslation U hU l hl s p) hi v).trans ?_
  refine Eq.trans ?_ (spinFrame_coordinates U hU e he l hl hp i p hi (s • v)).symm
  change (((L).coordChange (cechCoverIndex U hU p.proj) i p.proj
    ((id (α := spinGroup (realCliffordForm 4 0)) p.2) * s)) • v) =
      (((L).coordChange (cechCoverIndex U hU p.proj) i p.proj
        (id (α := spinGroup (realCliffordForm 4 0)) p.2)) • (s • v))
  change ((cechExtendedTransition U l (cechCoverIndex U hU p.proj) i p.proj *
      ((id (α := spinGroup (realCliffordForm 4 0)) p.2) * s)) • v) =
    ((cechExtendedTransition U l (cechCoverIndex U hU p.proj) i p.proj *
      (id (α := spinGroup (realCliffordForm 4 0)) p.2)) • (s • v))
  rw [← mul_assoc, mul_smul]

end Smoothability.OrientedMetricBundleChart
