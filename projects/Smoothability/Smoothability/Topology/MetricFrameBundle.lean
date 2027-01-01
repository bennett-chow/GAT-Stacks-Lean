/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OrientedMetricBundleChart
public import Smoothability.Topology.CechCocycleBundleAction
public import Smoothability.Topology.OrthogonalGaugeProduct
public import TauCeti.Topology.Algebra.QuadraticForm.RealSpecialOrthogonal

/-! # A normalized chart cocycle parametrizes all intrinsic original metric frames

The base and original bundle total space need not be compact or Hausdorff.
Continuity of the inverse is proved on the original chart domains. Only the
already established compactness of the structure group SO(4) is used to recover
continuity of its coordinates from the fixed-vector evaluations.
-/

public section
noncomputable section
open Bundle Topology TauCeti
open scoped Bundle

namespace Smoothability

private theorem isEmbedding_specialOrthogonalFour_evaluation :
    IsEmbedding (fun g : TauCeti.QuadraticMap.specialOrthogonalGroup
      (realCliffordForm 4 0) => fun v : Fin 4 → ℝ =>
        (g : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) v) := by
  have hc : Continuous (fun g : TauCeti.QuadraticMap.specialOrthogonalGroup
      (realCliffordForm 4 0) => fun v : Fin 4 → ℝ =>
        (g : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) v) :=
    continuous_pi fun v => continuous_specialOrthogonalFour_vectorAction.comp
      (continuous_id.prodMk (continuous_const (y := v)))
  apply (hc.isClosedEmbedding ?_).isEmbedding
  intro g h he
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  exact congrFun he v

namespace OrientedMetricBundleChart

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  {P : ∀ x, QuadraticForm ℝ (E x)} {oE : ∀ x, Orientation ℝ (E x) (Fin 4)}

local notation "V" => Fin 4 → ℝ
local notation "Q" => realCliffordForm 4 0
local notation "o₀" => Module.Basis.orientation (Pi.basisFun ℝ (Fin 4))
local notation "SO₄" => TauCeti.QuadraticMap.specialOrthogonalGroup Q

/-- An original normalized chart parametrizes all oriented isometric frames of
each original fibre, not merely a selected family of frames. -/
@[expose] def frameFiberEquiv (e : OrientedMetricBundleChart F E P oE)
    (x : B) (hx : x ∈ e.chart.baseSet) :
    SO₄ ≃ {f : (Q).IsometryEquiv (P x) //
      Orientation.map (Fin 4) f.toLinearEquiv o₀ = oE x} :=
  (specialOrthogonalGroupEquivOrientedIsometry (nondegenerate_realCliffordForm 4 0)
    (e.coordinateIsometry x hx).symm o₀ (by simp)).trans
      (Equiv.subtypeEquivRight fun f => by
        rw [show Orientation.map (Fin 4)
          (e.coordinateIsometry x hx).symm.toLinearEquiv o₀ = oE x from
            (e.frame ⟨x, hx⟩).map_orientation])

/-- The fibre parametrization evaluates the original group action in the
inverse of precisely the supplied original normalized chart. -/
theorem frameFiberEquiv_apply (e : OrientedMetricBundleChart F E P oE)
    (x : B) (hx : x ∈ e.chart.baseSet) (g : SO₄) (v : V) :
    (e.frameFiberEquiv x hx g).1 v =
      (e.coordinates x hx).symm ((g : V ≃ₗ[ℝ] V) v) := rfl

/-- Conversely, the coordinate of an arbitrary intrinsic fibre frame is its
actual composite with the supplied normalized coordinates. -/
theorem frameFiberEquiv_symm_apply (e : OrientedMetricBundleChart F E P oE)
    (x : B) (hx : x ∈ e.chart.baseSet)
    (f : {f : (Q).IsometryEquiv (P x) //
      Orientation.map (Fin 4) f.toLinearEquiv o₀ = oE x}) (v : V) :
    ((e.frameFiberEquiv x hx).symm f : V ≃ₗ[ℝ] V) v =
      e.coordinates x hx (f.1 v) := rfl

variable {ι : Type} (U : ι → TopologicalSpace.Opens B)
  (hU : ⋃ i, (U i : Set B) = Set.univ)
  (e : ι → OrientedMetricBundleChart F E P oE)
  (he : ∀ i, (U i : Set B) ⊆ (e i).chart.baseSet)

local notation "Z" => cechCocycleBundleCore U (transitionCochain U e he)
  (transitionCochain_isCocycle U e he) hU
local notation "Frames" => OrientedMetricFrame F E Q P o₀ oE

/-- The chart cocycle bundle parametrizes exactly the entire intrinsic oriented
metric frame space of the original vector bundle. -/
@[expose] def frameBundleEquiv : (Z).TotalSpace ≃ Frames where
  toFun p :=
    let f := (e (cechCoverIndex U hU p.proj)).frameFiberEquiv p.proj
      (he _ (cechCoverIndex_mem U hU p.proj)) (id (α := SO₄) p.2)
    ⟨p.proj, f.1, f.2⟩
  invFun f := ⟨f.proj,
    ((e (cechCoverIndex U hU f.proj)).frameFiberEquiv f.proj
      (he _ (cechCoverIndex_mem U hU f.proj))).symm ⟨f.frame, f.map_orientation⟩⟩
  left_inv p := by
    cases p with
    | mk x g =>
      apply congrArg (TotalSpace.mk x)
      exact ((e (cechCoverIndex U hU x)).frameFiberEquiv x
        (he _ (cechCoverIndex_mem U hU x))).symm_apply_apply g
  right_inv f := by
    cases f with
    | mk x f hf =>
      have h := congrArg Subtype.val
        (((e (cechCoverIndex U hU x)).frameFiberEquiv x
          (he _ (cechCoverIndex_mem U hU x))).apply_symm_apply ⟨f, hf⟩)
      exact OrientedMetricFrame.ext rfl (heq_of_eq h)

/-- The identification retains the actual original base point. -/
theorem frameBundleEquiv_proj (p : (Z).TotalSpace) :
    (frameBundleEquiv U hU e he p).proj = p.proj := rfl

/-- Its inverse retains that same original base point. -/
theorem frameBundleEquiv_symm_proj (f : Frames) :
    ((frameBundleEquiv U hU e he).symm f).proj = f.proj := rfl

/-- The global frame evaluates using the original chosen chart and group element. -/
theorem frameBundleEquiv_apply (p : (Z).TotalSpace) (v : V) :
    (frameBundleEquiv U hU e he p).frame v =
      ((e (cechCoverIndex U hU p.proj)).coordinates p.proj
        (he _ (cechCoverIndex_mem U hU p.proj))).symm
          ((id (α := SO₄) p.2 : V ≃ₗ[ℝ] V) v) := rfl

/-- Every supplied original chart reads the constructed frame as its exact
original SO(4) bundle coordinate. -/
theorem frameBundleEquiv_coordinates (i : ι) (p : (Z).TotalSpace)
    (hp : p.proj ∈ U i) (v : V) :
    (e i).coordinates p.proj (he i hp) ((frameBundleEquiv U hU e he p).frame v) =
      (((Z).localTriv i p).2 : V ≃ₗ[ℝ] V) v := by
  rw [frameBundleEquiv_apply, FiberBundleCore.localTriv_apply]
  change (e i).coordinates p.proj (he i hp)
      (((e (cechCoverIndex U hU p.proj)).coordinates p.proj
        (he _ (cechCoverIndex_mem U hU p.proj))).symm
          ((id (α := SO₄) p.2 : V ≃ₗ[ℝ] V) v)) =
    (((cechCocycleBundleCore U (transitionCochain U e he)
      (transitionCochain_isCocycle U e he) hU).coordChange
        (cechCoverIndex U hU p.proj) i p.proj (id (α := SO₄) p.2) : V ≃ₗ[ℝ] V) v)
  rw [cechCocycleBundleCore_coordChange U (transitionCochain U e he)
    (transitionCochain_isCocycle U e he) hU
    (cechCoverIndex U hU p.proj) i p.proj (cechCoverIndex_mem U hU p.proj) hp]
  rfl

/-- Evaluation lands in the original total space and uses the original chart
inverse, with no replacement of the original topology or fibre action. -/
theorem frameBundleEquiv_evaluation (i : ι) (p : (Z).TotalSpace)
    (hp : p.proj ∈ U i) (v : V) :
    (⟨p.proj, (frameBundleEquiv U hU e he p).frame v⟩ : TotalSpace F E) =
      (e i).chart.toOpenPartialHomeomorph.symm
        (p.proj, (e i).model.symm ((((Z).localTriv i p).2 : V ≃ₗ[ℝ] V) v)) := by
  rw [(e i).chart.symm_apply_eq_mk_continuousLinearEquivAt_symm
    (R := ℝ) p.proj (he i hp)]
  apply congrArg (TotalSpace.mk p.proj)
  change (frameBundleEquiv U hU e he p).frame v =
    ((e i).coordinates p.proj (he i hp)).symm
      ((((Z).localTriv i p).2 : V ≃ₗ[ℝ] V) v)
  apply ((e i).coordinates p.proj (he i hp)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact frameBundleEquiv_coordinates U hU e he i p hp v

/-- Every arbitrary intrinsic frame has the expected coordinate in every chart. -/
theorem frameBundleEquiv_symm_coordinates (i : ι) (f : Frames)
    (hf : f.proj ∈ U i) (v : V) :
    (((Z).localTriv i ((frameBundleEquiv U hU e he).symm f)).2 : V ≃ₗ[ℝ] V) v =
      (e i).coordinates f.proj (he i hf) (f.frame v) := by
  have h := frameBundleEquiv_coordinates U hU e he i
    ((frameBundleEquiv U hU e he).symm f) hf v
  have hframe :
      (frameBundleEquiv U hU e he ((frameBundleEquiv U hU e he).symm f)).frame =
        f.frame :=
    congrArg Subtype.val
      (((e (cechCoverIndex U hU f.proj)).frameFiberEquiv f.proj
        (he _ (cechCoverIndex_mem U hU f.proj))).apply_symm_apply
          ⟨f.frame, f.map_orientation⟩)
  exact h.symm.trans (congrArg (fun k : (Q).IsometryEquiv (P f.proj) =>
    (e i).coordinates f.proj (he i hf) (k v)) hframe)

private theorem continuousOn_frameBundleEquiv_evaluation (i : ι) :
    ContinuousOn (fun p : (Z).TotalSpace × V =>
      (⟨p.1.proj, (frameBundleEquiv U hU e he p.1).frame p.2⟩ : TotalSpace F E))
      {p | p.1.proj ∈ U i} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let D := {p : (Z).TotalSpace × V | p.1.proj ∈ U i}
  have ht : Continuous (fun p : D => (Z).localTriv i p.val.1) :=
    ((Z).localTriv i).continuousOn.comp_continuous
      (continuous_fst.comp continuous_subtype_val)
      (fun p => ((Z).localTriv i).mem_source.mpr p.property)
  have hb : Continuous (fun p : D => p.val.1.proj) :=
    (Z).continuous_proj.comp (continuous_fst.comp continuous_subtype_val)
  have ha : Continuous (fun p : D =>
      (((Z).localTriv i p.val.1).2 : V ≃ₗ[ℝ] V) p.val.2) :=
    continuous_specialOrthogonalFour_vectorAction.comp
      (ht.snd.prodMk (continuous_snd.comp continuous_subtype_val))
  have hc := (e i).chart.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    (hb.prodMk ((e i).model.symm.continuous.comp ha))
    (fun p : D => (e i).chart.mem_target.mpr (he i p.property))
  apply hc.congr
  intro p
  exact (frameBundleEquiv_evaluation U hU e he i p.val.1 p.property p.val.2).symm

/-- Frame evaluation is jointly continuous, proved on the original chart cover. -/
theorem continuous_frameBundleEquiv_evaluation :
    Continuous (fun p : (Z).TotalSpace × V =>
      (⟨p.1.proj, (frameBundleEquiv U hU e he p.1).frame p.2⟩ : TotalSpace F E)) := by
  rw [continuous_iff_continuousAt]
  intro p
  let i := cechCoverIndex U hU p.1.proj
  have hp : p.1.proj ∈ U i := cechCoverIndex_mem U hU p.1.proj
  exact (continuousOn_frameBundleEquiv_evaluation U hU e he i).continuousAt
    (((U i).isOpen.preimage ((Z).continuous_proj.comp continuous_fst)).mem_nhds hp)

/-- The algebraic identification is continuous in the original evaluation topology. -/
theorem continuous_frameBundleEquiv : Continuous (frameBundleEquiv U hU e he) := by
  apply (OrientedMetricFrame.continuous_iff _).mpr
  refine ⟨(Z).continuous_proj, fun v => ?_⟩
  exact (continuous_frameBundleEquiv_evaluation U hU e he).comp
    (continuous_id.prodMk (continuous_const (y := v)))

private theorem continuousOn_frameBundleEquiv_symm (i : ι) :
    ContinuousOn (frameBundleEquiv U hU e he).symm {f | f.proj ∈ U i} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let D := {f : Frames | f.proj ∈ U i}
  have hb : Continuous (fun f : D => f.val.proj) :=
    OrientedMetricFrame.continuous_proj.comp continuous_subtype_val
  have hg : Continuous (fun f : D =>
      ((Z).localTriv i ((frameBundleEquiv U hU e he).symm f.val)).2) := by
    apply isEmbedding_specialOrthogonalFour_evaluation.continuous_iff.mpr
    apply continuous_pi
    intro v
    have hv : Continuous (fun f : D => (e i).chart
        (⟨f.val.proj, f.val.frame v⟩ : TotalSpace F E)) :=
      (e i).chart.continuousOn.comp_continuous
        ((OrientedMetricFrame.continuous_eval v).comp continuous_subtype_val)
        (fun f => (e i).chart.mem_source.mpr (he i f.property))
    apply ((e i).model.continuous.comp hv.snd).congr
    intro f
    exact (frameBundleEquiv_symm_coordinates U hU e he i f.val f.property v).symm
  have ht : Continuous (fun f : D =>
      (Z).localTriv i ((frameBundleEquiv U hU e he).symm f.val)) := hb.prodMk hg
  have hc := ((Z).localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    ht (fun f : D => ((Z).localTriv i).mem_target.mpr f.property)
  apply hc.congr
  intro f
  exact ((Z).localTriv i).symm_apply_apply
    (((Z).localTriv i).mem_source.mpr f.property)

/-- The inverse is continuous locally on the supplied chart cover; the original
base and the entire bundle total space are not assumed compact. -/
theorem continuous_frameBundleEquiv_symm :
    Continuous (frameBundleEquiv U hU e he).symm := by
  rw [continuous_iff_continuousAt]
  intro f
  let i := cechCoverIndex U hU f.proj
  have hf : f.proj ∈ U i := cechCoverIndex_mem U hU f.proj
  exact (continuousOn_frameBundleEquiv_symm U hU e he i).continuousAt
    (((U i).isOpen.preimage OrientedMetricFrame.continuous_proj).mem_nhds hf)

/-- The actual SO(4) cocycle bundle is homeomorphic over the same base to all
intrinsic oriented metric frames of the original vector bundle. -/
@[expose] def frameBundleHomeomorph : (Z).TotalSpace ≃ₜ Frames where
  toEquiv := frameBundleEquiv U hU e he
  continuous_toFun := continuous_frameBundleEquiv U hU e he
  continuous_invFun := continuous_frameBundleEquiv_symm U hU e he

/-- The homeomorphism keeps the actual original base point. -/
theorem frameBundleHomeomorph_proj (p : (Z).TotalSpace) :
    (frameBundleHomeomorph U hU e he p).proj = p.proj := rfl

/-- The topological identification retains the exact evaluation in every chart. -/
theorem frameBundleHomeomorph_coordinates (i : ι) (p : (Z).TotalSpace)
    (hp : p.proj ∈ U i) (v : V) :
    (e i).coordinates p.proj (he i hp) ((frameBundleHomeomorph U hU e he p).frame v) =
      (((Z).localTriv i p).2 : V ≃ₗ[ℝ] V) v :=
  frameBundleEquiv_coordinates U hU e he i p hp v

/-- Right principal translation is exactly precomposition of the actual
original fibre frame by the given SO(4) linear action. -/
theorem frameBundleHomeomorph_rightTranslation (p : (Z).TotalSpace) (s : SO₄) (v : V) :
    (frameBundleHomeomorph U hU e he
      (cechCocycleBundleRightTranslation U hU (transitionCochain U e he)
        (transitionCochain_isCocycle U e he) s p)).frame v =
      (frameBundleHomeomorph U hU e he p).frame ((s : V ≃ₗ[ℝ] V) v) := rfl

include U hU e he in
/-- The intrinsic evaluation topology supports joint evaluation for this
original charted metric bundle, with no compactness assumption on the base. -/
theorem continuous_intrinsicFrame_evaluation :
    Continuous (fun p : Frames × V =>
      (⟨p.1.proj, p.1.frame p.2⟩ : TotalSpace F E)) := by
  have hc := (continuous_frameBundleEquiv_evaluation U hU e he).comp
    ((frameBundleHomeomorph U hU e he).symm.continuous.prodMap continuous_id)
  apply hc.congr
  intro p
  have h := (frameBundleHomeomorph U hU e he).apply_symm_apply p.1
  exact congrArg (fun f : Frames =>
    (⟨f.proj, f.frame p.2⟩ : TotalSpace F E)) h

end OrientedMetricBundleChart
end Smoothability
