/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothFrameCoefficients
import RicciFlow.Geometry.Manifold.SmoothMapTopology
import DifferentialGeometry.Tensor.RSTensor.Coordinates.Field

/-!
# The smooth topology on covariant two-tensor fields

The carrier is the existing tensor bundle's `Tensor0SField ∞ 2`. Its topology
controls every genuine scalar component derivative in every smooth local frame
and smooth base chart. Fiber and total-space topologies are left unchanged.
-/

noncomputable section

open Bundle Set Topology ChartedSpace IsManifold
open scoped Manifold ContDiff
open DifferentialGeometry.Tensor0SBundle

namespace SmoothTensorTopology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A smooth chart together with any smooth local frame of the existing
covariant two-tensor bundle on that chart's source. -/
structure ChartFrame (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] where
  /-- A member of the maximal smooth atlas. -/
  chart : SmoothMapTopology.Chart E M
  /-- The actual local tensor sections. -/
  frame : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E)) →
    (x : M) → Tensor0SSpace 2 𝓘(ℝ, E) x
  /-- Pointwise basis and smoothness on the chart source. -/
  isFrame : IsLocalFrameOn 𝓘(ℝ, E) (Tensor0SModel 2 ℝ E) ∞ frame chart.val.source

/-- Scalar components in the specified actual smooth local tensor frame. -/
def component (c : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E)))
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) : M → ℝ :=
  fun x => c.isFrame.coeff i x (A x)

/-- Tensor components written in the chosen chart are smooth on its open target. -/
theorem contDiffOn_component (c : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E)))
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    ContDiffOn ℝ ∞ (component c i A ∘ c.chart.val.symm) c.chart.val.target := by
  have h := c.isFrame.contMDiffOn_coeff_of_subset c.chart.val.open_source
    Subset.rfl (fun x => A x) A.contMDiff.contMDiffOn i
  exact (h.comp (contMDiffOn_symm_of_mem_maximalAtlas c.chart.property)
    c.chart.val.mapsTo_symm).contDiffOn

/-- The actual component derivative, as a compact-open continuous map on the
open chart target, linearly depending on the smooth tensor field. -/
def componentJet (c : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (j : ℕ) :
    Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) →ₗ[ℝ]
      C(c.chart.val.target, E [×j]→L[ℝ] ℝ) where
  toFun A := ⟨fun x => iteratedFDerivWithin ℝ j
      (component c i A ∘ c.chart.val.symm) c.chart.val.target x,
    continuousOn_iff_continuous_domRestrict.mp <|
      (contDiffOn_component c i A).continuousOn_iteratedFDerivWithin (by simp)
        c.chart.val.open_target.uniqueDiffOn⟩
  map_add' A B := by
    apply ContinuousMap.ext
    intro x
    have heq : component c i (A + B) ∘ c.chart.val.symm =
        (component c i A ∘ c.chart.val.symm) +
          (component c i B ∘ c.chart.val.symm) := by
      funext y
      exact (c.isFrame.coeff i _).map_add _ _
    simp only [heq, ContinuousMap.add_apply]
    exact iteratedFDerivWithin_add_apply
      ((contDiffOn_component c i A).of_le (by simp) x x.prop)
      ((contDiffOn_component c i B).of_le (by simp) x x.prop)
      c.chart.val.open_target.uniqueDiffOn x.prop
  map_smul' a A := by
    apply ContinuousMap.ext
    intro x
    have heq : component c i (a • A) ∘ c.chart.val.symm =
        a • (component c i A ∘ c.chart.val.symm) := by
      funext y
      exact (c.isFrame.coeff i _).map_smul a _
    simp only [heq, ContinuousMap.smul_apply, RingHom.id_apply]
    exact iteratedFDerivWithin_const_smul_apply
      ((contDiffOn_component c i A).of_le (by simp) x x.prop)
      c.chart.val.open_target.uniqueDiffOn x.prop

@[simp]
theorem componentJet_apply (c : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (j : ℕ)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) (x : c.chart.val.target) :
    componentJet c i j A x = iteratedFDerivWithin ℝ j
      (component c i A ∘ c.chart.val.symm) c.chart.val.target x := rfl

/-- The compact-open smooth topology on the existing two-tensor-field carrier. -/
instance instTopologicalSpace :
    TopologicalSpace (Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :=
  ⨅ (c : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (j : ℕ),
    TopologicalSpace.induced (componentJet c i j) inferInstance

/-- Universal property of the genuine component-jet topology. -/
theorem continuous_iff_componentJet {P : Type*} [TopologicalSpace P]
    (A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    Continuous A ↔ ∀ (c : ChartFrame E M) i j,
      Continuous fun p => componentJet c i j (A p) := by
  change Continuous[_, ⨅ (c : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (j : ℕ),
    TopologicalSpace.induced (componentJet c i j) inferInstance] A ↔ _
  simp only [continuous_iInf_rng, continuous_induced_rng, Function.comp_def]

/-- Every component-jet map is continuous. -/
theorem continuous_componentJet (c : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (j : ℕ) :
    Continuous (componentJet c i j) :=
  (continuous_iff_componentJet id).mp continuous_id c i j

/-- Arbitrary-parameter continuity is equivalent to joint continuity of all
spatial component derivatives, with every derivative order retained. -/
theorem continuous_iff_joint_componentJet {P : Type*} [TopologicalSpace P]
    (A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    Continuous A ↔ ∀ (c : ChartFrame E M) i j,
      Continuous fun z : P × c.chart.val.target => componentJet c i j (A z.1) z.2 := by
  rw [continuous_iff_componentJet]
  apply forall_congr'
  intro c
  let : LocallyCompactSpace c.chart.val.target :=
    c.chart.val.open_target.isOpenEmbedding_subtypeVal.locallyCompactSpace
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  exact ⟨fun h => (h.comp continuous_fst).eval continuous_snd,
    fun h => ContinuousMap.continuous_of_continuous_uncurry _ h⟩

instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) where
  continuous_add := (continuous_iff_componentJet _).mpr fun c i j => by
    simp_rw [map_add]
    exact ((continuous_componentJet c i j).comp continuous_fst).add
        ((continuous_componentJet c i j).comp continuous_snd)
  continuous_neg := (continuous_iff_componentJet _).mpr fun c i j => by
    simp_rw [map_neg]
    exact (continuous_componentJet c i j).neg

instance instContinuousSMul :
    ContinuousSMul ℝ (Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) where
  continuous_smul := (continuous_iff_componentJet _).mpr fun c i j => by
    simp_rw [map_smul]
    exact continuous_fst.smul ((continuous_componentJet c i j).comp continuous_snd)

/-- Smooth chart/frame pairs cover the whole manifold. -/
theorem exists_chartFrame (x : M) :
    ∃ c : ChartFrame E M, x ∈ c.chart.val.source := by
  let e := trivializationAt (Tensor0SModel 2 ℝ E)
    (fun x : M => Tensor0SSpace 2 𝓘(ℝ, E) x) x
  let b := Module.finBasis ℝ (Tensor0SModel 2 ℝ E)
  let c : ChartFrame E M :=
    ⟨⟨chartAt E x, chart_mem_maximalAtlas x⟩, e.localFrame b,
      e.isLocalFrameOn_localFrame_baseSet 𝓘(ℝ, E) ∞ b⟩
  exact ⟨c, mem_chart_source E x⟩

/-- Evaluation of a component at a variable point in its chart source is continuous. -/
theorem continuous_component_eval (c : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) :
    Continuous (fun z : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) ×
      c.chart.val.source => component c i z.1 z.2) := by
  let φ : c.chart.val.source → c.chart.val.target :=
    fun x => ⟨c.chart.val x, c.chart.val.map_source x.prop⟩
  have hφ : Continuous φ :=
    (continuousOn_iff_continuous_domRestrict.mp c.chart.val.continuousOn).subtype_mk _
  let : LocallyCompactSpace c.chart.val.target :=
    c.chart.val.open_target.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have h := ((continuous_componentJet c i 0).comp continuous_fst).eval
    (hφ.comp continuous_snd)
  have h' := (continuous_eval_const (0 : Fin 0 → E)).comp h
  convert h' using 1
  funext z
  simp only [componentJet_apply, iteratedFDerivWithin_zero_apply, Function.comp_apply, φ]
  rw [c.chart.val.left_inv z.2.prop]

/-- Evaluation at a fixed point lands continuously in the existing tensor fiber. -/
theorem continuous_eval_at (x : M) :
    Continuous (fun A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) => A x) := by
  obtain ⟨c, hx⟩ := exists_chartFrame (E := E) x
  have hc (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) :
      Continuous (fun A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) =>
        component c i A x) :=
    (continuous_component_eval c i).comp
      (continuous_id.prodMk (continuous_const (y := (⟨x, hx⟩ : c.chart.val.source))))
  have h := continuous_finsetSum (s := Finset.univ) (fun i _ =>
    (hc i).smul (continuous_const (y := c.frame i x)))
  exact h.congr fun A => (c.isFrame.coeff_sum_eq (fun y => A y) hx).symm

/-- Evaluation at a variable point is continuous into the existing tensor total space. -/
theorem continuous_eval :
    Continuous (fun z : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) × M =>
      TotalSpace.mk' (Tensor0SModel 2 ℝ E) z.2 (z.1 z.2)) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuous_snd.continuousAt, ?_⟩
  let e := trivializationAt (Tensor0SModel 2 ℝ E)
    (fun x : M => Tensor0SSpace 2 𝓘(ℝ, E) x) z.2
  let b := Module.finBasis ℝ (Tensor0SModel 2 ℝ E)
  let c : ChartFrame E M :=
    ⟨⟨chartAt E z.2, chart_mem_maximalAtlas z.2⟩, e.localFrame b,
      e.isLocalFrameOn_localFrame_baseSet 𝓘(ℝ, E) ∞ b⟩
  let S : Set (Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) × M) :=
    Prod.snd ⁻¹' c.chart.val.source
  have hS : IsOpen S := c.chart.val.open_source.preimage continuous_snd
  have hzS : z ∈ S := mem_chart_source E z.2
  have hc (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) :
      Continuous (fun q : S => component c i q.val.1 q.val.2) :=
    (continuous_component_eval c i).comp
      (continuous_subtype_val.fst.prodMk
        (continuous_subtype_val.snd.subtype_mk (fun q : S => q.prop)))
  have hsum := continuous_finsetSum (s := Finset.univ)
    (fun i _ => (hc i).smul (continuous_const (y := b i)))
  have heq (q : S) :
      (e (TotalSpace.mk' (Tensor0SModel 2 ℝ E) q.val.2 (q.val.1 q.val.2))).2 =
        ∑ i, component c i q.val.1 q.val.2 • b i := by
    let ex := e.linearEquivAt ℝ q.val.2 q.prop
    have h := congrArg ex (c.isFrame.coeff_sum_eq (fun x => q.val.1 x) q.prop)
    change (e (TotalSpace.mk' (Tensor0SModel 2 ℝ E) q.val.2 (q.val.1 q.val.2))).2 = _ at h
    simpa only [map_sum, map_smul, component, c,
      e.localFrame_apply_of_mem_baseSet b q.prop,
      Bundle.Trivialization.basisAt, Module.Basis.map_apply,
      LinearEquiv.apply_symm_apply, ex] using h
  have hcont : ContinuousOn (fun q : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) × M =>
      (e (TotalSpace.mk' (Tensor0SModel 2 ℝ E) q.2 (q.1 q.2))).2) S :=
    continuousOn_iff_continuous_domRestrict.mpr (hsum.congr fun q => (heq q).symm)
  exact hcont.continuousAt (hS.mem_nhds hzS)

end SmoothTensorTopology
