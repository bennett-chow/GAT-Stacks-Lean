/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.LocalFrameGeometry

/-! Actual chart and dependent-frame pullback of the native curvature formula. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof

namespace HermitianCurvatureCandidates
universe uE uM uF uV
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The genuine linear chart is holomorphic on its original source. -/
theorem linearChart_complex {k : ℕ} (L : E ≃L[ℂ] Model k) (x : M) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Model k) ∞ (linearChart L x)
      (linearChart L x).source := by
  have hc := contMDiffOn_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x)
  exact (L.contDiff.contMDiff.comp_contMDiffOn hc).mono fun y hy => hy.1

/-- The inverse chart is holomorphic only on its actual target. -/
theorem linearChart_symm_complex {k : ℕ} (L : E ≃L[ℂ] Model k) (x : M) :
    ContMDiffOn 𝓘(ℂ, Model k) 𝓘(ℂ, E) ∞ (linearChart L x).symm
      (linearChart L x).target := by
  have hc := contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x)
  have h := hc.comp L.symm.contDiff.contMDiff.contMDiffOn
      (s := L '' (chartAt E x).target) (by
        rintro _ ⟨z, hz, rfl⟩
        simpa using hz)
  refine h.congr_mono (fun z _ => rfl) ?_
  intro z hz
  simp only [linearChart, OpenPartialHomeomorph.trans_target,
    Homeomorph.toOpenPartialHomeomorph_target, Set.univ_inter, Set.mem_preimage] at hz
  exact ⟨L.symm z, hz, by simp⟩

variable [FiniteDimensional ℂ E]
/-- The compatible real smooth structure of the original complex manifold. -/
local instance chartFrameRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := compatibleRealIsManifold
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- Holomorphic pullback of the actual metric weight in one genuine frame.
Only local smoothness of the weight is used. -/
theorem chartFrame_ddC_pullback
    (h : Metric (E := E) (F := F) (V := V))
    (qE : E ≃L[ℂ] Model (Module.finrank ℂ E)) (qF : F ≃L[ℂ] ℂ) (x : M)
    {n : ℕ} {U : Set (Model n)} (hU : IsOpen U) (a : Model n → M)
    (ha : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, E) ∞ a U)
    (hmap : MapsTo a U ((linearChart qE x).source ∩ (trivializationAt F V x).baseSet))
    {z : Model n} (hz : z ∈ U) :
    ddC (fun y => -Real.log
      (h.inner (a y) (chartFrame qF x (a y)) (chartFrame qF x (a y)))) z =
      (ddC (chartWeight h qE qF x) (nativeChart qE x (a z))).compContinuousLinearMap
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E))
          (nativeChart qE x) (a z)).comp (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, E) a z)) := by
  let e := linearChart qE x
  let W := e.target ∩ e.symm ⁻¹' (trivializationAt F V x).baseSet
  let G : Model n → Model (Module.finrank ℂ E) := e ∘ a
  have hW : IsOpen W := e.isOpen_inter_preimage_symm (trivializationAt F V x).open_baseSet
  have hG : ContDiffOn ℂ ∞ G U := contMDiffOn_iff_contDiffOn.mp
    ((linearChart_complex qE x).comp ha fun y hy => (hmap hy).1)
  have hGW : MapsTo G U W := by
    intro y hy
    refine ⟨e.map_source (hmap hy).1, ?_⟩
    change e.symm (e (a y)) ∈ (trivializationAt F V x).baseSet
    rw [e.left_inv (hmap hy).1]
    exact (hmap hy).2
  have hφ : ContDiffOn ℝ ∞ (chartWeight h qE qF x) W :=
    contDiffOn_comp_symm_of_standardChart (isStandardChartFor_linearChart qE x)
      (frameLogWeight_contMDiffOn h qF x)
  have heq : (fun y => -Real.log
      (h.inner (a y) (chartFrame qF x (a y)) (chartFrame qF x (a y)))) =ᶠ[𝓝 z]
      (chartWeight h qE qF x) ∘ G := by
    filter_upwards [hU.mem_nhds hz] with y hy
    change _ = -Real.log
      (h.inner (e.symm (e (a y))) (chartFrame qF x (e.symm (e (a y))))
        (chartFrame qF x (e.symm (e (a y)))))
    rw [e.left_inv (hmap hy).1]
  have hd := (ddC_congr heq).trans (ddC_pullback hU hW hG hGW hφ hz)
  have har := (contMDiffOn_restrict_scalars ha).contMDiffAt (hU.mem_nhds hz)
  have her := ((isStandardChartFor_linearChart qE x).1).contMDiffAt
    (e.open_source.mem_nhds (hmap hz).1)
  have hder : fderiv ℝ G z =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e (a z)).comp
        (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, E) a z) := by
    have hc := mfderiv_comp z (her.mdifferentiableAt (by simp))
      (har.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hc
    exact hc
  rw [hder] at hd
  exact hd

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The raw curvature already obeys the full arbitrary dependent-frame law;
no smoothness, closedness or curvature equation is assumed as input. -/
theorem rawCurvature_frameLaw
    (h : Metric (E := E) (F := F) (V := V)) (hh : Hermitian h)
    (qE : E ≃L[ℂ] Model (Module.finrank ℂ E)) (qF : F ≃L[ℂ] ℂ)
    {n : ℕ} {U : Set (Model n)} (hU : IsOpen U) (a : Model n → M)
    (ha : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, E) ∞ a U) (s : ∀ z, V (a z))
    (hs : ContMDiffOn 𝓘(ℂ, Model n) ((𝓘(ℂ, E)).prod 𝓘(ℂ, F)) ∞
      (fun z => TotalSpace.mk' F (a z) (s z)) U)
    (hsn : ∀ z ∈ U, s z ≠ 0) {z : Model n} (hz : z ∈ U) :
    (rawCurvature h qE qF (a z)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, E) a z) =
        ddC (fun y => -Real.log (h.inner (a y) (s y) (s y))) z := by
  let x := a z
  let e := linearChart qE x
  let b := trivializationAt F V x
  let D := U ∩ a ⁻¹' (e.source ∩ b.baseSet)
  have hD : IsOpen D := ha.continuousOn.isOpen_inter_preimage hU
    (e.open_source.inter b.open_baseSet)
  have hzD : z ∈ D := ⟨hz, mem_linearChart_source qE x, mem_baseSet_trivializationAt F V x⟩
  have ham : MapsTo a D (e.source ∩ b.baseSet) := fun _ hy => hy.2
  have hsD := hs.mono (inter_subset_left : D ⊆ U)
  have haD := ha.mono (inter_subset_left : D ⊆ U)
  have ht := (chartFrame_contMDiffOn (V := V) qF x).comp haD
    (fun y hy => (ham hy).2)
  have hchange := pulledFrames_ddC_eq hD h hh qF b a haD
    (fun y hy => (ham hy).2) s (fun y => chartFrame qF x (a y)) hsD ht
    (fun y hy => hsn y hy.1) (fun y hy => chartFrame_ne_zero qF x (a y) (ham hy).2) hzD
  have hpb := chartFrame_ddC_pullback h qE qF x hD a haD ham hzD
  rw [hpb] at hchange
  have hcomp : (rawCurvature h qE qF (a z)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, E) a z) =
      (ddC (chartWeight h qE qF x) (nativeChart qE x (a z))).compContinuousLinearMap
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E))
          (nativeChart qE x) (a z)).comp (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, E) a z)) := by
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  exact hcomp.trans hchange
end HermitianCurvatureCandidates
