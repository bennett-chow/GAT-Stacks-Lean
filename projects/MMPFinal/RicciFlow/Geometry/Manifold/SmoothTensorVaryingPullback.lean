/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothTensorCanonicalFrame
import RicciFlow.Geometry.Manifold.SmoothTensorFrameIndependence
import RicciFlow.Geometry.Manifold.SmoothTensorLocalPullbackTopology
import RicciFlow.Geometry.Manifold.SmoothManifoldMapCoordinates
import RicciFlow.Analysis.Calculus.SmoothProductJetContinuity
import RicciFlow.Analysis.Calculus.SmoothVaryingCompositionContinuity

/-!
# Joint smooth-topology continuity of actual covariant two-tensor pullback

Both the smooth map and the tensor field vary. The proof uses the actual
coordinate derivative in both ordered tensor slots, without symmetry,
positivity, compactness, or local invertibility hypotheses.
-/

noncomputable section
open Bundle Set Topology Filter ChartedSpace IsManifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

namespace SmoothTensorTopology

variable {E M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)

omit [T2Space M] in
private theorem chartBasis_eq_derivative (a : M) {z : E}
    (hz : z ∈ (chartAt E a).target) (i : Fin (Module.finrank ℝ E)) :
    chartBasisVecFiber (I := 𝓘(ℝ, E)) a i ((chartAt E a).symm z) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E a).symm z (chartModelBasis E i) := by
  rw [chartBasisVecFiber, TangentBundle.symmL_trivializationAt
    ((chartAt E a).map_target hz)]
  simp only [mfld_simps, mfderivWithin_univ]
  rw [(chartAt E a).right_inv hz]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [T2Space N] in
private theorem derivative_chart_coordinates
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯) (a : M) (b : N) {z : E}
    (hz : z ∈ (chartAt E a).target)
    (hb : π₀ ((chartAt E a).symm z) ∈ (chartAt E b).source) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π₀ ((chartAt E a).symm z) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E a).symm z =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E b).symm
          ((chartAt E b) (π₀ ((chartAt E a).symm z))) ∘L
        fderiv ℝ ((chartAt E b) ∘ π₀ ∘ (chartAt E a).symm) z := by
  let c := chartAt E a
  let d := chartAt E b
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm z :=
    (contMDiffOn_symm_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) a)).contMDiffAt
        (c.open_target.mem_nhds hz)
  have hd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ d (π₀ (c.symm z)) :=
    (contMDiffOn_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) b)).contMDiffAt
        (d.open_source.mem_nhds hb)
  have hπ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀ (c.symm z) := π₀.contMDiff.contMDiffAt
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) z
    (hd.mdifferentiableAt (by simp)) ((hπ.comp z hc).mdifferentiableAt (by simp))
  rw [mfderiv_comp z (hπ.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))] at hcomp
  rw [mfderiv_eq_fderiv] at hcomp
  change fderiv ℝ (d ∘ π₀ ∘ c.symm) z =
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) d (π₀ (c.symm z)) ∘L
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π₀ (c.symm z) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z) at hcomp
  change _ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) d.symm (d (π₀ (c.symm z))) ∘L
    fderiv ℝ (d ∘ π₀ ∘ c.symm) z
  erw [hcomp, ← ContinuousLinearMap.comp_assoc]
  have hinv := (contMDiffOn_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) b)).mdifferentiableOn (by simp)
  have he : d.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨hinv, (contMDiffOn_symm_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) b)).mdifferentiableOn (by simp)⟩
  erw [he.symm_comp_deriv hb, ContinuousLinearMap.id_comp]

omit [T2Space M] [T2Space N] in
private theorem push_chartBasis
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯) (a : M) (b : N) {z : E}
    (hz : z ∈ (chartAt E a).target)
    (hb : π₀ ((chartAt E a).symm z) ∈ (chartAt E b).source)
    (i : Fin (Module.finrank ℝ E)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π₀ ((chartAt E a).symm z)
        (chartBasisVecFiber (I := 𝓘(ℝ, E)) a i ((chartAt E a).symm z)) =
      ∑ k, (chartModelBasis E).repr
        (fderiv ℝ ((chartAt E b) ∘ π₀ ∘ (chartAt E a).symm) z
          (chartModelBasis E i)) k •
        chartBasisVecFiber (I := 𝓘(ℝ, E)) b k (π₀ ((chartAt E a).symm z)) := by
  rw [chartBasis_eq_derivative a hz]
  have h := congrArg (fun L => L (chartModelBasis E i))
    (derivative_chart_coordinates π₀ a b hz hb)
  change _ = _ at h
  erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h
  erw [h]
  have hv (k) : chartBasisVecFiber (I := 𝓘(ℝ, E)) b k
      (π₀ ((chartAt E a).symm z)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E b).symm
        ((chartAt E b) (π₀ ((chartAt E a).symm z))) (chartModelBasis E k) := by
    rw [chartBasisVecFiber, TangentBundle.symmL_trivializationAt hb]
    simp only [mfld_simps, mfderivWithin_univ]
    rfl
  simp_rw [hv]
  let T : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E b).symm
    ((chartAt E b) (π₀ ((chartAt E a).symm z)))
  let v := fderiv ℝ ((chartAt E b) ∘ π₀ ∘ (chartAt E a).symm) z (chartModelBasis E i)
  change T v = ∑ k, (chartModelBasis E).repr v k • T (chartModelBasis E k)
  simp_rw [← map_smul]
  rw [← map_sum, Module.Basis.sum_repr]

omit [T2Space N] in
/-- The actual finite coordinate formula has one derivative matrix in each ordered slot. -/
theorem component_localPullback_canonical
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N))
    (a : M) (b : N) {z : E} (hz : z ∈ (chartAt E a).target)
    (hb : π₀ ((chartAt E a).symm z) ∈ (chartAt E b).source)
    (σ : Fin 2 → Fin (Module.finrank ℝ E)) :
    component (canonicalChartFrame a) (coordinateIndexEquiv σ)
        (localPullbackLM π₀ A) ((chartAt E a).symm z) =
      ∑ k, ∑ l,
        component (canonicalChartFrame b) (coordinateIndexEquiv ![k, l])
            A (π₀ ((chartAt E a).symm z)) *
          ((chartModelBasis E).repr
            (fderiv ℝ ((chartAt E b) ∘ π₀ ∘ (chartAt E a).symm) z
              (chartModelBasis E (σ 0))) k) *
          ((chartModelBasis E).repr
            (fderiv ℝ ((chartAt E b) ∘ π₀ ∘ (chartAt E a).symm) z
              (chartModelBasis E (σ 1))) l) := by
  classical
  rw [component_canonicalChartFrame a ((chartAt E a).map_target hz),
    localPullbackLM_apply_slots]
  have hv : (fun j => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π₀ ((chartAt E a).symm z)
      (chartBasisVecFiber (I := 𝓘(ℝ, E)) a (σ j) ((chartAt E a).symm z))) =
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π₀ ((chartAt E a).symm z)
          (chartBasisVecFiber (I := 𝓘(ℝ, E)) a (σ 0) ((chartAt E a).symm z)),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π₀ ((chartAt E a).symm z)
          (chartBasisVecFiber (I := 𝓘(ℝ, E)) a (σ 1) ((chartAt E a).symm z))] := by
    ext j
    fin_cases j <;> rfl
  rw [hv, ← Tensor0SSpace.toBilinear_apply]
  rw [push_chartBasis π₀ a b hz hb, push_chartBasis π₀ a b hz hb]
  simp only [map_sum, sum_apply, map_smul,
    smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [component_canonicalChartFrame b hb, Tensor0SSpace.toBilinear_apply]
  have hslots : (fun j => chartBasisVecFiber (I := 𝓘(ℝ, E)) b (![k, l] j)
      (π₀ ((chartAt E a).symm z))) =
      ![chartBasisVecFiber (I := 𝓘(ℝ, E)) b k (π₀ ((chartAt E a).symm z)),
        chartBasisVecFiber (I := 𝓘(ℝ, E)) b l (π₀ ((chartAt E a).symm z))] := by
    ext j
    fin_cases j <;> rfl
  rw [hslots]
  ring

private def derivativeEntry (k i : Fin (Module.finrank ℝ E)) : (E →L[ℝ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun D => (chartModelBasis E).repr (D (chartModelBasis E i)) k
      map_add' := fun D₁ D₂ => by simp
      map_smul' := fun c D => by simp }

variable {P : Type*} [TopologicalSpace P]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] in
private theorem coordinates_contDiffAt
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (a : SmoothMapTopology.Chart E M) (b : SmoothMapTopology.Chart E N) {z : E}
    (hz : z ∈ a.val.target) (hb : π₀ (a.val.symm z) ∈ b.val.source) :
    ContDiffAt ℝ ∞ (b.val ∘ π₀ ∘ a.val.symm) z := by
  let U := a.val.target ∩ (π₀ ∘ a.val.symm) ⁻¹' b.val.source
  have hU : IsOpen U :=
    (π₀.contMDiff.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas a.property)).continuousOn.isOpen_inter_preimage
        a.val.open_target b.val.open_source
  exact (SmoothManifoldMapTopology.contDiffOn_coordinates a b π₀).contDiffAt
    (hU.mem_nhds ⟨hz, hb⟩)

omit [T2Space M] in
private theorem continuousOn_varying_componentJet
    (π₀ : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N))
    (hπ : Continuous[_, SmoothManifoldMapTopology.topology] π₀) (hA : Continuous A)
    (a : SmoothMapTopology.Chart E M) (b : ChartFrame E N) (i) (n : ℕ) :
    ContinuousOn (fun q : P × E => iteratedFDeriv ℝ n
      (component b i (A q.1) ∘ π₀ q.1 ∘ a.val.symm) q.2)
      (SmoothManifoldMapTopology.coordinateDomain a b.chart π₀) := by
  let D := SmoothManifoldMapTopology.coordinateDomain a b.chart π₀
  have hin (j : ℕ) : Continuous (fun q : D =>
      ftaylorSeries ℝ (b.chart.val ∘ π₀ q.val.1 ∘ a.val.symm) q.val.2 j) :=
    continuousOn_iff_continuous_domRestrict.mp
      (SmoothManifoldMapTopology.continuousOn_coordinateJet π₀ hπ a b.chart j)
  have hvalue : Continuous (fun q : D => b.chart.val (π₀ q.val.1 (a.val.symm q.val.2))) := by
    simpa only [ftaylorSeries, iteratedFDeriv_zero_apply, Function.comp_def] using
      (continuous_eval_const (0 : Fin 0 → E)).comp (hin 0)
  let v : D → P × b.chart.val.target := fun q =>
    (q.val.1, ⟨b.chart.val (π₀ q.val.1 (a.val.symm q.val.2)),
      b.chart.val.map_source q.property.2⟩)
  have hv : Continuous v := continuous_subtype_val.fst.prodMk (hvalue.subtype_mk _)
  have hout (j : ℕ) : Continuous (fun q : D =>
      ftaylorSeries ℝ (component b i (A q.val.1) ∘ b.chart.val.symm)
        (b.chart.val (π₀ q.val.1 (a.val.symm q.val.2))) j) := by
    have hc := ((continuous_iff_joint_componentJet A).mp hA b i j).comp hv
    apply hc.congr
    intro q
    exact iteratedFDerivWithin_of_isOpen j b.chart.val.open_target (v q).2.property
  rw [continuousOn_iff_continuous_domRestrict]
  apply (FormalMultilinearSeries.continuous_taylorComp _ _ hin hout n).congr
  intro q
  have hcomp := iteratedFDeriv_comp
    (f := b.chart.val ∘ π₀ q.val.1 ∘ a.val.symm)
    (g := component b i (A q.val.1) ∘ b.chart.val.symm)
    ((contDiffOn_component b i (A q.val.1)).contDiffAt
      (b.chart.val.open_target.mem_nhds (b.chart.val.map_source q.property.2)))
    (coordinates_contDiffAt (π₀ q.val.1) a b.chart q.property.1 q.property.2)
    (i := n) (by simp)
  have hg : ((component b i (A q.val.1) ∘ b.chart.val.symm) ∘
      (b.chart.val ∘ π₀ q.val.1 ∘ a.val.symm)) =ᶠ[𝓝 q.val.2]
      (component b i (A q.val.1) ∘ π₀ q.val.1 ∘ a.val.symm) := by
    have hc := (π₀ q.val.1).contMDiff.continuous.continuousAt.comp
      (a.val.continuousAt_symm q.property.1)
    filter_upwards [hc.preimage_mem_nhds (b.chart.val.open_source.mem_nhds q.property.2)]
      with z hz
    exact congrArg (component b i (A q.val.1)) (b.chart.val.left_inv hz)
  exact hcomp.symm.trans ((hg.iteratedFDeriv ℝ n).eq_of_nhds)

omit [T2Space M] in
private theorem continuousOn_derivativeEntryJet
    (π₀ : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : Continuous[_, SmoothManifoldMapTopology.topology] π₀)
    (a : SmoothMapTopology.Chart E M) (b : SmoothMapTopology.Chart E N)
    (k i : Fin (Module.finrank ℝ E)) (n : ℕ) :
    ContinuousOn (fun q : P × E => iteratedFDeriv ℝ n
      (derivativeEntry k i ∘ fderiv ℝ (b.val ∘ π₀ q.1 ∘ a.val.symm)) q.2)
      (SmoothManifoldMapTopology.coordinateDomain a b π₀) := by
  let D := SmoothManifoldMapTopology.coordinateDomain a b π₀
  have hin (j : ℕ) : Continuous (fun q : D =>
      iteratedFDeriv ℝ j (b.val ∘ π₀ q.val.1 ∘ a.val.symm) q.val.2) :=
    continuousOn_iff_continuous_domRestrict.mp
      (SmoothManifoldMapTopology.continuousOn_coordinateJet π₀ hπ a b j)
  have hder : Continuous (fun q : D =>
      iteratedFDeriv ℝ n (fderiv ℝ (b.val ∘ π₀ q.val.1 ∘ a.val.symm)) q.val.2) := by
    have h := (continuousMultilinearCurryRightEquiv' ℝ n E E).continuous.comp (hin (n + 1))
    apply h.congr
    intro q
    change (continuousMultilinearCurryRightEquiv' ℝ n E E)
      (iteratedFDeriv ℝ (n + 1) (b.val ∘ π₀ q.val.1 ∘ a.val.symm) q.val.2) = _
    rw [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ n E E).apply_symm_apply _
  rw [continuousOn_iff_continuous_domRestrict]
  have h := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin n => E) (E →L[ℝ] E) ℝ (derivativeEntry (E := E) k i)).continuous.comp hder
  apply h.congr
  intro q
  exact ((derivativeEntry (E := E) k i).iteratedFDeriv_comp_left
    ((coordinates_contDiffAt (π₀ q.val.1) a b q.property.1 q.property.2).fderiv_right (m := ∞)
      (by simp)) (by simp)).symm

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [T2Space N] in
private theorem component_comp_contDiffAt
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N))
    (a : SmoothMapTopology.Chart E M) (b : ChartFrame E N) (i) {z : E}
    (hz : z ∈ a.val.target) (hb : π₀ (a.val.symm z) ∈ b.chart.val.source) :
    ContDiffAt ℝ ∞ (component b i A ∘ π₀ ∘ a.val.symm) z := by
  have hA := b.isFrame.contMDiffOn_coeff_of_subset b.chart.val.open_source
    Subset.rfl (fun x => A x) A.contMDiff.contMDiffOn i
  exact ((hA.contMDiffAt (b.chart.val.open_source.mem_nhds hb)).comp z
    (π₀.contMDiff.contMDiffAt.comp z
      ((contMDiffOn_symm_of_mem_maximalAtlas a.property).contMDiffAt
        (a.val.open_target.mem_nhds hz)))).contDiffAt

private theorem continuousOn_pullback_componentJet
    (π₀ : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N))
    (hπ : Continuous[_, SmoothManifoldMapTopology.topology] π₀) (hA : Continuous A)
    (a : M) (b : N) (σ : Fin 2 → Fin (Module.finrank ℝ E)) (n : ℕ) :
    ContinuousOn (fun q : P × E => iteratedFDeriv ℝ n
      (component (canonicalChartFrame a) (coordinateIndexEquiv σ)
        (localPullbackLM (π₀ q.1) (A q.1)) ∘ (chartAt E a).symm) q.2)
      (SmoothManifoldMapTopology.coordinateDomain
        (canonicalChartFrame a).chart (canonicalChartFrame b).chart π₀) := by
  classical
  let c := (canonicalChartFrame (E := E) a).chart
  let d := (canonicalChartFrame (E := E) b).chart
  let D := SmoothManifoldMapTopology.coordinateDomain c d π₀
  let F (k l : Fin (Module.finrank ℝ E)) (p : P) :=
    component (canonicalChartFrame b) (coordinateIndexEquiv ![k, l])
      (A p) ∘ π₀ p ∘ c.val.symm
  let G (k i : Fin (Module.finrank ℝ E)) (p : P) :=
    derivativeEntry k i ∘ fderiv ℝ (d.val ∘ π₀ p ∘ c.val.symm)
  have hF (k l) (q : P × E) (hq : q ∈ D) : ContDiffAt ℝ ∞ (F k l q.1) q.2 :=
    component_comp_contDiffAt (π₀ q.1) (A q.1) c (canonicalChartFrame b) _ hq.1 hq.2
  have hFj (k l j) : ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (F k l q.1) q.2) D :=
    continuousOn_varying_componentJet π₀ A hπ hA c (canonicalChartFrame b) _ j
  have hG (k i) (q : P × E) (hq : q ∈ D) : ContDiffAt ℝ ∞ (G k i q.1) q.2 :=
    (derivativeEntry k i).contDiff.contDiffAt.comp q.2
      ((coordinates_contDiffAt (π₀ q.1) c d hq.1 hq.2).fderiv_right (m := ∞) (by simp))
  have hGj (k i j) : ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (G k i q.1) q.2) D :=
    continuousOn_derivativeEntryJet π₀ hπ c d k i j
  let H (k l : Fin (Module.finrank ℝ E)) (p : P) (z : E) :=
    F k l p z * G k (σ 0) p z * G l (σ 1) p z
  have hH (k l) (q : P × E) (hq : q ∈ D) : ContDiffAt ℝ ∞ (H k l q.1) q.2 :=
    ((hF k l q hq).mul (hG k (σ 0) q hq)).mul (hG l (σ 1) q hq)
  have hHj (k l j) : ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (H k l q.1) q.2) D :=
    continuousOn_iteratedFDeriv_mul
      (f := fun p z => F k l p z * G k (σ 0) p z) (g := G l (σ 1))
      (fun q hq => (hF k l q hq).mul (hG k (σ 0) q hq)) (hG l (σ 1))
      (continuousOn_iteratedFDeriv_mul (f := F k l) (g := G k (σ 0))
        (hF k l) (hG k (σ 0)) (hFj k l) (hGj k (σ 0)))
      (hGj l (σ 1)) j
  have hinner (k j) : ContinuousOn (fun q : P × E =>
      iteratedFDeriv ℝ j (fun z => ∑ l, H k l q.1 z) q.2) D :=
    continuousOn_iteratedFDeriv_finsetSum (f := fun l p z => H k l p z) Finset.univ
      (fun l _ => hH k l) (fun l _ => hHj k l) j
  have hsum : ContinuousOn (fun q : P × E =>
      iteratedFDeriv ℝ n (fun z => ∑ k, ∑ l, H k l q.1 z) q.2) D :=
    continuousOn_iteratedFDeriv_finsetSum (f := fun k p z => ∑ l, H k l p z) Finset.univ
      (fun k _ q hq => ContDiffAt.sum (fun l _ => hH k l q hq))
      (fun k _ => hinner k) n
  apply hsum.congr
  intro q hq
  have hc := (π₀ q.1).contMDiff.continuous.continuousAt.comp (c.val.continuousAt_symm hq.1)
  have heq : (fun z => ∑ k, ∑ l, H k l q.1 z) =ᶠ[𝓝 q.2]
      (component (canonicalChartFrame a) (coordinateIndexEquiv σ)
        (localPullbackLM (π₀ q.1) (A q.1)) ∘ (chartAt E a).symm) := by
    filter_upwards [c.val.open_target.mem_nhds hq.1,
      hc.preimage_mem_nhds (d.val.open_source.mem_nhds hq.2)] with z hz hb
    exact (component_localPullback_canonical (π₀ q.1) (A q.1) a b hz hb σ).symm
  exact (heq.iteratedFDeriv ℝ n).eq_of_nhds.symm

/-- Actual two-tensor pullback preserves arbitrary continuous families of both inputs. -/
theorem continuous_localPullback_of_continuous
    (π₀ : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N))
    (hπ : Continuous[_, SmoothManifoldMapTopology.topology] π₀) (hA : Continuous A) :
    Continuous (fun p => localPullbackLM (π₀ p) (A p)) := by
  have heval : Continuous (fun q : P × M => π₀ q.1 q.2) := by
    let := SmoothManifoldMapTopology.topology (E := E) (M := M) (F := E) (N := N)
    exact SmoothManifoldMapTopology.continuous_eval.comp
      ((hπ.comp continuous_fst).prodMk continuous_snd)
  apply (continuous_iff_joint_componentJet_of_cover _
    (Set.range (canonicalChartFrame (E := E) (M := M)))
    (fun x => ⟨canonicalChartFrame x, ⟨x, rfl⟩, mem_canonicalChartFrame_source x⟩)).mpr
  rintro _ ⟨a, rfl⟩ i n
  obtain ⟨σ, rfl⟩ := (coordinateIndexEquiv (E := E)).surjective i
  rw [continuous_iff_continuousAt]
  intro q
  let b := π₀ q.1 ((chartAt E a).symm q.2)
  let D := SmoothManifoldMapTopology.coordinateDomain
    (canonicalChartFrame a).chart (canonicalChartFrame b).chart π₀
  let S : Set (P × (chartAt E a).target) := {r | (r.1, (r.2 : E)) ∈ D}
  have hS : IsOpen S :=
    (SmoothManifoldMapTopology.isOpen_coordinateDomain _ _ π₀ heval).preimage
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hqS : q ∈ S := ⟨q.2.property, mem_chart_source E _⟩
  have hc := continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_pullback_componentJet π₀ A hπ hA a b σ n)
  have hr : Continuous (fun r : S => (⟨(r.val.1, (r.val.2 : E)), r.property⟩ : D)) :=
    (continuous_subtype_val.fst.prodMk
      (continuous_subtype_val.comp continuous_subtype_val.snd)).subtype_mk _
  have hg : ContinuousOn (fun r : P × (chartAt E a).target =>
      componentJet (canonicalChartFrame a) (coordinateIndexEquiv σ) n
        (localPullbackLM (π₀ r.1) (A r.1)) r.2) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply (hc.comp hr).congr
    intro r
    exact (iteratedFDerivWithin_of_isOpen n (chartAt E a).open_target r.val.2.property).symm
  exact hg.continuousAt (hS.mem_nhds hqS)

/-- Pullback is jointly continuous in the actual smooth-map and tensor-field topologies. -/
theorem continuous_localPullback_joint :
    let := SmoothManifoldMapTopology.topology (E := E) (M := M) (F := E) (N := N)
    Continuous (fun q : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯ ×
        Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N) => localPullbackLM q.1 q.2) := by
  let := SmoothManifoldMapTopology.topology (E := E) (M := M) (F := E) (N := N)
  exact continuous_localPullback_of_continuous Prod.fst Prod.snd continuous_fst continuous_snd

/-- Actual pullback preserves simultaneous convergence along every filter. -/
theorem tendsto_localPullback {ι : Type*} {l : Filter ι}
    {π₀ : ι → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯}
    {π₁ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯}
    {A : ι → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)}
    {A₁ : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)}
    (hπ : Tendsto π₀ l (@nhds _ SmoothManifoldMapTopology.topology π₁))
    (hA : Tendsto A l (𝓝 A₁)) :
    Tendsto (fun i => localPullbackLM (π₀ i) (A i)) l (𝓝 (localPullbackLM π₁ A₁)) := by
  let := SmoothManifoldMapTopology.topology (E := E) (M := M) (F := E) (N := N)
  have h := (continuous_localPullback_joint (E := E) (M := M) (N := N)).tendsto (π₁, A₁)
  have hh : Tendsto (fun i => (π₀ i, A i)) l (𝓝 (π₁, A₁)) := hπ.prodMk_nhds hA
  have hresult := h.comp hh
  dsimp only [Function.comp_def] at hresult
  exact hresult

end SmoothTensorTopology
