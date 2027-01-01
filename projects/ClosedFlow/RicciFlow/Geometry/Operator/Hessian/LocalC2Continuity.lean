/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.LocalC2Chart
import DifferentialGeometry.Geometry.Metric.Family.Stationary
import DifferentialGeometry.Geometry.Metric.Family.TensorNorm
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartGramRegularity

/-! # Continuity of the Hessian of a `C²` function

The pinned continuity results for `hessTensorAt` need smooth functions. Using the chart
independence of `LocalC2Chart`, the Hessian of a `C²` function is a continuous tensor section,
its squared norm is continuous, and for a function that is `C²` on an open set the Hessian norm
is continuous there.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.HessianLocal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The chart Hessian components of a `C²` function are continuous on the good set of a chart. -/
theorem continuousOn_chartHessianTensor (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun x => chartHessianTensor g α f i j x)
      (chartLeviCivitaGoodSet (I := I) α) := by
  set S : Set E := interior (extChartAt I α).target
  have hs : ContDiffOn ℝ 2 (scalarOnE (I := I) α f) S :=
    (scalarOnE_contDiffOn_of_contMDiffOn (U := univ) α hf.contMDiffOn).mono
      fun y hy => ⟨interior_subset hy, mem_univ _⟩
  have hfd : ContDiffOn ℝ 1 (fun y => fderiv ℝ (scalarOnE (I := I) α f) y) S :=
    hs.fderiv_of_isOpen isOpen_interior (by norm_num)
  have hp1 (k : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ 1 (partialDeriv k (scalarOnE (I := I) α f)) S :=
    hfd.clm_apply contDiffOn_const
  have hp2 : ContinuousOn (partialDeriv i (partialDeriv j (scalarOnE (I := I) α f))) S :=
    ((hp1 j).continuousOn_fderiv_of_isOpen isOpen_interior le_rfl).clm_apply continuousOn_const
  have hE : ContinuousOn (fun y => partialDeriv i (partialDeriv j (scalarOnE (I := I) α f)) y -
      ∑ k : Fin (Module.finrank ℝ E),
        chartChristoffel g α i j k y * partialDeriv k (scalarOnE (I := I) α f) y) S :=
    hp2.sub (continuousOn_finsetSum _ fun k _ =>
      (chartChristoffel_contDiffOn_interior g α i j k).continuousOn.mul (hp1 k).continuousOn)
  refine (hE.comp ((continuousOn_extChartAt (I := I) α).mono
    fun _ hx => chartLeviCivitaGoodSet_mem_extChartAt_source hx)
    fun _ hx => chartLeviCivitaGoodSet_extChartAt_mem_interior hx).congr ?_
  intro x _
  simp only [chartHessianTensor_def, chartIteratedPartialDeriv_def, Function.comp_apply]

/-- The Hessian of a `C²` function is a continuous tensor section (as a constant family). -/
theorem hessTensorAt_family_continuousOn_of_contMDiff [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (K : Set ℝ) :
    tensor0SFamilyContinuousOnSet 2 K (fun _ x => hessTensorAt g f x) := by
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp
    (N := fun α => chartLeviCivitaGoodSet (I := I) α)
    (hN := fun α => (chartLeviCivitaGoodSet_isOpen (I := I) α).mem_nhds
      (self_mem_chartLeviCivitaGoodSet (I := I) (α := α)))
  intro α idx
  have hincl : ContinuousOn (fun q : {t : ℝ // t ∈ K} × M => q.2)
      {q : {t : ℝ // t ∈ K} × M | q.2 ∈ chartLeviCivitaGoodSet (I := I) α} :=
    continuous_snd.continuousOn
  refine ((continuousOn_chartHessianTensor g hf α (idx 0) (idx 1)).comp hincl
    fun q hq => hq).congr ?_
  intro q hq
  have hslots : (fun k => chartBasisVecFiber (I := I) α (idx k) q.2) =
      vec2 (chartBasisVecFiber (I := I) α (idx 0) q.2)
        (chartBasisVecFiber (I := I) α (idx 1) q.2) := by
    funext k
    fin_cases k <;> rfl
  simp only [Function.comp_apply]
  rw [hslots, hessTensorAt_apply, hessFun_chartBasisVecFiber_of_contMDiffOn g isOpen_univ
    hf.contMDiffOn (mem_univ _) (chartLeviCivitaGoodSet_mem_chartAt_source hq)]

/-- Continuity of the squared norm of a continuous tensor section. -/
theorem continuous_normSq_of_family {s : ℕ} (g : SmoothRiemannianMetric I M) {K : Set ℝ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ K)
    (hg : tensor0SFamilyContinuousOnSet 2 K (fun _ x => metricTensorField g x))
    (A : (x : M) → Tensor0SSpace s I x)
    (hA : tensor0SFamilyContinuousOnSet s K (fun _ x => A x)) :
    Continuous (fun x => normSq0S g x s (A x)) := by
  have hc := continuous_normSq0S_family (fun _ => g) (fun _ x => A x) hg hA
  have hp : Continuous (fun x : M => ((⟨t₀, ht₀⟩ : {t : ℝ // t ∈ K}), x)) :=
    continuous_const.prodMk continuous_id
  exact hc.comp hp

/-- The squared Hessian norm of a `C²` function is continuous. -/
theorem continuous_normSq_hessTensorAt [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    Continuous (fun x => normSq0S g x 2 (hessTensorAt g f x)) := by
  have hg : tensor0SFamilyContinuousOnSet 2 (Icc (0 : ℝ) 0)
      (fun _ x => metricTensorField g x) :=
    (metricFamilySmoothOn_stationary g (RealTimeInterval.closed 0 0 le_rfl)).metricTensor_cont
  exact continuous_normSq_of_family g (⟨le_rfl, le_rfl⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 0) hg
    (fun x => hessTensorAt g f x) (hessTensorAt_family_continuousOn_of_contMDiff g hf _)

/-- A function `C²` on an open set agrees near any of its points with a globally `C²`
function. -/
theorem exists_contMDiff_two_eventuallyEq {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ) 2 f U) {x₀ : M} (hx₀ : x₀ ∈ U) [T2Space M] :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ) 2 F ∧ F =ᶠ[𝓝 x₀] f := by
  obtain ⟨χ, -, hχ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp (hU.mem_nhds hx₀)
  refine ⟨fun y => χ y * f y, ?_, ?_⟩
  · have hχ2 : ContMDiff I 𝓘(ℝ) 2 (fun y => (χ : M → ℝ) y) := χ.contMDiff.of_le (by simp)
    have hU_part : ContMDiffOn I 𝓘(ℝ) 2 (fun y => χ y * f y) U := hχ2.contMDiffOn.mul hf
    have hcompl : ContMDiffOn I 𝓘(ℝ) 2 (fun y => χ y * f y) (tsupport χ)ᶜ := by
      apply (contMDiffOn_const (c := (0 : ℝ))).congr
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    refine contMDiff_of_contMDiffOn_union_of_isOpen hU_part hcompl ?_
      hU (isOpen_compl_iff.mpr (isClosed_tsupport χ))
    rw [Set.eq_univ_iff_forall]
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact Or.inl (hχ hy)
    · exact Or.inr hy
  · filter_upwards [χ.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_mul]

/-- `hessTensorAt` only depends on the germ. -/
theorem hessTensorAt_congr_germ (g : SmoothRiemannianMetric I M) {u u' : M → ℝ} {x : M}
    (h : u =ᶠ[𝓝 x] u') : hessTensorAt g u x = hessTensorAt g u' x := by
  unfold hessTensorAt
  rw [hessFun_congr g h]

/-- **The Hessian norm of a function that is `C²` on an open set is continuous there.** -/
theorem continuousOn_sqrt_normSq_hessTensorAt [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ) 2 f U) :
    ContinuousOn (fun x => Real.sqrt (normSq0S g x 2 (hessTensorAt g f x))) U := by
  intro x₀ hx₀
  obtain ⟨F, hF, hFf⟩ := exists_contMDiff_two_eventuallyEq hU hf hx₀
  have hc : ContinuousAt (fun x => Real.sqrt (normSq0S g x 2 (hessTensorAt g F x))) x₀ :=
    (continuous_normSq_hessTensorAt g hF).sqrt.continuousAt
  refine (hc.congr ?_).continuousWithinAt
  filter_upwards [hFf.eventuallyEq_nhds] with x hx
  rw [hessTensorAt_congr_germ g hx]

end RicciFlow.Geometry.HessianLocal
