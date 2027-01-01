/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowHeatEvolution
import RicciFlow.VolumeDichotomy.ClosedRegularKernelPointTests
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelZeroDim

/-! # Concentrating the earlier compact tests in the actual two-point heat integral -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf

/-- For each earlier regular chart point, smooth compact unit-mass densities against
its slice volume recover the actual two-point kernel uniformly on every compact family
of later poles. The same sequence works for every such family. -/
theorem closedRegularChart_ordinary_kernel_limit_of_compact_tests {I : Set ℝ}
    (F : MetricFlow.{u} I) (hI : I.OrdConnected) (past : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (A : F.RegularChart) (s : A.times) (hs : (s : ℝ) ∈ interior A.times)
    (W : Opens A.Carrier) (p : W) :
    let μ := ClosedNoncollapsedLimitPresentation.regularChartOpenVolume A s W
    let Z (y : W) := A.toSpaceTime (y.val,s)
    let X := {z : F.SpaceTime // (s : ℝ) < z.time}
    ∃ (C : Set W) (φ : ℕ → W → ℝ), IsCompact C ∧
      (∀ i, ContMDiff (𝓡 A.dim) 𝓘(ℝ) ∞ (φ i) ∧ 0 ≤ φ i ∧ tsupport (φ i) ⊆ C ∧
        (∫ y, φ i y ∂μ) = 1) ∧
      (∀ U ∈ 𝓝 p, ∀ᶠ i in atTop, tsupport (φ i) ⊆ U) ∧
      ∀ S : Set X, IsCompact S → TendstoUniformlyOn (fun i (z : X) =>
        ∫ y in tsupport (φ i), F.regularPartHeatKernel z.val (Z y) * φ i y ∂μ)
        (fun z : X => F.regularPartHeatKernel z.val (Z p)) atTop S := by
  intro μ Z X
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 A.dim) W.isOpen)
  let : SecondCountableTopology W :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin A.dim)) W
  let g := (A.metric s).restrictOpen W
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  obtain ⟨C,φ,hC,tests,shrink,_⟩ :=
    closedRegularChart_exists_concentrating_compact_tests (d := A.dim) μ p
  refine ⟨C,φ,hC,tests,shrink,?_⟩
  let K (v : X × W) := F.regularPartHeatKernel v.1.val (Z v.2)
  have hz : Continuous Z := A.isOpenEmbedding_toSpaceTime.continuous.comp
    (continuous_subtype_val.prodMk continuous_const)
  have hK : Continuous K := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨z,y⟩
    have hd : F.HasLocalDimension (Z y) A.dim := ⟨A,rfl,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs),⟨(y.val,s),rfl⟩⟩
    have h : Continuous (fun q : X × W => (q.1.val,Z q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (hz.comp continuous_snd)
    by_cases zer : A.dim = 0
    · exact (continuousAt_regularPartHeatKernel_of_dim_eq_zero hI past (zer ▸ hd)
        z.property).comp (f := fun q : X × W => (q.1.val,Z q.2)) (x := (z,y)) h.continuousAt
    · exact (continuousAt_regularPartHeatKernel hI past (Nat.pos_of_ne_zero zer) hd
        z.property).comp (f := fun q : X × W => (q.1.val,Z q.2)) (x := (z,y)) h.continuousAt
  have supp i : HasCompactSupport (φ i) := hC.of_isClosed_subset (isClosed_tsupport _)
    (tests i).2.2.1
  intro S hS
  have limit := closedRegularChart_uniform_approximation_by_compact_tests μ p φ
    (fun i => (tests i).1.continuous) supp (fun i => (tests i).2.1) (fun i => (tests i).2.2.2)
    shrink K hK hS
  have eq (i : ℕ) (z : X) :
      (∫ y in tsupport (φ i), F.regularPartHeatKernel z.val (Z y) * φ i y ∂μ) =
        ∫ y, φ i y * K (z,y) ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy,mul_zero])]
    exact integral_congr_ae (.of_forall fun y => mul_comm _ _)
  simp_rw [eq]
  exact limit

end RicciFlow.VolumeDichotomy
