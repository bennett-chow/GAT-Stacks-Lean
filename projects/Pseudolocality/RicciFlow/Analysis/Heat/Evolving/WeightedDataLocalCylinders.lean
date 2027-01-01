/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.WeightedDataChartLimit
import RicciFlow.Topology.Manifold.CanonicalCompactTests

/-! # Actual mass cylinders around every original positive-time point -/
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Metric.Family
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Locally uniformly bounded averages of integrable nonnegative continuous
data have smooth heat cylinders at all positive times, including the final face.
The compact cutoff sequence is constructed internally. -/
theorem exists_weightedDataEvolution_local_cylinder
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (hforward : ∀ t ∈ Ioo s b, ∀ x y, HasDerivWithinAt (fun r => K x r y s)
      (laplacian (LeviCivita (g t)) (g t) (fun z => K z t y s) x) (Icc s b) t)
    (hg : LocallySmoothOn g (Icc a b)) (has : a ≤ s)
    (hpos : ∀ t ∈ Ioc s b, ∀ x y, 0 ≤ K x t y s)
    {F : M → ℝ} (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x)
    (hi : ∀ t ∈ Ioc s b, ∀ x,
      Integrable (fun y => K x t y s * F y) (riemannianVolumeMeasure I M (g s)))
    (hlocal : ∀ Q : Set M, IsCompact Q → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Ioc s b, ∀ x ∈ Q, compactDataEvolution g K s F t x ≤ C)
    (t : ℝ) (ht : t ∈ Ioc s b) (p : M) :
    ∃ d r : ℝ, s < d ∧ d < t ∧ 0 < r ∧
      ContDiffOn ℝ ∞ (Function.uncurry
        (parabolicEuclideanChartRepresentation I p (compactDataEvolution g K s F)))
        (Icc d b ×ˢ ball (toEuclidean (extChartAt I p p)) r) ∧
      ∀ q ∈ Icc d b, ∀ x ∈ ball (toEuclidean (extChartAt I p p)) r,
        cylinderOperator d b (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
          (fun t x => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
            g p i j (parabolicPoint t x)))
          (fun t x => ∑ i, parabolicChartDriftCoefficient g p i (parabolicPoint t x) •
            EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
          (parabolicEuclideanChartRepresentation I p (compactDataEvolution g K s F)) q x = 0 := by
  obtain ⟨f, hf, hmono, _, hlim⟩ :=
    RicciFlow.Topology.Manifold.exists_smooth_compact_unit_tests (I := I) (M := M)
  obtain ⟨d, hsd, hdt⟩ := exists_between ht.1
  obtain ⟨c, hsc, hcd⟩ := exists_between hsd
  let x₀ := toEuclidean (extChartAt I p p)
  let U := (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target
  have hU : IsOpen U := (isOpen_extChartAt_target p).preimage
    (toEuclidean (E := E)).symm.continuous
  have hx : x₀ ∈ U := by
    change (toEuclidean (E := E)).symm (toEuclidean (extChartAt I p p)) ∈ (extChartAt I p).target
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using mem_extChartAt_target p
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have hball : closedBall x₀ (R / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hR)).trans hRU
  let Ψ := fun z => (extChartAt I p).symm ((toEuclidean (E := E)).symm z)
  have hΨ : ContinuousOn Ψ (closedBall x₀ (R / 2)) :=
    (continuousOn_extChartAt_symm p).comp
      (toEuclidean (E := E)).symm.continuous.continuousOn hball
  obtain ⟨C, hC, hClocal⟩ := hlocal (Ψ '' closedBall x₀ (R / 2))
    ((isCompact_closedBall x₀ (R / 2)).image_of_continuousOn hΨ)
  have hh := weightedDataEvolution_chart_smooth_and_equation hK hforward
    (hg.mono (Icc_subset_Icc (has.trans hsc.le) le_rfl)) has hsc hcd (hdt.trans_le ht.2)
    hpos hF hF0 hi f (fun n => (hf n).1.continuous) (fun n => (hf n).2.1)
    (fun n => (hf n).2.2) hmono hlim p x₀ (half_pos (half_pos hR))
    (half_lt_self (half_pos hR)) hball hC
    (fun q hq z hz => hClocal q ⟨hsc.trans_le hq.1, hq.2⟩ (Ψ z) ⟨z, hz, rfl⟩)
  exact ⟨d, R / 2 / 2, hsd, hdt, half_pos (half_pos hR), hh⟩

end RicciFlow.Analysis.Heat.Evolving
