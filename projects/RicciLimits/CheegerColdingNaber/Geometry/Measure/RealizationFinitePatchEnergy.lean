/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.RealizationPatchGradient
import CheegerColdingNaber.Analysis.Integration.FinitePatchIntegral
import CheegerColdingNaber.Analysis.Sobolev.GradientEnergyMeasurability
import CheegerColdingNaber.Geometry.Measure.BallProbability

/-! Actual normalized energy split into local realization regions and their complement. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A globally intrinsic Lipschitz source function which agrees with local
ambient extensions on finitely many disjoint open regions has an energy bound
using the smaller local constants and the actual same-map region masses.
The complementary region uses only the global constant. -/
theorem normalized_energy_le_realization_finite_patches
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R)
    {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Fintype ι]
    (e : riemannianClosedBallOf g o R → Z)
    (he : ∀ x y, edist (e x) (e y) = riemannianEDistOf g (x : M) (y : M))
    {u : M → ℝ} {C : ℝ≥0}
    (hu : ∀ x y, edist (u x) (u y) ≤ (C : ℝ≥0∞) * riemannianEDistOf g x y)
    (A : ι → Set Z) (hA : ∀ j, IsOpen (A j)) (hdis : Pairwise (Disjoint on A))
    (F : ι → Z → ℝ) (K : ι → ℝ≥0) (hF : ∀ j, LipschitzOnWith (K j) (F j) (A j))
    (heq : ∀ j (x : riemannianClosedBallOf g o R), e x ∈ A j → u x = F j (e x)) :
    (∫ x in riemannianBallOf g o R, normGradSqFun g u x ∂riemannianVolumeMeasure I M g) /
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) ≤
    (∑ j, (K j : ℝ) ^ 2 *
      ((riemannianBallProbability g hg o R hR).map e : Measure Z).real (A j)) +
      (C : ℝ) ^ 2 *
      ((riemannianBallProbability g hg o R hR).map e : Measure Z).real (⋃ j, A j)ᶜ := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : RegularSpace M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let B := riemannianClosedBallOf g o R
  let U := riemannianBallOf g o R
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianBallProbability g hg o R hR
  have heiso : Isometry e := he
  have hme : Measurable e := heiso.continuous.measurable
  have hopen : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hvol := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hEi := integrableOn_normGradSq_lipschitz_of_measure_ne_top g hu hvol.2
  have hEn : Integrable (normGradSqFun g u) μ[|U] :=
    hEi.smul_measure (ENNReal.inv_ne_top.mpr hvol.1)
  have hsource : Integrable (fun x : B => normGradSqFun g u x) (ν : Measure B) := by
    rw [← map_subtype_riemannianBallProbability g hg o R hR] at hEn
    exact hEn.comp_measurable measurable_subtype_coe
  have hmem : ∀ᵐ x : B ∂(ν : Measure B), (x : M) ∈ U := by
    have hh := ProbabilityTheory.ae_cond_mem (μ := μ) hopen.measurableSet
    rw [← map_subtype_riemannianBallProbability g hg o R hR] at hh
    exact ae_of_ae_map measurable_subtype_coe.aemeasurable hh
  have hlocal (j : ι) : ∀ᵐ x : B ∂(ν : Measure B),
      x ∈ e ⁻¹' A j → normGradSqFun g u x ≤ (K j : ℝ) ^ 2 := by
    filter_upwards [hmem] with x hx hAx
    have hB : B ∈ 𝓝 (x : M) := Filter.mem_of_superset (hopen.mem_nhds hx)
      (fun y hy => (show riemannianEDistOf g o y < ENNReal.ofReal R from hy).le)
    exact normGradSqFun_le_of_realization_patch g e he (heq j) x hB
      ((hA j).mem_nhds hAx) (hF j)
  have hglobal : ∀ᵐ x : B ∂(ν : Measure B),
      x ∉ ⋃ j, e ⁻¹' A j → normGradSqFun g u x ≤ (C : ℝ) ^ 2 := by
    apply Eventually.of_forall
    intro x _
    have hh := grad_norm_le_lip_all g hu (x := (x : M))
    change Real.sqrt (normGradSqFun g u x) ≤ C at hh
    nlinarith [Real.sq_sqrt (normGradSqFun_nonneg g u x),
      Real.sqrt_nonneg (normGradSqFun g u x), C.coe_nonneg]
  have hdpre : Pairwise (Disjoint on fun j => e ⁻¹' A j) :=
    fun j k hjk => (hdis hjk).preimage e
  have hb := integral_le_finite_patch_bounds hsource (fun j => e ⁻¹' A j)
    (fun j => (hA j).measurableSet.preimage hme) hdpre (fun j => (K j : ℝ) ^ 2)
    ((C : ℝ) ^ 2) hlocal hglobal
  have hmass (V : Set Z) (hV : MeasurableSet V) :
      (ν : Measure B).real (e ⁻¹' V) = (ν.map e : Measure Z).real V := by
    simp only [measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply hme hV]
  have hmassA (j : ι) : (ν : Measure B).real (e ⁻¹' A j) =
      (ν.map e : Measure Z).real (A j) := hmass _ (hA j).measurableSet
  have hmassBad : (ν : Measure B).real (⋃ j, e ⁻¹' A j)ᶜ =
      (ν.map e : Measure Z).real (⋃ j, A j)ᶜ := by
    rw [← preimage_iUnion, ← preimage_compl]
    exact hmass _ (MeasurableSet.iUnion fun j => (hA j).measurableSet).compl
  simp only [hmassA, hmassBad] at hb
  rw [integral_riemannianBallProbability g hg o R hR] at hb
  have hleft : (∫ x, normGradSqFun g u x ∂μ[|U]) =
      (∫ x in U, normGradSqFun g u x ∂μ) / μ.real U := by
    simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      div_eq_mul_inv, measureReal_def, mul_comm]
  rwa [hleft] at hb
end DifferentialGeometry
