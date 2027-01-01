/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.RealizationLocalGradient
import CheegerColdingNaber.Analysis.Sobolev.GradientEnergyMeasurability
import CheegerColdingNaber.Geometry.Measure.BallProbability

/-! Actual normalized source energy is bounded by a transported local slope envelope. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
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

/-- A continuous local Lipschitz envelope of an ambient function bounds the
actual source energy, integrated against the same pushed-forward ball measure.
The estimate is local in the realization domain, so boundary points of that
domain require no derivative regularity. -/
theorem normalized_energy_le_integral_realization_envelope
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : riemannianClosedBallOf g o R → Z)
    (he : ∀ x y, edist (e x) (e y) = riemannianEDistOf g (x : M) (y : M))
    {u : M → ℝ} {A : ℝ≥0}
    (hu : ∀ x y, edist (u x) (u y) ≤ (A : ℝ≥0∞) * riemannianEDistOf g x y)
    {F : Z → ℝ} (huF : ∀ x : riemannianClosedBallOf g o R, u x = F (e x))
    (L : Z → ℝ≥0) (hL : Continuous L)
    (hlocal : ∀ z, ∃ N : Set Z, N ∈ 𝓝 z ∧ LipschitzOnWith (L z) F N) :
    (∫ x in riemannianBallOf g o R, normGradSqFun g u x ∂riemannianVolumeMeasure I M g) /
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) ≤
    ∫ z, (L z : ℝ) ^ 2 ∂((riemannianBallProbability g hg o R hR).map e : Measure Z) := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : RegularSpace M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let K := riemannianClosedBallOf g o R
  let U := riemannianBallOf g o R
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianBallProbability g hg o R hR
  let E₀ (z : Z) : ℝ := (L z : ℝ) ^ 2
  have hE : Continuous E₀ := (NNReal.continuous_coe.comp hL).pow 2
  have heiso : Isometry e := he
  have hEm : Integrable E₀ (ν.map e : Measure Z) :=
    hE.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEc : Integrable (E₀ ∘ e) (ν : Measure K) :=
    hEm.comp_measurable heiso.continuous.measurable
  have hopen : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hvol := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hEi := integrableOn_normGradSq_lipschitz_of_measure_ne_top g hu hvol.2
  have hEn : Integrable (normGradSqFun g u) μ[|U] :=
    hEi.smul_measure (ENNReal.inv_ne_top.mpr hvol.1)
  have hsource : Integrable (fun x : K => normGradSqFun g u x) (ν : Measure K) := by
    rw [← map_subtype_riemannianBallProbability g hg o R hR] at hEn
    exact hEn.comp_measurable measurable_subtype_coe
  have hmem : ∀ᵐ x : K ∂(ν : Measure K), (x : M) ∈ U := by
    have hh := ProbabilityTheory.ae_cond_mem (μ := μ) hopen.measurableSet
    rw [← map_subtype_riemannianBallProbability g hg o R hR] at hh
    exact ae_of_ae_map measurable_subtype_coe.aemeasurable hh
  have hbound : (∫ x : K, normGradSqFun g u x ∂(ν : Measure K)) ≤
      ∫ x : K, E₀ (e x) ∂(ν : Measure K) := by
    apply integral_mono_ae hsource hEc
    filter_upwards [hmem] with x hx
    obtain ⟨N, hN, hFN⟩ := hlocal (e x)
    have hK : K ∈ 𝓝 (x : M) := Filter.mem_of_superset (hopen.mem_nhds hx)
      (fun y hy => (show riemannianEDistOf g o y < ENNReal.ofReal R from hy).le)
    exact normGradSqFun_le_of_realization_local_lipschitz g e he huF x hK hN hFN
  rw [integral_riemannianBallProbability g hg o R hR] at hbound
  have hleft : (∫ x, normGradSqFun g u x ∂μ[|U]) =
      (∫ x in U, normGradSqFun g u x ∂μ) / μ.real U := by
    simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      div_eq_mul_inv, measureReal_def, mul_comm]
  rw [hleft] at hbound
  exact hbound.trans_eq (integral_map heiso.continuous.measurable.aemeasurable
    hEm.aestronglyMeasurable).symm
end DifferentialGeometry
