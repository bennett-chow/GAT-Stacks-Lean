/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.NormalizedGramShearLimit
import CheegerColdingNaber.Geometry.Metric.ScaledGradientShear
import CheegerColdingNaber.Analysis.Elliptic.OpenBallLastHessianLimit
import CheegerColdingNaber.Geometry.Metric.GradientExteriorRegularity

/-! Actual reference integrals and cotangent-wedge oscillation close the last scalar Hessian. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual reference pairing means and the actual reference cotangent-wedge mean
construct the original scalar correction. Local first-Gram and centered mixed
limits plus wedge oscillation imply its unit gradient energy and Hessian decay.
No last-coordinate Hessian estimate or convergent coefficient sequence is an input. -/
theorem tendsto_normalized_last_coordinate_energy_and_hessian
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {ρ : ℝ} (hρ : 0 < ρ)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    {n : ℕ} (u : ∀ i, Fin n → M i → ℝ) (f : ∀ i, M i → ℝ)
    {A B C δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hδ : δ < 1)
    (hgeom : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (5 * ρ)) (-κ i) ∧
      (∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i a)
        (riemannianBallOf (g i) (o i) (5 * ρ))) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) (5 * ρ)) ∧
      (∀ a x, x ∈ riemannianBallOf (g i) (o i) (5 * ρ) →
        laplacian (LeviCivita (g i)) (g i) (u i a) x = 0) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (5 * ρ),
        laplacian (LeviCivita (g i)) (g i) (f i) x = 0) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (5 * ρ), ∀ a,
        Real.sqrt ((g i).inner x (gradFun (g i) (u i a) x) (gradFun (g i) (u i a) x)) ≤ A) ∧
      ∀ x ∈ riemannianBallOf (g i) (o i) (5 * ρ),
        Real.sqrt ((g i).inner x (gradFun (g i) (f i) x) (gradFun (g i) (f i) x)) ≤ B) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∀ (ν : ∀ i, Measure (M i)), (∀ i, IsProbabilityMeasure (ν i)) →
    let μ := fun i => (riemannianVolumeMeasure I (M i) (g i))[|
      riemannianBallOf (g i) (o i) (5 * ρ)]
    let c := fun i a => ∫ x, (g i).inner x (gradFun (g i) (u i a) x)
      (gradFun (g i) (f i) x) ∂ν i
    let F := fun i (x : M i) =>
      letI : RiemannianBundle (TangentSpace I : M i → Type _) := ⟨(g i).toRiemannianMetric⟩
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ (n + 1) (show Fin (n + 1) → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (Fin.snoc (α := fun _ => M i → ℝ) (u i) (f i) a) x)‖
    let m := fun i => ∫ x, F i x ∂ν i
    (∀ᶠ i in atTop, ∀ a, Integrable (fun x => (g i).inner x
      (gradFun (g i) (u i a) x) (gradFun (g i) (f i) x)) (ν i) ∧ |c i a| ≤ C) →
    (∀ᶠ i in atTop, Integrable (F i) (ν i) ∧ (∫ x, |F i x - 1| ∂ν i) ≤ δ) →
    (∀ a, Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |(g i).inner x (gradFun (g i) (u i a) x) (gradFun (g i) (f i) x) - c i a|
        ∂μ i) atTop (𝓝 0)) →
    (∀ a b, Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |(g i).inner x (gradFun (g i) (u i a) x) (gradFun (g i) (u i b) x) -
        if a = b then 1 else 0| ∂μ i) atTop (𝓝 0)) →
    Tendsto (fun i => ∫⁻ x, ‖F i x - m i‖ₑ ^ 2 ∂μ i) atTop (𝓝 0) →
    (∀ᶠ i in atTop, 0 < m i ∧ 0 < (m i)⁻¹ ∧
      (m i)⁻¹ ≤ (1 - δ)⁻¹ ∧ |(m i)⁻¹ - 1| ≤ δ / (1 - δ)) ∧
    (let h := fun i x => (m i)⁻¹ * (f i x - ∑ a, c i a * u i a x)
     Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |normGradSqFun (g i) (h i) x - 1|
       ∂μ i) atTop (𝓝 0) ∧
     Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (normSq0S (g i) x 2 (hessTensorAt (g i) (h i) x))
       ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) ρ])
       atTop (𝓝 0)) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro ν hν hc href hmzero hGzero hosc
  let : ∀ i, IsProbabilityMeasure (ν i) := hν
  let : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  let U (i : ℕ) := riemannianBallOf (g i) (o i) (5 * ρ)
  let vol (i : ℕ) := riemannianVolumeMeasure I (M i) (g i)
  let μ (i : ℕ) := (vol i)[|U i]
  let v (i : ℕ) (x : M i) (a : Fin n) := gradFun (g i) (u i a) x
  let w (i : ℕ) (x : M i) := gradFun (g i) (f i) x
  let c (i : ℕ) (a : Fin n) := ∫ x, (g i).inner x (v i x a) (w i x) ∂ν i
  let F (i : ℕ) (x : M i) :=
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ (n + 1) (show Fin (n + 1) → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (Fin.snoc (α := fun _ => M i → ℝ) (u i) (f i) a) x)‖
  let m (i : ℕ) := ∫ x, F i x ∂ν i
  let h (i : ℕ) (x : M i) := (m i)⁻¹ * (f i x - ∑ a, c i a * u i a x)
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    isProbabilityMeasure_cond_riemannianBall (g i) (hg i) (o i) (by positivity)
  have hU (i : ℕ) : IsOpen (U i) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hcont (i : ℕ) {b : M i → ℝ} (hb : ContinuousOn b (U i)) :
      AEMeasurable b (μ i) := by
    have hv := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i)
      (by positivity : 0 < 5 * ρ)
    exact (aemeasurable_smul_measure_iff (ENNReal.inv_ne_zero.mpr hv.2)).mpr
      (hb.aestronglyMeasurable (hU i).measurableSet).aemeasurable
  have hF (i : ℕ) (x : M i) :
      ‖exteriorPower.ιMulti ℝ (n + 1) (Fin.snoc (v i x) (w i x))‖ = F i x := by
    have hh := norm_exterior_gradient_eq_norm_exterior_mfderiv
      (g i) (Fin.snoc (α := fun _ => M i → ℝ) (u i) (f i)) x
    change ‖exteriorPower.ιMulti ℝ (n + 1)
      ((fun b : M i → ℝ => gradFun (g i) b x) ∘
        Fin.snoc (α := fun _ => M i → ℝ) (u i) (f i))‖ = F i x at hh
    rw [Fin.comp_snoc] at hh
    exact hh
  have hd : ∀ᶠ i in atTop,
      (∀ᵐ x ∂μ i, ∀ a, ‖v i x a‖ ≤ A) ∧
      (∀ᵐ x ∂μ i, ‖w i x‖ ≤ B) ∧ (∀ a, |c i a| ≤ C) ∧
      (∀ a, AEMeasurable (fun x => inner ℝ (v i x a) (w i x)) (μ i)) ∧
      (∀ a b, AEMeasurable (fun x => inner ℝ (v i x a) (v i x b)) (μ i)) := by
    filter_upwards [hgeom, hc] with i hi hci
    rcases hi with ⟨_, hu, hf, _, _, hub, hfb⟩
    refine ⟨?_, ?_, fun a => (hci a).2, ?_, ?_⟩
    · exact ProbabilityTheory.ae_cond_of_forall_mem (hU i).measurableSet fun x hx a => hub x hx a
    · exact ProbabilityTheory.ae_cond_of_forall_mem (hU i).measurableSet fun x hx => hfb x hx
    · intro a
      exact hcont i (contMDiffOn_inner_gradFun (g i) (hU i) (hu a) hf).continuousOn
    · intro a b
      exact hcont i (contMDiffOn_inner_gradFun (g i) (hU i) (hu a) (hu b)).continuousOn
  have hFm : ∀ᶠ i in atTop, AEMeasurable (F i) (μ i) := by
    filter_upwards [hgeom] with i hi
    have hfs (a : Fin (n + 1)) :
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (Fin.snoc (α := fun _ => M i → ℝ) (u i) (f i) a) (U i) := by
      refine Fin.lastCases ?_ (fun b => ?_) a
      · simpa only [Fin.snoc_last] using hi.2.2.1
      · simpa only [Fin.snoc_castSucc] using hi.2.1 b
    have he := contMDiffOn_norm_exterior_mfderiv_sq (g i)
      (Fin.snoc (α := fun _ => M i → ℝ) (u i) (f i)) (hU i) hfs
    have hfc : ContinuousOn (F i) (U i) := by
      have hh := he.continuousOn.sqrt
      simpa only [Real.sqrt_sq_eq_abs, abs_norm, F] using hh
    exact hcont i hfc
  have hh := tendsto_normalized_corrected_length_and_energy_of_reference_wedge
    μ ν v w c hA hB hC hδ hd hmzero hGzero
  simp_rw [hF] at hh
  obtain ⟨hp, _, he⟩ := hh href hFm hosc
  have henergy : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |normGradSqFun (g i) (h i) x - 1| ∂μ i) atTop (𝓝 0) := by
    apply he.congr'
    filter_upwards [hgeom] with i hi
    apply lintegral_congr_ae
    apply ProbabilityTheory.ae_cond_of_forall_mem (hU i).measurableSet
    intro x hx
    have hu (a : Fin n) := ((hi.2.1 a).contMDiffAt ((hU i).mem_nhds hx)).mdifferentiableAt
      (by simp)
    have hf := (hi.2.2.1.contMDiffAt ((hU i).mem_nhds hx)).mdifferentiableAt (by simp)
    have hgrad := gradFun_scaled_sub_sum_coordinates (g i) (u i) (f i) (c i) (m i)⁻¹ hu hf
    change ENNReal.ofReal |‖(m i)⁻¹ • (w i x - ∑ b, c i b • v i x b)‖ ^ 2 - 1| = _
    rw [← hgrad]
    rw [← real_inner_self_eq_norm_sq]
    rfl
  refine ⟨hp, henergy, ?_⟩
  apply tendsto_hessian_zero_of_eventual_open_ball_gradient_oscillation
    M g hg o hn hρ κ hκ hκzero h
  · filter_upwards [hgeom] with i hi
    have hharm := contMDiffOn_harmonic_scaled_sub_sum_coordinates
      (g i) (u i) (f i) (c i) (m i)⁻¹ (hU i)
      hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1
    exact ⟨hi.1, hharm⟩
  · exact henergy
end DifferentialGeometry
