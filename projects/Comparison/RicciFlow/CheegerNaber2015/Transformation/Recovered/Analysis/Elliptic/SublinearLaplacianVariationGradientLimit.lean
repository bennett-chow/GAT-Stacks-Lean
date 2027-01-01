/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.NormalizedLocalLaplacianVariation
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.LocalLipschitzEnergyIntegrability

/-! Sublinear local Lipschitz data with small Laplacian variation have vanishing gradient energy. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original locally Lipschitz functions with sublinear large-ball bounds and
vanishing normalized Laplacian variation have vanishing normalized local gradient
energy. Signed measures may depend on the radius, so no finite total variation
on an entire noncompact source is assumed. All geometric and distributional
conditions are eventual separately at each fixed radius. -/
theorem tendsto_normalized_gradient_energy_zero_of_sublinear_laplacian_variation
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, BoundarylessManifold I (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (q : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hqzero : Tendsto q atTop (𝓝 0))
    (A : ℝ → ℝ) (hA : ∀ R, 0 < R → 0 ≤ A R)
    (hsub : Tendsto (fun R => A R / R) atTop (𝓝 0))
    (f : ∀ i, M i → ℝ)
    (hgeom : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      (∃ y : M i, 8 * R ≤ (riemannianEDistOf (g i) (o i) y).toReal) ∧
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (36 * R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q i ^ 2))) ∧
      (∃ L : ℝ≥0, ∀ x ∈ riemannianBallOf (g i) (o i) (8 * R),
        ∀ y ∈ riemannianBallOf (g i) (o i) (8 * R),
        edist (f i x) (f i y) ≤ (L : ℝ≥0∞) * riemannianEDistOf (g i) x y) ∧
      ∀ x ∈ riemannianBallOf (g i) (o i) (8 * R), |f i x| ≤ A R) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∀ (σ : ℝ → ∀ i, SignedMeasure (M i)),
    (∀ R i, IsFiniteMeasure (σ R i).variation) →
    (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ∀ φ : C^∞⟮I, M i; ℝ⟯, HasCompactSupport (φ : M i → ℝ) →
        tsupport (φ : M i → ℝ) ⊆ riemannianBallOf (g i) (o i) (4 * R) →
        (∫ x, f i x * ΔG (g i) φ x ∂riemannianVolumeMeasure I (M i) (g i)) =
          ∫ᵛ x, φ x ∂<•σ R i) →
    (∀ R : ℝ, 0 < R → Tendsto (fun i =>
      (σ R i).variation.real (riemannianBallOf (g i) (o i) (4 * R)) /
        (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) (4 * R))) atTop (𝓝 0)) →
    ∀ r : ℝ, 0 < r →
      (∀ᶠ i in atTop, IntegrableOn (normGradSqFun (g i) (f i))
        (riemannianBallOf (g i) (o i) r) (riemannianVolumeMeasure I (M i) (g i))) ∧
      Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) r,
        normGradSqFun (g i) (f i) x ∂riemannianVolumeMeasure I (M i) (g i)) /
          (riemannianVolumeMeasure I (M i) (g i)).real
            (riemannianBallOf (g i) (o i) r)) atTop (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro σ hσfin hσ hLap r hr
  let : ∀ R i, IsFiniteMeasure (σ R i).variation := hσfin
  let μ (i : ℕ) := riemannianVolumeMeasure I (M i) (g i)
  let S (i : ℕ) := riemannianBallOf (g i) (o i) r
  let C := 8 * chengYauEnergyConstant (Module.finrank ℝ E)
  constructor
  · filter_upwards [hgeom r hr] with i hi
    obtain ⟨L, hfL⟩ := hi.2.2.1
    have hU : IsOpen (riemannianBallOf (g i) (o i) (8 * r)) :=
      isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
    have hS : MeasurableSet (S i) :=
      (isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const).measurableSet
    exact integrableOn_normGradSq_of_local_intrinsic_lipschitz (g i) hU hS
      (riemannianBallOf_mono (g i) (o i) (by linarith : r ≤ 8 * r)) hfL
      (riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hr).2
  · have hnonneg (i : ℕ) : 0 ≤
        (∫ x in S i, normGradSqFun (g i) (f i) x ∂μ i) / (μ i).real (S i) :=
      div_nonneg (integral_nonneg (normGradSqFun_nonneg (g i) (f i))) ENNReal.toReal_nonneg
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun i => ha.trans_le (hnonneg i)
    · intro ε hε
      have hsmalllim : Tendsto (fun R : ℝ => C * (A R / R) ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using (hsub.pow 2).const_mul C
      obtain ⟨R, hrR, hsmall⟩ := ((eventually_ge_atTop r).and
        (hsmalllim.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)))).exists
      have hR : 0 < R := hr.trans_le hrR
      let V := hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) (4 * R) /
        hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) r
      let L (i : ℕ) := (σ R i).variation.real (riemannianBallOf (g i) (o i) (4 * R)) /
        (μ i).real (riemannianBallOf (g i) (o i) (4 * R))
      have herr : Tendsto (fun i => 4 * A R * V * L i + C * q i ^ 2 * A R ^ 2)
          atTop (𝓝 0) := by
        simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero] using
          ((hLap R hR).const_mul (4 * A R * V)).add
            (((hqzero.pow 2).const_mul C).mul_const (A R ^ 2))
      filter_upwards [hgeom R hR, hσ R hR,
        hqzero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
        herr.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))] with i hi hσi hqi herri
      obtain ⟨y, hy⟩ := hi.1
      obtain ⟨K, hfK⟩ := hi.2.2.1
      have he := normalized_gradient_le_local_laplacian_variation_and_large_radius
        (g i) (hg i) hn (o i) y hr hrR (hq i) hqi.le hy hi.2.1 hfK
          (hA R hR) hi.2.2.2 (σ R i) hσi
      have hid : 4 * A R * V * L i +
          8 * chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q i ^ 2) * A R ^ 2 =
          (4 * A R * V * L i + C * q i ^ 2 * A R ^ 2) + C * (A R / R) ^ 2 := by
        dsimp only [C]
        rw [div_eq_mul_inv]
        ring
      change (∫ x in S i, normGradSqFun (g i) (f i) x ∂μ i) / (μ i).real (S i) ≤
        4 * A R * V * L i +
          8 * chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q i ^ 2) * A R ^ 2 at he
      rw [hid] at he
      linarith
end DifferentialGeometry
