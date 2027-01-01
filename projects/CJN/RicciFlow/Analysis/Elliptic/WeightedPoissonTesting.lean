/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.LocalPoissonTesting
import RicciFlow.Analysis.Estimates.RiemannianVolumeObservation

/-! Compact-test Poisson identities on actual weighted ball probabilities.
The original subtype inclusion supplies the exact restricted-volume density.
The scalar weight may vanish and may be the common unit-volume normalization. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
  Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open scoped ENNReal NNReal ProbabilityTheory

/-- Every finite weight on the actual ball probability preserves the local
constant-Poisson compact-test identity and actual integrability. In particular,
the unit-ball volume normalization is an admissible weight. -/
theorem weighted_ball_poisson_test_identity
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {r : ℝ} (hr : 0 < r) (w : ℝ≥0) {u ψ : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o r))
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ riemannianBallOf g o r) {c : ℝ}
    (hΔ : ∀ x ∈ riemannianBallOf g o r, laplacian (LeviCivita g) g u x = c) :
    let σ := w • (riemannianBallProbability g hg o r hr).toFiniteMeasure
    Integrable (fun x : riemannianClosedBallOf g o r =>
      g.inner x (gradFun g u x) (gradFun g ψ x)) (σ : Measure (riemannianClosedBallOf g o r)) ∧
    (∫ x : riemannianClosedBallOf g o r, g.inner x (gradFun g u x) (gradFun g ψ x)
      ∂(σ : Measure (riemannianClosedBallOf g o r))) =
      -c * ∫ x : riemannianClosedBallOf g o r, ψ x
        ∂(σ : Measure (riemannianClosedBallOf g o r)) := by
  let V := riemannianVolumeMeasure I M g
  let σ := w • (riemannianBallProbability g hg o r hr).toFiniteMeasure
  let d := w / (V (riemannianBallOf g o r)).toNNReal
  let A (x : M) := g.inner x (gradFun g u x) (gradFun g ψ x)
  have hU : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  obtain ⟨hAi, hid⟩ := local_poisson_test_identity g hU hu hψ hc hs hΔ
  have hD : MeasurableSet (riemannianClosedBallOf g o r) :=
    (isClosed_le (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hmap : (σ : Measure (riemannianClosedBallOf g o r)).map Subtype.val =
      d • V.restrict (riemannianBallOf g o r) :=
    map_weighted_riemannianBallProbability_eq_smul_restrict g hg o hr w
  have hInt (f : M → ℝ) :
      (∫ x : riemannianClosedBallOf g o r, f x
        ∂(σ : Measure (riemannianClosedBallOf g o r))) =
      (d : ℝ) * ∫ x in riemannianBallOf g o r, f x ∂V := by
    have hh := (MeasurableEmbedding.subtype_coe hD).integral_map
      (μ := (σ : Measure (riemannianClosedBallOf g o r))) f
    rw [hmap, integral_smul_nnreal_measure] at hh
    simpa only [NNReal.smul_def, smul_eq_mul] using hh.symm
  have hA0 (x : M) (hx : x ∉ riemannianBallOf g o r) : A x = 0 := by
    have hnot : x ∉ tsupport ψ := fun h => hx (hs h)
    have hz : gradFun g ψ x = 0 := by
      by_contra hne
      exact hnot (support_gradFun_subset g ψ hne)
    simp only [A, hz, map_zero]
  have hψ0 (x : M) (hx : x ∉ riemannianBallOf g o r) : ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  refine ⟨?_, ?_⟩
  · change Integrable (A ∘ Subtype.val) (σ : Measure (riemannianClosedBallOf g o r))
    apply ((MeasurableEmbedding.subtype_coe hD).integrable_map_iff
      (g := A) (μ := (σ : Measure (riemannianClosedBallOf g o r)))).mp
    rw [hmap]
    exact hAi.restrict.smul_measure (ENNReal.coe_ne_top (r := d))
  · change (∫ x : riemannianClosedBallOf g o r, A x
      ∂(σ : Measure (riemannianClosedBallOf g o r))) = _
    rw [hInt A, hInt ψ, setIntegral_eq_integral_of_forall_compl_eq_zero hA0,
      setIntegral_eq_integral_of_forall_compl_eq_zero hψ0]
    change (d : ℝ) * (∫ x, g.inner x (gradFun g u x) (gradFun g ψ x) ∂V) = _
    rw [hid]
    ring

end RicciFlow.Analysis.Elliptic
