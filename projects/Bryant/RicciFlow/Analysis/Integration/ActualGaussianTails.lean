/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ActualPolynomialBallGrowth
import RicciFlow.Analysis.Integration.PureGaussianTails
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-! # Uniform Gaussian tails in the actual complete reference metric -/
noncomputable section
open Bundle Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Analysis.Integration
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pure Gaussian decay supplies actual integrability and ordered absolute
tails beyond every larger rescaled closed metric ball. The Ricci lower bound
allows negative curvature; no total-volume bound is imposed. -/
theorem actual_gaussian_envelope_integrable_and_tails
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (p : M) (f : ℝ → M → ℝ) {T k B c : ℝ}
    (hk : 0 ≤ k) (hB : 0 ≤ B) (hcpos : 0 < c)
    (hRic : RicciBoundedBelow g (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * k ^ 2)))
    (hmeas : ∀ τ ∈ Ioc (0 : ℝ) T,
      AEStronglyMeasurable (f τ) (riemannianVolumeMeasure I M g))
    (hbound : ∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
      |f τ x| ≤ B * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf g p x).toReal ^ 2 / (c * τ))) :
    (∀ τ ∈ Ioc (0 : ℝ) T, Integrable (f τ) (riemannianVolumeMeasure I M g)) ∧
      ∀ ε > (0 : ℝ), ∃ A₀ > (0 : ℝ), ∀ A, A₀ ≤ A → ∀ τ ∈ Ioc (0 : ℝ) T,
        (∫ x in (riemannianClosedBallOf g p (A * Real.sqrt τ))ᶜ, |f τ x|
          ∂riemannianVolumeMeasure I M g) ≤ ε := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hc.complete
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro x v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hdist (x : M) : dist p x = (riemannianEDistOf g p x).toReal := by
    rw [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
    exact HopfRinow.riemMetric_dist_eq (I := I) (M := M) p x
  have hset (R : ℝ) : Metric.ball p R = riemannianBallOf g p R := by
    ext x
    simp only [Metric.mem_ball, riemannianBallOf, mem_ofPred_eq]
    rw [dist_comm, hdist]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g p x)).symm
  let C := ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere).real univ
  let D := k * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have h := integrable_and_uniform_tails_of_gaussian_bound
    (fun _ => riemannianVolumeMeasure I M g) f p (Module.finrank ℝ E)
    (C := C) (D := D) (T := T) ENNReal.toReal_nonneg
    (mul_nonneg hk (Nat.cast_nonneg _)) hB hcpos
    (fun _ _ R hR => by
      rw [hset]
      exact actual_ball_volume_polynomial_exponential g hc p hk hR hRic)
    hmeas (fun τ hτ x => by simpa only [hdist] using hbound τ hτ x)
  refine ⟨h.1, ?_⟩
  intro ε hε
  obtain ⟨A₀, hA₀, htail⟩ := h.2 ε hε
  refine ⟨A₀, hA₀, ?_⟩
  intro A hA τ hτ
  apply le_trans _ (htail A hA τ hτ)
  apply setIntegral_mono_set (h.1 τ hτ).abs.integrableOn
    (Eventually.of_forall (fun x => abs_nonneg (f τ x)))
  apply Eventually.of_forall
  intro x hx hball
  apply hx
  rw [hset] at hball
  exact (show riemannianEDistOf g p x < ENNReal.ofReal (A * Real.sqrt τ) from hball).le

end RicciFlow.Analysis.Integration
