/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Elliptic.HarmonicRigidity
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Topology.Manifold.ZeroDimensional
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Actual exterior points from nondegenerate original local harmonic energy. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A nonconstant function harmonic on a ball forces the complete manifold to
have an actual point outside that ball. No noncompactness assumption is needed. -/
theorem exists_exterior_point_of_local_harmonic_not_constant
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o R))
    (hh : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g f x = 0)
    (hnon : ¬ ∃ c : ℝ, ∀ x, f x = c) :
    ∃ y : M, R ≤ (riemannianEDistOf g o y).toReal := by
  classical
  have hdim : Module.finrank ℝ E ≠ 0 := by
    intro hz
    let : Subsingleton M := subsingleton_of_preconnected_of_finrank_eq_zero I hz
    exact hnon ⟨f o, fun x => congrArg f (Subsingleton.elim x o)⟩
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  by_contra hn
  push Not at hn
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hball : riemannianBallOf g o R = univ := by
    apply eq_univ_of_forall
    intro x
    have hfin : riemannianEDistOf g o x ≠ ⊤ := by
      change edist o x ≠ ⊤
      exact edist_ne_top _ _
    change riemannianEDistOf g o x < ENNReal.ofReal R
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_lt_ofReal_iff hR |>.mpr (hn x)
  have hclosed : riemannianClosedBallOf g o R = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : x ∈ riemannianBallOf g o R := by rw [hball]; trivial
    exact (show riemannianEDistOf g o x < ENNReal.ofReal R from hx).le
  let : CompactSpace M := ⟨by
    have hK : IsCompact (riemannianClosedBallOf g o R) := hg.closedEBall_isCompact o R
    rwa [hclosed] at hK⟩
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := contMDiffOn_univ.mp (hball ▸ hf)
  have hΔ (x : M) : ΔG g ⟨f, hfs⟩ x = 0 := by
    rw [← laplacian_levi_eq g hfs x]
    exact hh x (by rw [hball]; trivial)
  exact hnon (Analysis.Laplacian.exists_eq_const_of_laplacian_eq_zero g ⟨f, hfs⟩ hΔ)

variable [NeZero (Module.finrank ℝ E)]

/-- If an original harmonic function has unit-ball gradient energy genuinely
close to a positive constant, its smooth harmonic domain cannot contain the
whole complete manifold as one bounded ball. This constructs an actual exterior
point without noncompactness or a pointed limit assumption. -/
theorem exists_exterior_point_of_local_harmonic_energy_oscillation
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R c : ℝ} (hR : 0 < R) (hc : 0 < c) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o R))
    (hh : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g f x = 0)
    (herr : (∫⁻ x, ENNReal.ofReal |normGradSqFun g f x - c|
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o 1]) < ENNReal.ofReal c) :
    ∃ y : M, R ≤ (riemannianEDistOf g o y).toReal := by
  apply exists_exterior_point_of_local_harmonic_not_constant g hg o hR hf hh
  rintro ⟨a, ha⟩
  have heq : f = fun _ => a := funext ha
  have hE (x : M) : normGradSqFun g f x = 0 := by
    rw [heq, normGradSqFun_def, Geometry.Operator.gradFun_const, map_zero]
  let : IsProbabilityMeasure
      (riemannianVolumeMeasure I M g)[|riemannianBallOf g o 1] :=
    isProbabilityMeasure_cond_riemannianBall g hg o (by norm_num)
  simp only [hE, zero_sub, abs_neg, abs_of_pos hc, lintegral_const, measure_univ,
    mul_one, lt_self_iff_false] at herr
end DifferentialGeometry
