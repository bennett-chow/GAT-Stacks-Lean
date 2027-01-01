/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.OriginalEuclideanLipschitzTolerance
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.OriginalRadiusGradientTolerance
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Sharp local source bounds from the original fixed-radius Gram errors. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original harmonic Gram errors vanishing on each fixed ball produce both
the scalar gradient bounds and joint near-unit Euclidean Lipschitz bounds.
The needed Gram integrability is derived from smoothness on larger compact
buffers. No pointwise gradient bound or coordinate limit is assumed. -/
theorem original_gram_errors_give_local_gradient_and_vector_lipschitz_bounds
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℕ} (u : ∀ i, Fin k → M i → ℝ) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      (∀ j, ContMDiffOn I 𝓘(ℝ) ∞ (u i j) (riemannianBallOf (g i) (o i) R)) ∧
      (∀ j x, x ∈ riemannianBallOf (g i) (o i) R →
        laplacian (LeviCivita (g i)) (g i) (u i j) x = 0) ∧
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)) ∧
      ∀ j l, (∫ x in riemannianBallOf (g i) (o i) R,
        ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
          if j = l then 1 else 0) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
        δ ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) R)) →
    (∀ r : ℝ, 0 < r → ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ∀ j x, x ∈ riemannianBallOf (g i) (o i) r →
        Real.sqrt ((g i).inner x (gradFun (g i) (u i j) x)
          (gradFun (g i) (u i j) x)) ≤ 1 + η) ∧
    (letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace I (M i)
     letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
     ∀ r : ℝ, 0 < r → ∀ K : ℝ≥0, 1 < K → ∀ᶠ i in atTop,
       LipschitzOnWith K (fun x => WithLp.toLp 2 (fun j => u i j x))
         (Metric.closedBall (o i) r)) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : ∀ i, IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I (M i) (g i)) :=
    fun i => riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g i)
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hdata
  have hscaled (R : ℝ) (hR : 0 < R) (s : ℝ) (hs : 0 < s)
      (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop,
      (∀ j, ContMDiffOn I 𝓘(ℝ) ∞ (u i j) (riemannianBallOf (g i) (o i) R)) ∧
      (∀ j x, x ∈ riemannianBallOf (g i) (o i) R →
        laplacian (LeviCivita (g i)) (g i) (u i j) x = 0) ∧
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-ε) / s ^ 2) ∧
      (∀ j l, IntegrableOn (fun x =>
        ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
          if j = l then 1 else 0) ^ 2) (riemannianBallOf (g i) (o i) R)
            (riemannianVolumeMeasure I (M i) (g i))) ∧
      ∀ j l, (∫ x in riemannianBallOf (g i) (o i) R,
        ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
          if j = l then 1 else 0) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
        ε ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) R) := by
    let δ : ℝ := min ε (ε / (s ^ 2 + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδε : δ ≤ ε := min_le_left _ _
    have hδs : δ * s ^ 2 ≤ ε := by
      have hh := (le_div_iff₀ (show 0 < s ^ 2 + 1 by positivity)).mp
        (show δ ≤ ε / (s ^ 2 + 1) from min_le_right _ _)
      nlinarith
    filter_upwards [hdata R hR δ hδ, hdata (2 * R) (by positivity) 1 (by norm_num)]
      with i hi hib
    obtain ⟨hf, hΔ, hRic, hG⟩ := hi
    refine ⟨hf, hΔ, ?_, ?_, ?_⟩
    · intro x hx w
      have hcoeff : (-ε) / s ^ 2 ≤ -δ :=
        (div_le_iff₀ (sq_pos_of_pos hs)).mpr (by nlinarith)
      have hn0 : 0 ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hm := mul_le_mul_of_nonneg_left hcoeff hn0
      rw [← mul_div_assoc] at hm
      exact (mul_le_mul_of_nonneg_right hm (metric_inner_self_nonneg (g i) x w)).trans
        (hRic x hx w)
    · intro j l
      have hU := isOpen_lt (continuous_riemannianEDist (g i) (o i))
        (continuous_const (y := ENNReal.ofReal (2 * R)))
      have hKU : riemannianClosedBallOf (g i) (o i) R ⊆
          riemannianBallOf (g i) (o i) (2 * R) := by
        intro x hx
        exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.le).mpr (by linarith))
      have hc := ((contMDiffOn_inner_gradFun (g i) hU (hib.1 j) (hib.1 l)).continuousOn.sub
        (continuousOn_const (c := if j = l then (1 : ℝ) else 0))).pow 2
      exact ((hc.mono hKU).integrableOn_compact ((hg i).closedEBall_isCompact (o i) R)).mono_set
        (fun x hx => (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal R from hx).le)
    · intro j l
      exact (hG j l).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hδ.le hδε 2) measureReal_nonneg)
  constructor
  · intro r hr η hη
    obtain ⟨ε, hε, _, hgood⟩ :=
      exists_pos_original_radius_gradient_tolerance (I := I) hn hη
    filter_upwards [hscaled (2 * r) (by positivity) r hr ε hε] with i hi
    obtain ⟨hf, hΔ, hRic, hGi, hG⟩ := hi
    intro j x hx
    have hGj : IntegrableOn (fun x => (normGradSqFun (g i) (u i j) x - 1) ^ 2)
        (riemannianBallOf (g i) (o i) (2 * r)) (riemannianVolumeMeasure I (M i) (g i)) := by
      simpa only [normGradSqFun_def, ite_true] using hGi j j
    have hGj' : (∫ x in riemannianBallOf (g i) (o i) (2 * r),
        (normGradSqFun (g i) (u i j) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
        ε ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) (2 * r)) := by
      simpa only [normGradSqFun_def, ite_true] using hG j j
    exact (hgood (M i) (g i) (hg i) (o i) r hr hRic (u i j) (hf j)
      (hΔ j) hGj hGj' x hx).2
  · let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace I (M i)
    let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    intro r hr K hK
    obtain ⟨ε, hε, _, hgood⟩ :=
      exists_pos_original_euclidean_lipschitz_tolerance (I := I) hn k hK
    filter_upwards [hscaled (8 * r) (by positivity) (4 * r) (by positivity) ε hε]
      with i hi
    obtain ⟨hf, hΔ, hRic, hGi, hG⟩ := hi
    have hh := hgood (M i) (g i) (hg i) (o i) r hr hRic (u i) hf hΔ hGi hG
    have hclosed : riemannianClosedBallOf (g i) (o i) r = Metric.closedBall (o i) r := by
      ext x
      change edist (o i) x ≤ ENNReal.ofReal r ↔ dist x (o i) ≤ r
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le, dist_comm]
    intro x hx y hy
    exact hh x y (hclosed.symm ▸ hx) (hclosed.symm ▸ hy)
end DifferentialGeometry
