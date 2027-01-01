/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.ScaledLocalRicciCutoff
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.MixedHarmonicCutoffForcingLimit
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientIntegrability

/-! Original mixed harmonic forcing decay from eventual local geometric hypotheses. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- On each fixed radius, eventual actual local Ricci and harmonicity hypotheses,
first-coordinate gradient-energy oscillation, and local bounds for both gradients
imply vanishing original mixed-Laplacian forcing. The cutoff family is constructed
internally. Actual integrability holds eventually; no second-Hessian decay is input. -/
theorem tendsto_abs_mixed_laplacian_zero_of_eventually_local_harmonic
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {ρ : ℝ} (hρ : 0 < ρ)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (f h : ∀ i, M i → ℝ) (c Bf Bh : ℝ) (hBf : 0 ≤ Bf) (hBh : 0 ≤ Bh)
    (hgeometry : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (5 * ρ)) (-κ i) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) (5 * ρ)) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) (5 * ρ)) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (5 * ρ),
        laplacian (LeviCivita (g i)) (g i) (f i) x = 0) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (5 * ρ),
        laplacian (LeviCivita (g i)) (g i) (h i) x = 0) ∧
      (∀ x ∈ riemannianClosedBallOf (g i) (o i) (4 * ρ),
        normGradSqFun (g i) (f i) x ≤ Bf) ∧
      (∀ x ∈ riemannianClosedBallOf (g i) (o i) (4 * ρ),
        normGradSqFun (g i) (h i) x ≤ Bh)) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |normGradSqFun (g i) (f i) x - c|
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianClosedBallOf (g i) (o i) (4 * ρ)])
      atTop (𝓝 0) →
    (∀ᶠ i in atTop, IntegrableOn (fun x => |laplacian (LeviCivita (g i)) (g i)
        (fun y => (g i).inner y (gradFun (g i) (f i) y) (gradFun (g i) (h i) y)) x|)
      (riemannianBallOf (g i) (o i) ρ) (riemannianVolumeMeasure I (M i) (g i))) ∧
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |laplacian (LeviCivita (g i)) (g i)
      (fun y => (g i).inner y (gradFun (g i) (f i) y) (gradFun (g i) (h i) y)) x|
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) ρ])
      atTop (𝓝 0) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hosc
  constructor
  · filter_upwards [hgeometry] with i hi
    let μ := riemannianVolumeMeasure I (M i) (g i)
    let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g i)
    have hU : IsOpen (riemannianBallOf (g i) (o i) (5 * ρ)) :=
      isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
    have hK : IsCompact (riemannianClosedBallOf (g i) (o i) (4 * ρ)) :=
      (hg i).closedEBall_isCompact _ _
    have hKU : riemannianClosedBallOf (g i) (o i) (4 * ρ) ⊆
        riemannianBallOf (g i) (o i) (5 * ρ) := by
      intro x hx
      exact (show riemannianEDistOf (g i) (o i) x ≤ ENNReal.ofReal (4 * ρ) from hx).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by linarith))
    have hc := (contMDiffOn_laplacian_leviCivita (g i) hU
      (contMDiffOn_inner_gradFun (g i) hU hi.2.1 hi.2.2.1)).continuousOn.abs.mono hKU
    apply (hc.integrableOn_compact hK (μ := μ)).mono_set
    intro x hx
    exact (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal ρ from hx).le.trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  · have hm : 0 < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < Module.finrank ℝ E - 1 by omega)
    have hthreshold : 0 < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / ρ ^ 2 :=
      div_pos hm (sq_pos_of_pos hρ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hgeometry.and (hκzero.eventually (gt_mem_nhds hthreshold)))
    have hdata (i : ℕ) := (hN (i + N) (Nat.le_add_left N i)).1
    have hcut (i : ℕ) := exists_smooth_cutoff_of_local_ricci_at_radius
      (g (i + N)) (hg (i + N)) hn (o (i + N)) hρ (by
        intro x hx v
        have hcoef : -((Module.finrank ℝ E - 1 : ℕ) : ℝ) / ρ ^ 2 ≤ -κ (i + N) := by
          have hi := (hN (i + N) (Nat.le_add_left N i)).2
          rw [neg_div]
          linarith
        exact (mul_le_mul_of_nonneg_right hcoef
          (metric_inner_self_nonneg (g (i + N)) x v)).trans ((hdata i).1 x
            (riemannianBallOf_mono _ _ (by linarith) hx) v))
    choose φ hφ _ hφK hφrange hφone _ hΔ using hcut
    have hC := (Analysis.local_ricci_cutoff_bound_pos (NeZero.pos (Module.finrank ℝ E))).le
    have hD : 0 ≤ Analysis.localRicciCutoffBound (Module.finrank ℝ E) / ρ ^ 2 :=
      div_nonneg hC (sq_nonneg ρ)
    apply (tendsto_add_atTop_iff_nat N).mp
    apply tendsto_lintegral_cond_abs_mixed_laplacian_zero_of_harmonic_cutoffs
      (fun i => M (i + N)) (fun i => g (i + N)) (fun i => hg (i + N))
      (fun i => o (i + N)) hn hρ hD (fun i => κ (i + N)) (fun i => hκ (i + N))
      ((tendsto_add_atTop_iff_nat N).mpr hκzero) (fun i => (hdata i).1)
      (fun i => f (i + N)) (fun i => h (i + N)) φ
      (fun i => (hdata i).2.1) (fun i => (hdata i).2.2.1)
      (fun i => (hdata i).2.2.2.1) (fun i => (hdata i).2.2.2.2.1) hφ
      (fun i => (hφK i).trans (riemannianClosedBallOf_mono _ _ (by linarith)))
      (fun i x => (hφrange i x).1) (fun i x => (hφrange i x).2)
      (fun i x hx => hφone i
        (show riemannianEDistOf (g (i + N)) (o (i + N)) x ≤ ENNReal.ofReal ρ from hx.le))
      (fun i x _ => ?_) c Bf Bh hBf hBh
      (fun i => (hdata i).2.2.2.2.2.1) (fun i => (hdata i).2.2.2.2.2.2)
    · exact (tendsto_add_atTop_iff_nat N).mpr hosc
    · rw [← laplacian_levi_eq _ (hφ i) x]
      exact hΔ i x
end DifferentialGeometry
