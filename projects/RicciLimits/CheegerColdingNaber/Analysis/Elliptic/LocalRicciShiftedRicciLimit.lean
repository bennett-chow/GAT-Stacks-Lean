/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.ScaledLocalRicciCutoff
import CheegerColdingNaber.Analysis.Elliptic.ShiftedRicciLimit
import CheegerColdingNaber.Geometry.Comparison.LocalVolumeRatio
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Geometry.Metric.GradientIntegrability

/-! Shifted Ricci decay with the actual smooth cutoff family constructed internally. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The actual shifted Ricci energy tends to zero from local harmonic
gradient-energy oscillation. Uniform compact Laplacian cutoffs are constructed
from the actual Ricci lower bounds, rather than assumed as a supplier. -/
theorem tendsto_shifted_ricci_zero_of_local_ricci_gradient_oscillation
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {ρ : ℝ} (hρ : 0 < ρ)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (5 * ρ)) (-κ i))
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) (5 * ρ)))
    (hharm : ∀ i, ∀ x ∈ riemannianBallOf (g i) (o i) (5 * ρ),
      laplacian (LeviCivita (g i)) (g i) (u i) x = 0) (c : ℝ) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |(g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x) - c|
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianClosedBallOf (g i) (o i) (4 * ρ)])
      atTop (𝓝 0) →
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      (ricciTensor (g i) x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x) +
        κ i * normGradSqFun (g i) (u i) x)
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) ρ]) atTop (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hosc
  have hm : 0 < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Module.finrank ℝ E - 1 by omega)
  have hthreshold : 0 < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / ρ ^ 2 :=
    div_pos hm (sq_pos_of_pos hρ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hκzero.eventually (gt_mem_nhds hthreshold))
  have hcut (i : ℕ) := exists_smooth_cutoff_of_local_ricci_at_radius
    (g (i + N)) (hg (i + N)) hn (o (i + N)) hρ (by
      intro x hx v
      have hcoef : -((Module.finrank ℝ E - 1 : ℕ) : ℝ) / ρ ^ 2 ≤ -κ (i + N) := by
        have hh := hN (i + N) (Nat.le_add_left N i)
        rw [neg_div]
        linarith
      exact (mul_le_mul_of_nonneg_right hcoef
        (metric_inner_self_nonneg (g (i + N)) x v)).trans (hRic (i + N) x
          (riemannianBallOf_mono _ _ (by linarith) hx) v))
  choose φ hφ _ hφK hφrange hφone _ hΔ using hcut
  have hC := (Analysis.local_ricci_cutoff_bound_pos (NeZero.pos (Module.finrank ℝ E))).le
  have hD : 0 ≤ Analysis.localRicciCutoffBound (Module.finrank ℝ E) / ρ ^ 2 :=
    div_nonneg hC (sq_nonneg ρ)
  apply (tendsto_add_atTop_iff_nat N).mp
  apply tendsto_lintegral_cond_shifted_ricci_zero_of_gradient_energy_oscillation
    (fun i => M (i + N)) (fun i => g (i + N)) (fun i => hg (i + N))
    (fun i => o (i + N)) hn hρ hD (fun i => κ (i + N)) (fun i => hκ (i + N))
    ((tendsto_add_atTop_iff_nat N).mpr hκzero) (fun i x hx v => hRic (i + N) x
      (riemannianBallOf_mono _ _ (by linarith) hx) v)
    (fun i => u (i + N)) φ (fun i => hu (i + N)) (fun i => hharm (i + N)) hφ
    (fun i => (hφK i).trans (riemannianClosedBallOf_mono _ _ (by linarith)))
    (fun i x => (hφrange i x).1) (fun i x => (hφrange i x).2)
    (fun i x hx => hφone i
      (show riemannianEDistOf (g (i + N)) (o (i + N)) x ≤ ENNReal.ofReal ρ from hx.le))
    (fun i x _ => ?_) c
  · exact (tendsto_add_atTop_iff_nat N).mpr hosc
  · rw [← laplacian_levi_eq _ (hφ i) x]
    exact hΔ i x
end DifferentialGeometry
