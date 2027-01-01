/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.OriginalSharpHarmonicLimit
import CheegerColdingNaber.Analysis.Elliptic.OriginalRadiusErrorRestriction
import CheegerColdingNaber.Analysis.Elliptic.HarmonicCentering
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicUniformLimit

/-! Constructed harmonic limits with optimal unit Lipschitz constant. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original harmonic data on B8 construct a centered realization limit which
is globally 1-Lipschitz and has no restriction Lipschitz constant below one.
Both the function and its nondegeneracy are conclusions. -/
theorem exists_optimal_original_harmonic_realization_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 8)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i) / 16))
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) 8))
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) 8 →
      laplacian (LeviCivita (g i)) (g i) (u i) x = 0)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    (S : TopologicalSpace.NonemptyCompacts Z)
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (range (e i)) (S : Set Z))
      atTop (𝓝 0)) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ i, IntegrableOn (fun x => (normGradSqFun (g i) (u i) x - 1) ^ 2)
      (riemannianBallOf (g i) (o i) 8) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i, (∫ x in riemannianBallOf (g i) (o i) 8,
      (normGradSqFun (g i) (u i) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 8)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : Z → ℝ, LipschitzWith 1 F ∧
      (∀ K : ℝ≥0, LipschitzOnWith K F (S : Set Z) → 1 ≤ (K : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1,
          |u (φ i) x - u (φ i) (o (φ i)) - F (e (φ i) x)| < ε := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hGi hG
  obtain ⟨φ, hφ, F, hF, happ⟩ := exists_original_sharp_harmonic_realization_limit
    M g hg o hn (by norm_num : (0 : ℝ) < 1) κ hκ hκzero
    (by norm_num at hRic ⊢; exact hRic) u (by simpa using hu) (by simpa using hharm) e he S hHaus
    (by simpa using hGi) (by simpa using hG)
  have hRic' : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 8)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i)) := by
    intro i x hx v
    apply le_trans _ (hRic i x hx v)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg (g i) x v)
    have hh : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg_nonpos.mpr (hκ i))
    linarith
  obtain ⟨δ, hκδ, hδzero, hrest⟩ := exists_original_radius_error_restriction
    M g hg o (by norm_num : (2 : ℝ) ≤ 8) κ hκ hκzero hRic'
    (fun i x => (normGradSqFun (g i) (u i) x - 1) ^ 2) (fun _ _ => sq_nonneg _) hGi hG
  have hU (i : ℕ) : IsOpen (riemannianBallOf (g i) (o i) 2) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hsub (i : ℕ) : riemannianBallOf (g i) (o i) 2 ⊆
      riemannianBallOf (g i) (o i) 8 := riemannianBallOf_mono (g i) (o i) (by norm_num)
  have hc (i : ℕ) := contMDiffOn_centered_energy_laplacian (g i) (hU i)
    ((hu i).mono (hsub i)) (u i (o i))
  have hei (i : ℕ) : EqOn
      (fun x => (normGradSqFun (g i) (u i) x - 1) ^ 2)
      (fun x => (normGradSqFun (g i) (fun y => u i y - u i (o i)) x - 1) ^ 2)
      (riemannianBallOf (g i) (o i) 2) := by
    intro x hx
    dsimp only
    rw [(hc i).2 x hx |>.1]
  refine ⟨φ, hφ, F, hF, ?_, happ⟩
  intro K hK
  apply one_le_lipschitzOn_of_original_harmonic_uniform_limit
    (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => o (φ i)) hn
    (fun i => δ (φ i)) (fun i => (hκ (φ i)).trans (hκδ (φ i)))
    (hδzero.comp hφ.tendsto_atTop) (fun i => (hrest (φ i)).1)
    (fun i x => u (φ i) x - u (φ i) (o (φ i))) (fun i => (hc (φ i)).1)
    (fun i x hx => ((hc (φ i)).2 x hx).2.trans (hharm (φ i) x (hsub (φ i) hx)))
    (fun i => e (φ i)) (fun i => he (φ i)) hF S hK
    (hHaus.comp hφ.tendsto_atTop) happ
  · intro i
    exact (hrest (φ i)).2.1.congr_fun (hei (φ i)) (hU (φ i)).measurableSet
  · intro i
    rw [← setIntegral_congr_fun (hU (φ i)).measurableSet (hei (φ i))]
    exact (hrest (φ i)).2.2
end DifferentialGeometry
