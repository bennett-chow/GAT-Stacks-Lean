/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.HarmonicMinimalRelaxedSlope
import CheegerColdingNaber.Analysis.Sobolev.RelaxedEnergy
import CheegerColdingNaber.MeasureTheory.L2Norm
import CheegerColdingNaber.Geometry.RicciLimit.HarmonicPointwiseUnit
import CheegerColdingNaber.Geometry.RicciLimit.OriginalOptimalRestriction
import CheegerColdingNaber.Analysis.Elliptic.OriginalRadiusLipschitz
import CheegerColdingNaber.Geometry.Metric.IntrinsicSharpLimitRestriction
import CheegerColdingNaber.Analysis.Elliptic.OriginalRadiusErrorRestriction
import CheegerColdingNaber.Analysis.Elliptic.HarmonicCentering
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicUniformLimit

/-! Canonical relaxed-energy minimization for actual centered harmonic limits. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every canonical L2 competitor agreeing with the original unit harmonic limit
outside a strictly inner ball has extended relaxed energy at least one. The
unit restriction estimate and the entire boundary lower bound are derived from
original B8 data; no regularity of the competitor is assumed. -/
theorem boundary_energy_minimum_of_original_centered_harmonic_limit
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
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    {F : Z → ℝ} {A : ℝ≥0} (hF : LipschitzWith A F)
    (S : TopologicalSpace.NonemptyCompacts Z)
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (range (e i)) (S : Set Z))
      atTop (𝓝 0))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1,
        |u i x - u i (o i) - F (e i x)| < ε)
    (ν : ProbabilityMeasure Z) (hνS : (ν : Measure Z) (S : Set Z) = 1) (O : Z)
    (hcenter : Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
      rw [riemannianEDistOf_self]
      exact bot_le⟩) atTop (𝓝 O)) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 (by norm_num)).map (e i))
      atTop (𝓝 ν) →
    (∀ i, IntegrableOn (fun x => (normGradSqFun (g i) (u i) x - 1) ^ 2)
      (riemannianBallOf (g i) (o i) 8) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i, (∫ x in riemannianBallOf (g i) (o i) 8,
      (normGradSqFun (g i) (u i) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 8)) →
    LipschitzOnWith 1 F (S : Set Z) ∧
    ∀ f : Lp ℝ 2 ((ν : Measure Z).comap (Subtype.val : S → Z)),
      ∀ r : ℝ, r < 1 →
      (∀ᵐ z : S ∂((ν : Measure Z).comap (Subtype.val : S → Z)),
        r ≤ dist (z : Z) O → f z = F z) →
      1 ≤ relaxedSlopeEnergy ((ν : Measure Z).comap (Subtype.val : S → Z)) f := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hν hGi hG
  have hsharp := (optimal_restriction_of_original_harmonic_uniform_limit M g hg o hn
    κ hκ hκzero hRic u hu hharm e he hF S hHaus hclose hGi hG).1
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
  have hRic3 (i : ℕ) : ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 3)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ i)) := by
    intro x hx v
    have hb := hRic' i x ((riemannianBallOf_mono (g i) (o i) (by norm_num : (3 : ℝ) ≤ 8)) hx) v
    apply le_trans _ hb
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg (g i) x v)
    exact mul_le_mul_of_nonneg_left (neg_le_neg (hκδ i)) (Nat.cast_nonneg _)
  refine ⟨hsharp, ?_⟩
  intro f r hr hboundary
  change 1 ≤ ⨅ v, ⨅ (_ : IsRelaxedSlope
    ((ν : Measure Z).comap (Subtype.val : S → Z)) f v), ENNReal.ofReal (‖v‖ ^ 2)
  apply le_iInf
  intro v
  apply le_iInf
  intro hv
  have hb : 1 ≤ ∫ z : S, v z ^ 2 ∂((ν : Measure Z).comap (Subtype.val : S → Z)) := by
    apply one_le_relaxed_energy_of_original_harmonic_boundary
      M g hg o hn δ (fun i => (hκ i).trans (hκδ i)) hδzero hRic3
      (fun i x => u i x - u i (o i)) (fun i => (hc i).1)
      (fun i x hx => ((hc i).2 x hx).2.trans (hharm i x (hsub i hx)))
      e he S O hcenter hHaus hF hsharp hclose ν hνS hν ?_ ?_ f v r hr hboundary hv
    · intro i
      exact (hrest i).2.1.congr_fun (hei i) (hU i).measurableSet
    · intro i
      rw [← setIntegral_congr_fun (hU i).measurableSet (hei i)]
      exact (hrest i).2.2
  rw [← Lp.norm_sq_eq_integral_sq] at hb
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hb
end DifferentialGeometry
