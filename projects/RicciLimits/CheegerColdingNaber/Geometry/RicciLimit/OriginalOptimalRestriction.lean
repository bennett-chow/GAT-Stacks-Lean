/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalRadiusLipschitz
import CheegerColdingNaber.Geometry.Metric.IntrinsicSharpLimitRestriction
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

/-- Every actual uniform limit of centered original B8 harmonic data has
optimal restriction Lipschitz constant one. The ambient bound may be larger;
no energy convergence or original pointwise gradient estimate is assumed. -/
theorem optimal_restriction_of_original_harmonic_uniform_limit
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
    {F : Z → ℝ} {A : ℝ≥0} (hF : LipschitzWith A F)
    (S : TopologicalSpace.NonemptyCompacts Z)
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (range (e i)) (S : Set Z))
      atTop (𝓝 0))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1,
        |u i x - u i (o i) - F (e i x)| < ε) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ i, IntegrableOn (fun x => (normGradSqFun (g i) (u i) x - 1) ^ 2)
      (riemannianBallOf (g i) (o i) 8) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i, (∫ x in riemannianBallOf (g i) (o i) 8,
      (normGradSqFun (g i) (u i) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 8)) →
    LipschitzOnWith 1 F (S : Set Z) ∧
      ∀ K : ℝ≥0, LipschitzOnWith K F (S : Set Z) → 1 ≤ (K : ℝ) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hGi hG
  obtain ⟨C, hC, hLip⟩ := exists_original_radius_lipschitz_constants M g hg o hn
    (fun _ => 4) (fun _ => by norm_num) κ hκ hκzero
    (by norm_num at hRic ⊢; exact hRic) u
    (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using hu)
    (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using hharm)
    (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using hGi)
    (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using hG)
  have hsharp : LipschitzOnWith 1 F (S : Set Z) := by
    apply lipschitzOnWith_of_intrinsic_uniform_limit M g hg o (fun _ => 1)
      (fun i x => u i x - u i (o i)) _ hC _ e he hF S hHaus hclose
    · intro i
      apply ((hu i).continuousOn.sub continuousOn_const).mono
      intro x hx
      exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (by norm_num : (0 : ℝ) ≤ 1) |>.mpr (by norm_num : (1 : ℝ) < 8))
    · intro i x y hx hy
      rw [edist_sub_right]
      exact hLip i x y (by simpa using hx) (by simpa using hy)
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
  refine ⟨hsharp, ?_⟩
  intro K hK
  apply one_le_lipschitzOn_of_original_harmonic_uniform_limit M g hg o hn δ
    (fun i => (hκ i).trans (hκδ i)) hδzero (fun i => (hrest i).1)
    (fun i x => u i x - u i (o i)) (fun i => (hc i).1)
    (fun i x hx => ((hc i).2 x hx).2.trans (hharm i x (hsub i hx)))
    e he hF S hK hHaus hclose
  · intro i
    exact (hrest i).2.1.congr_fun (hei i) (hU i).measurableSet
  · intro i
    rw [← setIntegral_congr_fun (hU i).measurableSet (hei i)]
    exact (hrest i).2.2
end DifferentialGeometry
