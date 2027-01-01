/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp.Basic
import DifferentialGeometry.Analysis.Sobolev.WithBoundary.Intrinsic.EquivalenceReverse
import DifferentialGeometry.Analysis.Integration.L2Convergence

/-! Metric L2 weak-gradient closedness without global compactness. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Canonical intrinsic weak gradients survive metric L2 convergence on a possibly
noncompact manifold. Compactness is required only of the test vector fields. -/
theorem HasWeakRiemannianGradLp.of_metricL2_limit_noncompact [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {f : ℕ → M → ℝ} {u : M → ℝ}
    (V : ℕ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {G : ∀ x : M, TangentSpace I x}
    (hf : ∀ n, MemLp (f n) 2 (riemannianVolumeMeasure I M g))
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hweak : ∀ n, HasWeakRiemannianGradLp g (f n) (fun x => V n x))
    (hpoint : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun n => V n x) atTop (𝓝 (G x)))
    (hscalar : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0))
    (hmetric : Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (V n x - G x) (V n x - G x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0)) :
    HasWeakRiemannianGradLp g u G := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hpair (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      AEStronglyMeasurable (fun x => g.inner x (G x) (X x)) μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hweak n).1 X)
    filter_upwards [hpoint] with x hx
    exact (((g.inner x).continuous.clm_apply continuous_const).tendsto (G x)).comp hx
  refine ⟨hpair, fun X hX => ?_⟩
  have hXcont : Continuous (fun x => Real.sqrt (g.inner x (X x) (X x))) :=
    Real.continuous_sqrt.comp (TangentBundle.continuous_g_inner_of_smooth_sections g X X)
  let K := tsupport X
  have hK : IsCompact K := hX
  have hXzero {x : M} (hx : x ∉ K) : X x = 0 := by
    by_contra hn
    exact hx (subset_tsupport X hn)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hXcont.continuousOn
  let C := max C₀ 0
  have hC (x : M) : Real.sqrt (g.inner x (X x) (X x)) ≤ C := by
    by_cases hx : x ∈ K
    · exact (le_abs_self _).trans ((hC₀ x hx).trans (le_max_left _ _))
    · rw [hXzero hx, map_zero, Real.sqrt_zero]
      exact le_max_right _ _
  have hpairsupp (n : ℕ) : Function.support
      (fun x => g.inner x (V n x) (X x) - g.inner x (G x) (X x)) ⊆ K := by
    intro x hx
    by_contra hn
    exact hx (by dsimp only; rw [hXzero hn, map_zero, map_zero, sub_self])
  have hpair2 : Tendsto (fun n => eLpNorm
      (fun x => g.inner x (V n x) (X x) - g.inner x (G x) (X x)) 2 μ) atTop (𝓝 0) := by
    have hboundlim : Tendsto (fun n => ENNReal.ofReal C * eLpNorm (fun x => Real.sqrt
        (g.inner x (V n x - G x) (V n x - G x))) 2 μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hmetric (Or.inr ENNReal.ofReal_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hboundlim
      (fun _ => bot_le)
    intro n
    have htarget : AEStronglyMeasurable
        (fun x => g.inner x (V n x) (X x) - g.inner x (G x) (X x)) μ :=
      ((hweak n).1 X).sub (hpair X)
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul htarget
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have heq : g.inner x (V n x) (X x) - g.inner x (G x) (X x) =
        g.inner x (V n x - G x) (X x) := by rw [map_sub, sub_apply]
    rw [heq]
    calc
      |g.inner x (V n x - G x) (X x)| ≤
          Real.sqrt (g.inner x (V n x - G x) (V n x - G x)) *
            Real.sqrt (g.inner x (X x) (X x)) :=
        EquivalenceReverse.abs_g_inner_le_sqrt_mul_sqrt g x (V n x - G x) (X x)
      _ ≤ Real.sqrt (g.inner x (V n x - G x) (V n x - G x)) * C := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        exact hC x
      _ = C * Real.sqrt (g.inner x (V n x - G x) (V n x - G x)) := mul_comm _ _
  let : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hrestrict (n : ℕ) (p : ℝ≥0∞) :
      eLpNorm (fun x => g.inner x (V n x) (X x) - g.inner x (G x) (X x)) p
        (μ.restrict K) =
      eLpNorm (fun x => g.inner x (V n x) (X x) - g.inner x (G x) (X x)) p μ :=
    eLpNorm_restrict_eq_of_support_subset (((hweak n).1 X).sub (hpair X)) (hpairsupp n)
  have hpair1r := Integration.tendsto_eLpNorm_one_of_two
    (μ := μ.restrict K)
    (f := fun n x => g.inner x (V n x) (X x) - g.inner x (G x) (X x))
    (fun n => (((hweak n).1 X).sub (hpair X)).restrict (s := K))
    (by simpa only [hrestrict] using hpair2)
  have hpair1 : Tendsto (fun n => eLpNorm
      (fun x => g.inner x (V n x) (X x) - g.inner x (G x) (X x)) 1 μ) atTop (𝓝 0) := by
    simpa only [hrestrict] using hpair1r
  have hleft : Tendsto (fun n => ∫ x, g.inner x (V n x) (X x) ∂μ) atTop
      (𝓝 (∫ x, g.inner x (G x) (X x) ∂μ)) :=
    tendsto_integral_of_L1' _ (Eventually.of_forall fun n =>
      Continuous.integrable_of_hasCompactSupport
        (TangentBundle.continuous_g_inner_of_smooth_sections g (V n) X)
        (hX.mono' (by
          intro x hx
          by_contra hn
          exact hx (by dsimp only; rw [hXzero hn, map_zero])))) hpair1
  have hdiv : MemLp (divergenceG g X) 2 μ :=
    (divergence_g_contMDiff g X).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_divergence_g g hX)
  have hright := (Integration.tendsto_integral_mul_of_eLpNorm_two hf hu hdiv hscalar).neg
  have heq : (fun n => ∫ x, g.inner x (V n x) (X x) ∂μ) =
      (fun n => -(∫ x, f n x * divergenceG g X x ∂μ)) :=
    funext fun n => (hweak n).pairing_eq X hX
  rw [← heq] at hright
  exact tendsto_nhds_unique hleft hright

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
