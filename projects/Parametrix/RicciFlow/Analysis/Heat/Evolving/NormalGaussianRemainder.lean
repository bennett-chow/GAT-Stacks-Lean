/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalSeededResolventSeries
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectedKernel

/-!
# The existing corrected kernel has the actual Gaussian remainder

The original finite parametrix is reordered into later-endpoint-first form
and zero-truncated only outside the closed carrier and positive-gap domain.
The diagonal singularity does not require a pointwise bound on the seed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open HeatKernel
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

variable [PreconnectedSpace M] [NeZero (Module.finrank ℝ E)]

/-- The existing heat potential of the original residual resolvent is the
genuine seeded spacetime convolution. Both causal time cuts are proved. -/
theorem NormalParametrixAtlas.heatPotential_resolvent_eq_spacetime
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) {s t : ℝ}
    (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (x y : M) (hst : s < t) :
    d.heatPotential b g (fun _ _ => 0) N s t (fun r v =>
      normalResidualResolvent q g (fun _ _ => 0)
        d.coefficients d.domain d.radius N a z (r, v) (s, y)) x =
      ∫ v, normalSeedKernelOnSlab g d.coefficients d.domain d.radius N a z (t, x) v *
        normalResidualResolvent q g (fun _ _ => 0) d.coefficients d.domain d.radius N a z v (s, y)
          ∂riemannianSpacetimeMeasure q g a z := by
  let P := normalSeedKernelOnSlab g d.coefficients d.domain d.radius N a z
  let F (v : ℝ × M) :=
    normalResidualResolvent q g (fun _ _ => 0) d.coefficients d.domain d.radius N a z v (s, y)
  have hi := (d.seededResolvent_eq_correctionSeries b q g hJ₀ hJ hg hN hKJ hJJ₀ hs ht x y).1
  symm
  rw [integral_riemannianSpacetimeMeasure q g hJ₀ hg (hKJ.trans hJJ₀) _ hi]
  change (∫ r in Icc a z, ∫ w, P (t, x) (r, w) * F (r, w)
    ∂riemannianVolumeMeasure (I := I) (M := M) (g r)) = _
  have hsub : Ioo s t ⊆ Icc a z := fun r hr => ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩
  calc
    _ = ∫ r in Ioo s t, ∫ w, P (t, x) (r, w) * F (r, w)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g r) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub
      intro r hr
      have hz (w : M) : P (t, x) (r, w) * F (r, w) = 0 := by
        by_cases hsr : s < r
        · have htr : t ≤ r := by
            by_contra h
            exact hr.2 ⟨hsr, lt_of_not_ge h⟩
          rw [show P (t, x) (r, w) = 0 from normalSeedKernelOnSlab_causal
            g d.coefficients d.domain d.radius N a z (t, x) (r, w) htr, zero_mul]
        · rw [show F (r, w) = 0 from normalResidualResolvent_causal q g (fun _ _ => 0)
            d.coefficients d.domain d.radius N a z (r, w) (s, y) (le_of_not_gt hsr), mul_zero]
      simp_rw [hz]
      exact integral_zero _ _
    _ = ∫ r in Ioo s t, ∫ w, normalParametrix g d.coefficients d.domain d.radius N r
        (t, w, x) * F (r, w) ∂riemannianVolumeMeasure (I := I) (M := M) (g r) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      apply integral_congr_ae
      exact Eventually.of_forall (fun w => congrArg (fun k : ℝ => k * F (r, w))
        (normalSeedKernelOnSlab_eq g d.coefficients d.domain d.radius N (t, x) (r, w)
          ht (hsub hr) hr.2))
    _ = _ := by
      rw [heatPotential, intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo]
      rfl

/-- The previously constructed corrected kernel, not a newly defined kernel,
has the fixed-width Gaussian remainder supplied by its actual alternating
correction series. The constants are uniform over both endpoint faces. -/
theorem NormalParametrixAtlas.correctedKernel_gaussian_remainder
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) (haz : a < z) :
    ∃ B ≥ 1, ∃ c > 0, ∃ A ≥ 1, ∀ s t : ℝ,
      a ≤ s → s < t → t ≤ z → ∀ x y : M,
      ‖d.correctedKernel b q g (fun _ _ => 0) N a z s (t, y, x) -
        normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)‖ ≤
          B * (A * B * 2 ^ ((Module.finrank ℝ E : ℝ) / 2)) *
            Real.exp ((A * B * 2 ^ ((Module.finrank ℝ E : ℝ) / 2)) * (z - a) ^ (N + 1)) *
              (t - s) ^ (N + 1) * riemannianGaussian q (2 * c) (t - s) x y := by
  obtain ⟨B, hB, c, hc, A, hA, hb, _hu⟩ :=
    d.seededCorrectionSeries_gaussian b q g hJ₀ hJ hg hN hKJ hJJ₀ haz
  refine ⟨B, hB, c, hc, A, hA, fun s t has hst htz x y => ?_⟩
  have hs : s ∈ Icc a z := ⟨has, hst.le.trans htz⟩
  have ht : t ∈ Icc a z := ⟨has.trans hst.le, htz⟩
  have hpot := d.heatPotential_resolvent_eq_spacetime b q g hJ₀ hJ hg hN hKJ hJJ₀ hs ht x y hst
  have hseries := (d.seededResolvent_eq_correctionSeries b q g hJ₀ hJ hg hN hKJ hJJ₀ hs ht x y).2
  simp only [correctedKernel, add_sub_cancel_left]
  rw [hpot, hseries]
  exact (hb ((s, t), (x, y)) has hst htz).2.2

end HeatParametrix
