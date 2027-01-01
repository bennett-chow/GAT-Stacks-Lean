import Continuation.DiracNativeApproximation.NormalDensity

/-! Approximation in any prescribed original normal ball, retaining all supplied coefficients. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance modelBorel : MeasurableSpace E4 := borel E4
private local instance modelBorelSpace : BorelSpace E4 := ⟨rfl⟩
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

include c in
/-- For the supplied original normal ball and coefficients, the actual Gaussian polynomial
integral tends to the original zeroth center value. -/
theorem tendsto_integral_normalPhase_polynomial :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (x : M) (R : ℝ), IsNormalDomain I M x (Metric.ball 0 R) →
    ∀ (g : ℕ → M → E) (N : ℕ),
    (∀ k ∈ Finset.range (N + 1), Continuous (g k)) →
    (∀ k ∈ Finset.range (N + 1), tsupport (g k) ⊆ riemannianExp I M x '' Metric.ball 0 R) →
    Tendsto (fun t : ℝ => ∫ y,
      ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
        Real.exp (-normalPhase (I := I) x (Metric.ball 0 R) y / (2 * t))) •
          ∑ k ∈ Finset.range (N + 1), t ^ k • g k y ∂s.metricVolume)
      (𝓝[>] 0) (𝓝 (g 0 x)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  dsimp only
  intro x R hn g N hg hgs
  have chart := exists_metricCoframe_normal_chart c x x R hn
  obtain ⟨e, hs, ht, hf, he, hei⟩ := chart
  have hR : 0 < R := by simpa only [Metric.mem_ball, dist_self] using hn.zero_mem
  have h0 : (0 : E4) ∈ e.source := by
    rw [hs]
    simpa only [Metric.mem_ball, dist_self] using hR
  have density := metricCoframe_normal_chart_density c x x e h0 hf he hei
  obtain ⟨hJ, hpos, hJ0, hmap⟩ := density
  have he0 : e 0 = x := by rw [hf, map_zero, riemannianExp_zero]
  have hphase : ContinuousOn (normalPhase (I := I) x (Metric.ball 0 R)) e.target := by
    rw [ht]
    exact (contMDiffOn_normalPhase hn).continuousOn
  have hφ (v : E4) (hv : v ∈ e.source) :
      normalPhase (I := I) x (Metric.ball 0 R) (e v) = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    have hv' : (((metricCoframe c x x).toContinuousLinearEquiv s.metric).symm v) ∈
        Metric.ball 0 R := by
      rw [Metric.mem_ball, dist_zero_right, norm_metricCoframe_symm]
      simpa only [hs, Metric.mem_ball, dist_zero_right] using hv
    rw [hf, normalPhase_riemannianExp hn hv', norm_metricCoframe_symm]
  have hlim := GaussianFourier.tendsto_integral_heatPolynomial_chart e s.metricVolume
    (DifferentialGeometry.Integral.Measure.normalizedParamDensity s.metric e)
    (normalPhase (I := I) x (Metric.ball 0 R)) h0 hJ (fun v hv => (hpos v hv).le)
    hJ0 hmap hphase hφ g N hg (fun _ _ => (isClosed_tsupport _).isCompact)
    (fun k hk => by rw [ht]; exact hgs k hk)
  simpa only [he0] using hlim

end Smoothability.SpinSpinCCompatibility
