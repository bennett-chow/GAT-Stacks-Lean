import Continuation.DiracGaussianApproximation.ChartLimit
import Continuation.DiracGaussianNormalization.FramedVolume
import Continuation.DiracNormalPhase.ActualPhase

/-! Heat approximation in the original framed exponential chart and original metric volume. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index TauCeti.Manifold
open scoped Manifold ContDiff Topology ENNReal
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance modelBorel : MeasurableSpace E4 := borel E4
private local instance modelBorelSpace : BorelSpace E4 := ⟨rfl⟩
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The genuine four-dimensional Gaussian polynomial converges in the original metric measure.
All chart, phase, density and coefficient conditions concern the same supplied exponential map. -/
theorem tendsto_integral_normalPhase_polynomial_framed :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a x : M) (ρ : ℝ), 0 < ρ →
    ∀ (χ : OpenPartialHomeomorph (M × E4) (M × M)), x ∈ c.cover a →
    χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
    (∀ p, χ p = (p.1, riemannianExp I M p.1
      (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
    ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ χ χ.source →
    ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ χ.symm χ.target →
    IsNormalDomain I M x (Metric.ball 0 (8 * ρ)) →
    (∀ y, (x, y) ∈ χ.target → y ∈ riemannianExp I M x '' Metric.ball 0 (8 * ρ)) →
    (∀ v, (x, v) ∈ χ.source → 0 < framedExponentialDensity c a (x, v)) →
    ContinuousOn (framedExponentialDensity c a) χ.source →
    framedExponentialDensity c a (x, 0) = 1 →
    ∀ (g : ℕ → M → E) (N : ℕ),
    (∀ k ∈ Finset.range (N + 1), Continuous (g k)) →
    (∀ k ∈ Finset.range (N + 1), HasCompactSupport (g k)) →
    (∀ k ∈ Finset.range (N + 1), tsupport (g k) ⊆ {y | (x, y) ∈ χ.target}) →
    Tendsto (fun t : ℝ => ∫ y,
      ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
        Real.exp (-normalPhase (I := I) x (Metric.ball 0 (8 * ρ)) y / (2 * t))) •
          ∑ k ∈ Finset.range (N + 1), t ^ k • g k y ∂s.metricVolume)
      (𝓝[>] 0) (𝓝 (g 0 x)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  dsimp only
  intro a x ρ hρ χ hx hs hf hχ hχi hn hi hpos hJ hJ0 g N hg hgc hgs
  have hb : ∀ p ∈ χ.source, (χ p).1 = p.1 := fun p _ => congrArg Prod.fst (hf p)
  let e := χ.slice hb x
  let J := fun v => framedExponentialDensity c a (x, v)
  have hsource : e.source = Metric.ball (0 : E4) (8 * ρ) := by
    ext v
    change (x, v) ∈ χ.source ↔ _
    rw [hs]
    exact and_iff_right hx
  have hformula (v : E4) : e v = riemannianExp I M x
      (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v) :=
    congrArg Prod.snd (hf (x, v))
  have hzero : (0 : E4) ∈ e.source := by
    rw [hsource]
    simpa only [Metric.mem_ball, dist_self] using mul_pos (by norm_num : (0 : ℝ) < 8) hρ
  have he0 : e 0 = x := by rw [hformula, map_zero, riemannianExp_zero]
  have hmap := map_framedExponential_normalizedDensity_eq_metricVolume
    c a x ρ hρ χ hx hs hf hχ hχi
  have hmap' : Measure.map e ((volume.restrict e.source).withDensity
      (fun v => ENNReal.ofReal (J v))) = s.metricVolume.restrict e.target := by
    simpa only [hsource, show (e : E4 → M) = _ from funext hformula, J,
      e, OpenPartialHomeomorph.slice_target] using hmap
  have hJc : ContinuousOn J e.source :=
    hJ.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hv => hv)
  have hphase : ContinuousOn (normalPhase (I := I) x (Metric.ball 0 (8 * ρ))) e.target :=
    (contMDiffOn_normalPhase hn).continuousOn.mono hi
  have hφ (v : E4) (hv : v ∈ e.source) :
      normalPhase (I := I) x (Metric.ball 0 (8 * ρ)) (e v) = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    have hv' : (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v) ∈
        Metric.ball 0 (8 * ρ) := by
      rw [Metric.mem_ball, dist_zero_right, norm_metricCoframe_symm]
      simpa only [hsource, Metric.mem_ball, dist_zero_right] using hv
    rw [hformula, normalPhase_riemannianExp hn hv', norm_metricCoframe_symm]
  have hlim := GaussianFourier.tendsto_integral_heatPolynomial_chart e s.metricVolume J
    (normalPhase (I := I) x (Metric.ball 0 (8 * ρ))) hzero hJc
    (fun v hv => (hpos v hv).le) hJ0 hmap' hphase hφ g N hg hgc hgs
  simpa only [he0] using hlim

end Smoothability.SpinSpinCCompatibility
