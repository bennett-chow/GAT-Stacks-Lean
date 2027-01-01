import Continuation.DiracParametricVolume.FramedVolume
import Continuation.DiracNormalPhase.ActualPhase

/-! One common original phase and density chart family also carries its exact volume formula. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Append the original volume transport to the same normal, density and phase witnesses. -/
theorem exists_normal_density_phase_volume_charts :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ U : TopologicalSpace.Opens (M × M),
      (∀ x, (x, x) ∈ U) ∧
      (∀ x : M, TauCeti.Manifold.IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) ∧
      (∀ x : M, TauCeti.Manifold.riemannianExp I M x '' Metric.ball 0 (8 * ρ) =
        {y | (x, y) ∈ U}) ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : M × M => normalPhase (I := I) p.1 (Metric.ball 0 (8 * ρ)) p.2) U ∧
      (∀ x : M, normalPhase (I := I) x (Metric.ball 0 (8 * ρ)) x = 0) ∧
      (∀ p ∈ U, ‖TauCeti.Manifold.mgradient I
          (normalPhase (I := I) p.1 (Metric.ball 0 (8 * ρ))) p.2‖ ^ 2 =
        2 * normalPhase (I := I) p.1 (Metric.ball 0 (8 * ρ)) p.2) ∧
      ∀ a : M,
      ∃ χ : OpenPartialHomeomorph (M × E4) (M × M),
        χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) ∧
        χ.target = (U : Set (M × M)) ∩ ((c.cover a : Set M) ×ˢ Set.univ) ∧
        (∀ p, χ p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
          (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ χ χ.source ∧
        ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ χ.symm χ.target ∧
        ((c.cover a : Set M) ×ˢ Metric.closedBall 0 (4 * ρ) ⊆ χ.source) ∧
        (∀ q ∈ χ.target, (χ.symm q).1 = q.1) ∧
        (∀ x ∈ c.cover a, (x, x) ∈ χ.target ∧ χ.symm (x, x) = (x, 0)) ∧
        (∀ p ∈ χ.source,
          ((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2 ∈
            TauCeti.Manifold.expDomain I M p.1) ∧
        (∀ p ∈ χ.source, 0 < framedExponentialDensity c a p) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E4)) 𝓘(ℝ, ℝ) ∞
          (framedExponentialDensity c a) χ.source ∧
        (∀ x ∈ c.cover a, framedExponentialDensity c a (x, 0) = 1) ∧
        ∀ x ∈ c.cover a,
        let Φ := fun v => TauCeti.Manifold.riemannianExp I M x
          (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v)
        @Measure.map E4 M (borel E4) ‹MeasurableSpace M› Φ
          (((modelHaar (E := E4)).restrict (Metric.ball 0 (8 * ρ))).withDensity
            (fun v => ENNReal.ofReal (paramDensity s.metric Φ 0) *
              ENNReal.ofReal (framedExponentialDensity c a (x, v)))) =
          s.metricVolume.restrict {y | (x, y) ∈ U} := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, U, hdiag, hn, hi, hphase, hzero, heik, hcharts⟩ :=
    exists_normal_density_phase_charts c
  refine ⟨ρ, hρ, U, hdiag, hn, hi, hphase, hzero, heik, ?_⟩
  intro a
  obtain ⟨χ, hs, ht, hf, hsm, hinv, hmargin, hbase, hcenter, hdom, hpos, hJ, hJ₀⟩ := hcharts a
  refine ⟨χ, hs, ht, hf, hsm, hinv, hmargin, hbase, hcenter, hdom, hpos, hJ, hJ₀, ?_⟩
  intro x hx
  have hm := map_framedExponential_density_eq_metricVolume c a x ρ hρ χ hx hs hf hsm hinv
  have htarget : {y | (x, y) ∈ χ.target} = {y | (x, y) ∈ U} := by
    ext y
    rw [ht]
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true]
    exact and_iff_left hx
  simpa only [htarget] using hm

end Smoothability.SpinSpinCCompatibility
