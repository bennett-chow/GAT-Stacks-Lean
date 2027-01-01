import Continuation.DiracParametricVolume.ActualVolume
import Continuation.DiracRadialDensity.FramedRadial

/-! The same original volume and phase charts satisfy the normalized density radial equation. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- One original chart family simultaneously carries phase, volume and radial density laws. -/
theorem exists_normal_density_phase_volume_radial_charts :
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
        (∀ x ∈ c.cover a,
        let Φ := fun v => TauCeti.Manifold.riemannianExp I M x
          (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v)
        @Measure.map E4 M (borel E4) ‹MeasurableSpace M› Φ
          (((modelHaar (E := E4)).restrict (Metric.ball 0 (8 * ρ))).withDensity
            (fun v => ENNReal.ofReal (paramDensity s.metric Φ 0) *
              ENNReal.ofReal (framedExponentialDensity c a (x, v)))) =
          s.metricVolume.restrict {y | (x, y) ∈ U}) ∧
        (∀ x ∈ c.cover a, ∀ v ∈ Metric.ball 0 (8 * ρ),
          fderiv ℝ (fun w => framedExponentialDensity c a (x, w)) v v =
            (TauCeti.Manifold.laplaceBeltrami I
              (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
              (TauCeti.Manifold.riemannianExp I M x
                (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v)) - 4) *
              framedExponentialDensity c a (x, v)) ∧
        ∀ x ∈ c.cover a, ∀ (v : E4) (t : ℝ), t • v ∈ Metric.ball 0 (8 * ρ) →
          t * deriv (fun r : ℝ => framedExponentialDensity c a (x, r • v)) t =
            (TauCeti.Manifold.laplaceBeltrami I
              (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
              (TauCeti.Manifold.riemannianExp I M x
                (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm (t • v))) - 4) *
              framedExponentialDensity c a (x, t • v) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, U, hdiag, hn, hi, hphase, hzero, heik, hcharts⟩ :=
    exists_normal_density_phase_volume_charts c
  refine ⟨ρ, hρ, U, hdiag, hn, hi, hphase, hzero, heik, ?_⟩
  intro a
  obtain ⟨χ, hs, ht, hf, hsm, hinv, hmargin, hbase, hcenter, hdom, hpos, hJ, hJ₀, hvol⟩ :=
    hcharts a
  have hrad := fun x hx v hv =>
    fderiv_framedExponentialDensity_radial c a x ρ χ hx hs hf hsm hinv (hn x) v hv
  refine ⟨χ, hs, ht, hf, hsm, hinv, hmargin, hbase, hcenter, hdom, hpos, hJ, hJ₀,
    hvol, hrad, ?_⟩
  intro x hx v t htv
  have hp : (x, t • v) ∈ χ.source := by rw [hs]; exact ⟨hx, htv⟩
  have hd : DifferentiableAt ℝ (fun w => framedExponentialDensity c a (x, w)) (t • v) :=
    (((hJ.contMDiffAt (χ.open_source.mem_nhds hp)).comp (t • v)
      (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt).differentiableAt (by simp)
  have hline : HasDerivAt (fun r : ℝ => r • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have hder : HasDerivAt (fun r : ℝ => framedExponentialDensity c a (x, r • v))
      (fderiv ℝ (fun w => framedExponentialDensity c a (x, w)) (t • v) v) t := by
    simpa only [Function.comp_apply] using! hd.hasFDerivAt.comp_hasDerivAt t hline
  rw [hder.deriv]
  simpa only [map_smul, smul_eq_mul] using hrad x hx (t • v) htv

end Smoothability.SpinSpinCCompatibility
