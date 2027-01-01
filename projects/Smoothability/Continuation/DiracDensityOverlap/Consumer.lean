import Continuation.DiracDensityOverlap.All
import Continuation.DiracRadialDensity.ActualRadial

/-! A single actual normal-chart producer supplies the global scalar transport factor. -/

noncomputable section

open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

example :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ U : TopologicalSpace.Opens (M × M),
      ∃ χ : M → OpenPartialHomeomorph (M × E4) (M × M),
        (∀ a, (χ a).source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ)) ∧
        (∀ a, (χ a).target = (U : Set (M × M)) ∩ ((c.cover a : Set M) ×ˢ univ)) ∧
        (∀ a p, χ a p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
          (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) ∧
        (∀ a, ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ (χ a) (χ a).source) ∧
        (∀ a, ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ (χ a).symm (χ a).target) ∧
        (∀ x : M, TauCeti.Manifold.IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) ∧
        (∀ x : M, TauCeti.Manifold.riemannianExp I M x '' Metric.ball 0 (8 * ρ) =
          {y | (x, y) ∈ U}) ∧
        ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) U ∧
        ∃ J : M × M → ℝ,
          ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ J U ∧
          (∀ q ∈ U, 0 < J q) ∧
          (∀ x, (x, x) ∈ U ∧ J (x, x) = 1) ∧
          (∀ a q, q ∈ (χ a).target →
            J q = framedExponentialDensity c a ((χ a).symm q)) ∧
          ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun q => (Real.sqrt (J q))⁻¹) U ∧
          (∀ q ∈ U, 0 < (Real.sqrt (J q))⁻¹) ∧
          ∀ x, (Real.sqrt (J (x, x)))⁻¹ = 1 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, U, -, hn, hi, hphase, -, -, hcharts⟩ :=
    exists_normal_density_phase_volume_radial_charts c
  choose χ hs ht hf hχ hχi hmargin hb hcenter hdom hpos hJ hJ0 hvol hrad htime using hcharts
  obtain ⟨J, hJsmooth, hJpos, hJcenter, hJchart⟩ :=
    exists_normalized_normal_density c hρ U χ hs ht hf hχ hχi (fun q _ => hn q.1)
  have hroot : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun q => Real.sqrt (J q)) U := by
    intro q hq
    exact (Real.contDiffAt_sqrt (hJpos q hq).ne').contMDiffAt.comp_contMDiffWithinAt
      q (hJsmooth q hq)
  refine ⟨ρ, hρ, U, χ, hs, ht, hf, hχ, hχi, hn, hi, hphase, J,
    hJsmooth, hJpos, hJcenter, hJchart, ?_, ?_, ?_⟩
  · exact hroot.inv₀ (fun q hq => (Real.sqrt_pos.mpr (hJpos q hq)).ne')
  · intro q hq
    exact inv_pos.mpr (Real.sqrt_pos.mpr (hJpos q hq))
  · intro x
    rw [(hJcenter x).2, Real.sqrt_one, inv_one]

end Smoothability.SpinSpinCCompatibility
