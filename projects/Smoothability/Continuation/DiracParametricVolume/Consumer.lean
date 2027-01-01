import Continuation.DiracParametricVolume.All

/-! The actual normal neighborhood volume is the integral of the same normalized density,
with its original center factor and common phase-chart radius. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)
private local instance : MeasurableSpace E4 := borel E4
private local instance : BorelSpace E4 := ⟨rfl⟩

example :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ U : TopologicalSpace.Opens (M × M), (∀ x, (x, x) ∈ U) ∧
      ∀ a x : M, x ∈ c.cover a →
      let Φ := fun v => TauCeti.Manifold.riemannianExp I M x
        (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v)
      s.metricVolume {y | (x, y) ∈ U} =
        ∫⁻ v in Metric.ball 0 (8 * ρ), ENNReal.ofReal (paramDensity s.metric Φ 0) *
          ENNReal.ofReal (framedExponentialDensity c a (x, v)) ∂(modelHaar (E := E4)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, U, hdiag, -, -, -, -, -, hcharts⟩ :=
    exists_normal_density_phase_volume_charts c
  refine ⟨ρ, hρ, U, hdiag, ?_⟩
  intro a x hx
  dsimp only
  let Φ := fun v => TauCeti.Manifold.riemannianExp I M x
    (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v)
  obtain ⟨χ, hs, -, hf, hsm, -, -, -, -, -, -, -, -, hvolume⟩ := hcharts a
  have hb : ∀ p ∈ χ.source, (χ p).1 = p.1 := fun p _ => congrArg Prod.fst (hf p)
  let ψ := χ.slice hb x
  have hsource : ψ.source = Metric.ball 0 (8 * ρ) := by
    ext v
    change (x, v) ∈ χ.source ↔ _
    rw [hs]
    exact and_iff_right hx
  have hformula : (ψ : E4 → M) = Φ := by
    funext v
    exact congrArg Prod.snd (hf (x, v))
  have hcont : ContinuousOn Φ (Metric.ball 0 (8 * ρ)) := by
    rw [← hsource, ← hformula]
    exact (χ.contMDiffOn_slice hb hsm x).continuousOn
  let d : E4 → ℝ≥0∞ := fun v => ENNReal.ofReal (paramDensity s.metric Φ 0) *
    ENNReal.ofReal (framedExponentialDensity c a (x, v))
  let μ := ((modelHaar (E := E4)).restrict (Metric.ball 0 (8 * ρ))).withDensity d
  have hmeas : @AEMeasurable E4 M ‹MeasurableSpace M› (borel E4) Φ μ := by
    dsimp only [μ]
    rw [← restrict_withDensity measurableSet_ball]
    exact hcont.aemeasurable measurableSet_ball
  have hm := congrArg (fun ν : Measure M => ν univ) (hvolume x hx)
  change @Measure.map E4 M (borel E4) ‹MeasurableSpace M› Φ μ univ =
    s.metricVolume.restrict {y | (x, y) ∈ U} univ at hm
  rw [Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hm
  change s.metricVolume {y | (x, y) ∈ U} = ∫⁻ v in Metric.ball 0 (8 * ρ), d v
    ∂(modelHaar (E := E4))
  rw [← hm]
  change (((modelHaar (E := E4)).restrict (Metric.ball 0 (8 * ρ))).withDensity d) univ = _
  rw [withDensity_apply d MeasurableSet.univ, setLIntegral_univ]

end Smoothability.SpinSpinCCompatibility
