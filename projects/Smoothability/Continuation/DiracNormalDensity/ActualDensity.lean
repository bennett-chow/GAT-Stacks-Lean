import Continuation.DiracNormalDensity.NormalizedDensity
import Continuation.DiracNormalGeometry.FramedExponential

/-! Positive normalized density of the original framed Riemannian exponential charts. -/
noncomputable section
open Bundle Set IndexTheory.Index DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The original exponential's Gram density, divided by its actual value at the center. -/
def framedExponentialDensity (a : M) (p : M × E4) : ℝ :=
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  normalizedParamDensity s.metric
    (fun v => TauCeti.Manifold.riemannianExp I M p.1
      (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm v)) p.2

variable [I.Boundaryless] [CompactSpace M] [T2Space M] [Nonempty M]

/-- One common original exponential chart family has positive jointly smooth normalized
metric density. All chart, margin, inverse and exponential-domain laws refer to these same maps. -/
theorem exists_framed_exponential_density_charts :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ U : TopologicalSpace.Opens (M × M),
      (∀ x, (x, x) ∈ U) ∧ ∀ a : M,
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
        ∀ x ∈ c.cover a, framedExponentialDensity c a (x, 0) = 1 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, U, hdiag, hcharts⟩ := exists_framed_diagonalExponential_charts c
  refine ⟨ρ, hρ, U, hdiag, ?_⟩
  intro a
  obtain ⟨χ, hs, ht, hf, hsm, hsmInv, hmargin, hbase, hcenter, hdom⟩ := hcharts a
  have hb : ∀ p ∈ χ.source, (χ p).1 = p.1 := fun p _ => congrArg Prod.fst (hf p)
  have hzero (x : M) (hx : x ∈ c.cover a) : (x, (0 : E4)) ∈ χ.source := by
    rw [hs]
    exact ⟨hx, by simpa only [Metric.mem_ball, dist_self] using mul_pos (by norm_num) hρ⟩
  have hz : MapsTo (fun p : M × E4 => (p.1, (0 : E4))) χ.source χ.source := by
    intro p hp
    exact hzero p.1 ((hs ▸ hp).1)
  have hslice (x : M) : (fun v => (χ (x, v)).2) =
      (fun v => TauCeti.Manifold.riemannianExp I M x
        (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v)) := by
    funext v
    exact congrArg Prod.snd (hf (x, v))
  have hJ (p : M × E4) : framedExponentialDensity c a p =
      normalizedParamDensity s.metric (fun v => (χ (p.1, v)).2) p.2 := by
    rw [hslice]
    rfl
  refine ⟨χ, hs, ht, hf, hsm, hsmInv, hmargin, hbase, hcenter, hdom, ?_, ?_, ?_⟩
  · intro p hp
    rw [hJ]
    exact normalizedParamDensity_pos s.metric _
      (paramDensity_slice_pos s.metric χ hb hsm hsmInv hp)
      (paramDensity_slice_pos s.metric χ hb hsm hsmInv (hz hp))
  · exact (contMDiffOn_normalizedParamDensity_slice s.metric χ hb hsm hsmInv hz).congr
      (fun p _ => hJ p)
  · intro x hx
    rw [hJ]
    exact normalizedParamDensity_zero s.metric _
      (paramDensity_slice_pos s.metric χ hb hsm hsmInv (hzero x hx)).ne'

end Smoothability.SpinSpinCCompatibility
