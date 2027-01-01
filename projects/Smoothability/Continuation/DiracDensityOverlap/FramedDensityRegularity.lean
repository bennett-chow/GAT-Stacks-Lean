import Continuation.DiracNormalDensity.ActualDensity

/-! Regularity and normalization of the original density for any supplied framed chart. -/

noncomputable section
open Bundle Set IndexTheory.Index DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

private theorem framedExponentialDensity_slice
    (a : M) {ρ : ℝ} (hρ : 0 < ρ)
    (χ : OpenPartialHomeomorph (M × E4) (M × M))
    (hs : χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ))
    (hf : let _ : RiemannianBundle (TangentSpace I : M → Type) :=
        ⟨s.metric.toRiemannianMetric⟩
      ∀ p : M × E4, χ p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) :
    (∀ p ∈ χ.source, (χ p).1 = p.1) ∧
    (∀ x ∈ c.cover a, (x, (0 : E4)) ∈ χ.source) ∧
    MapsTo (fun p : M × E4 => (p.1, (0 : E4))) χ.source χ.source ∧
    ∀ p : M × E4, framedExponentialDensity c a p =
      normalizedParamDensity s.metric (fun v => (χ (p.1, v)).2) p.2 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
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
  refine ⟨hb, hzero, hz, ?_⟩
  intro p
  rw [hslice]
  rfl

/-- The same normalized framed exponential density is jointly smooth on the supplied source. -/
theorem contMDiffOn_framedExponentialDensity
    (a : M) {ρ : ℝ} (hρ : 0 < ρ)
    (χ : OpenPartialHomeomorph (M × E4) (M × M))
    (hs : χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ))
    (hf : let _ : RiemannianBundle (TangentSpace I : M → Type) :=
        ⟨s.metric.toRiemannianMetric⟩
      ∀ p : M × E4, χ p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2)))
    (hsm : ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ χ χ.source)
    (hsmInv : ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ χ.symm χ.target) :
    ContMDiffOn (I.prod 𝓘(ℝ, E4)) 𝓘(ℝ, ℝ) ∞
      (framedExponentialDensity c a) χ.source := by
  obtain ⟨hb, -, hz, hJ⟩ := framedExponentialDensity_slice c a hρ χ hs hf
  exact (contMDiffOn_normalizedParamDensity_slice s.metric χ hb hsm hsmInv hz).congr
    (fun p _ => hJ p)

/-- The original normalized density is positive at every point of the supplied source. -/
theorem framedExponentialDensity_pos
    (a : M) {ρ : ℝ} (hρ : 0 < ρ)
    (χ : OpenPartialHomeomorph (M × E4) (M × M))
    (hs : χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ))
    (hf : let _ : RiemannianBundle (TangentSpace I : M → Type) :=
        ⟨s.metric.toRiemannianMetric⟩
      ∀ p : M × E4, χ p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2)))
    (hsm : ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ χ χ.source)
    (hsmInv : ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ χ.symm χ.target)
    {p : M × E4} (hp : p ∈ χ.source) : 0 < framedExponentialDensity c a p := by
  obtain ⟨hb, -, hz, hJ⟩ := framedExponentialDensity_slice c a hρ χ hs hf
  rw [hJ]
  exact normalizedParamDensity_pos s.metric _
    (paramDensity_slice_pos s.metric χ hb hsm hsmInv hp)
    (paramDensity_slice_pos s.metric χ hb hsm hsmInv (hz hp))

/-- Normalization by the actual center density gives one at every center in the cover. -/
theorem framedExponentialDensity_center
    (a : M) {ρ : ℝ} (hρ : 0 < ρ)
    (χ : OpenPartialHomeomorph (M × E4) (M × M))
    (hs : χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ))
    (hf : let _ : RiemannianBundle (TangentSpace I : M → Type) :=
        ⟨s.metric.toRiemannianMetric⟩
      ∀ p : M × E4, χ p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2)))
    (hsm : ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ χ χ.source)
    (hsmInv : ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ χ.symm χ.target)
    {x : M} (hx : x ∈ c.cover a) : framedExponentialDensity c a (x, 0) = 1 := by
  obtain ⟨hb, hzero, -, hJ⟩ := framedExponentialDensity_slice c a hρ χ hs hf
  rw [hJ]
  exact normalizedParamDensity_zero s.metric _
    (paramDensity_slice_pos s.metric χ hb hsm hsmInv (hzero x hx)).ne'

end Smoothability.SpinSpinCCompatibility
