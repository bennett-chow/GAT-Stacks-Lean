import Continuation.DiracNormalPhase.FramedLog

/-! The exact preimage of an original radial domain in a retained normal chart. -/

noncomputable section

open Bundle Set IndexTheory.Index TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Scalar contraction in the original framed chart agrees with the intrinsic radial curve. -/
theorem framedExponential_smul_eq_radialCurve :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a : M) (ρ : ℝ) (χ : OpenPartialHomeomorph (M × E4) (M × M)),
      χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      (∀ p, χ p = (p.1, riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ q ∈ χ.target, IsNormalDomain I M q.1 (Metric.ball 0 (8 * ρ))) →
      ∀ p ∈ χ.source, ∀ t : ℝ,
        χ (p.1, t • p.2) = ((χ p).1, riemannianExp I M (χ p).1
          (t • riemannianLog I M (χ p).1 (Metric.ball 0 (8 * ρ)) (χ p).2)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a ρ χ hs hf hn p hp t
  have hfirst (z : M × E4) : (χ z).1 = z.1 := congrArg Prod.fst (hf z)
  have hb (q : M × M) (hq : q ∈ χ.target) : (χ.symm q).1 = q.1 := by
    have hh := congrArg Prod.fst (χ.right_inv hq)
    rwa [hfirst] at hh
  have hq : χ p ∈ χ.target := χ.map_source hp
  have hlog := riemannianLog_eq_framed_inverse c a ρ χ hs hf hb (χ p) hq (hn _ hq)
  rw [χ.left_inv hp, hfirst p] at hlog
  rw [hfirst p, hlog, hf (p.1, t • p.2), map_smul]

/-- Pulling back the same open radial domain needs no further radius or neighborhood choice. -/
theorem framed_radial_preimage_isOpen_and_stable :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a : M) (ρ : ℝ) (χ : OpenPartialHomeomorph (M × E4) (M × M)),
      χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      (∀ p, χ p = (p.1, riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ q ∈ χ.target, IsNormalDomain I M q.1 (Metric.ball 0 (8 * ρ))) →
      ∀ {W : Set (M × M)}, IsOpen W →
      (∀ q ∈ W, ∀ t ∈ Icc (0 : ℝ) 1,
        (q.1, riemannianExp I M q.1
          (t • riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)) ∈ W) →
      let D := χ.source ∩ χ ⁻¹' W
      IsOpen D ∧ ∀ p ∈ D, ∀ t ∈ Icc (0 : ℝ) 1, (p.1, t • p.2) ∈ D := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a ρ χ hs hf hn W hW hstar
  refine ⟨χ.continuousOn.isOpen_inter_preimage χ.open_source hW, ?_⟩
  intro p hp t ht
  have hps : p.1 ∈ (c.cover a : Set M) ∧ p.2 ∈ Metric.ball 0 (8 * ρ) := by
    simpa only [hs, mem_prod] using hp.1
  refine ⟨?_, ?_⟩
  · rw [hs]
    refine ⟨hps.1, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc
      t * ‖p.2‖ ≤ 1 * ‖p.2‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg p.2)
      _ < 8 * ρ := by simpa only [one_mul, Metric.mem_ball, dist_zero_right] using hps.2
  · change χ (p.1, t • p.2) ∈ W
    rw [framedExponential_smul_eq_radialCurve c a ρ χ hs hf hn p hp.1 t]
    exact hstar (χ p) hp.2 t ht

end Smoothability.SpinSpinCCompatibility
