import Continuation.DiracNormalPhase.NormalBallBridge
import Continuation.DiracNormalPhase.Phase

/-! The genuine logarithm agrees with the retained framed inverse on its exact target. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- On the same target, the original normal-ball logarithm equals the actual framed inverse. -/
theorem riemannianLog_eq_framed_inverse :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a : M) (ρ : ℝ) (χ : OpenPartialHomeomorph (M × E4) (M × M)),
      χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      (∀ p, χ p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ p ∈ χ.target, (χ.symm p).1 = p.1) →
      ∀ p ∈ χ.target,
        TauCeti.Manifold.IsNormalDomain I M p.1 (Metric.ball 0 (8 * ρ)) →
        TauCeti.Manifold.riemannianLog I M p.1 (Metric.ball 0 (8 * ρ)) p.2 =
          ((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm (χ.symm p).2 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a ρ χ hs hf hb p hp hn
  have hinv : χ.symm p = (p.1, (χ.symm p).2) := Prod.ext (hb p hp) rfl
  have hsource : χ.symm p ∈ χ.source := χ.symm.map_source hp
  rw [hs] at hsource
  have hv : ((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm
      (χ.symm p).2 ∈ Metric.ball 0 (8 * ρ) := by
    rw [Metric.mem_ball, dist_zero_right, norm_metricCoframe_symm]
    simpa only [Metric.mem_ball, dist_zero_right] using hsource.2
  have hexp : TauCeti.Manifold.riemannianExp I M p.1
      (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm (χ.symm p).2) =
        p.2 := by
    have heq := χ.right_inv hp
    rw [hinv, hf] at heq
    exact congrArg Prod.snd heq
  rw [← hexp, hn.riemannianLog_riemannianExp hv]

/-- The phase is exactly the model half-square radius of this same inverse chart. -/
theorem normalPhase_eq_framed_inverse :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a : M) (ρ : ℝ) (χ : OpenPartialHomeomorph (M × E4) (M × M)),
      χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      (∀ p, χ p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ p ∈ χ.target, (χ.symm p).1 = p.1) →
      ∀ p ∈ χ.target,
        TauCeti.Manifold.IsNormalDomain I M p.1 (Metric.ball 0 (8 * ρ)) →
        normalPhase (I := I) p.1 (Metric.ball 0 (8 * ρ)) p.2 =
          (1 / 2 : ℝ) * ‖(χ.symm p).2‖ ^ 2 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a ρ χ hs hf hb p hp hn
  rw [normalPhase, riemannianLog_eq_framed_inverse c a ρ χ hs hf hb p hp hn,
    norm_metricCoframe_symm]

/-- Joint smoothness comes from the retained inverse chart, without a separately chosen inverse. -/
theorem contMDiffOn_normalPhase_framed :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a : M) (ρ : ℝ) (χ : OpenPartialHomeomorph (M × E4) (M × M)),
      χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      (∀ p, χ p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ p ∈ χ.target, (χ.symm p).1 = p.1) →
      (∀ p ∈ χ.target, TauCeti.Manifold.IsNormalDomain I M p.1
        (Metric.ball 0 (8 * ρ))) →
      ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ χ.symm χ.target →
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : M × M => normalPhase (I := I) p.1 (Metric.ball 0 (8 * ρ)) p.2) χ.target := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a ρ χ hs hf hb hn hsm
  have hcoord := contMDiff_snd.comp_contMDiffOn hsm
  have hnorm := (contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn hcoord
  exact (contMDiffOn_const.mul hnorm).congr
    (fun p hp => normalPhase_eq_framed_inverse c a ρ χ hs hf hb p hp (hn p hp))

end Smoothability.SpinSpinCCompatibility
