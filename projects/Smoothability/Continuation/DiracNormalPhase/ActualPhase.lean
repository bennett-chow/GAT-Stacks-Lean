import Continuation.DiracNormalPhase.FramedLog
import Continuation.DiracNormalPhase.FramedImage
import Continuation.DiracNormalPhase.Gradient

/-! One common original chart family carries its density, logarithm and smooth eikonal phase. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The original density charts, normal balls and logarithmic phase use one common radius,
neighborhood and chart family. The gradient identity comes from the actual Gauss lemma. -/
theorem exists_normal_density_phase_charts :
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
        ∀ x ∈ c.cover a, framedExponentialDensity c a (x, 0) = 1 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, U, hdiag, hcharts⟩ := exists_framed_exponential_density_charts c
  have hn (x : M) : TauCeti.Manifold.IsNormalDomain I M x (Metric.ball 0 (8 * ρ)) := by
    obtain ⟨χ, hs, -, hf, hsm, hsmInv, -, -, -, hdom, -, -, -⟩ := hcharts x
    exact isNormalDomain_ball_of_framed_chart c x x ρ χ hρ (c.mem_cover x)
      hs hf hsm hsmInv hdom
  have hi (x : M) : TauCeti.Manifold.riemannianExp I M x '' Metric.ball 0 (8 * ρ) =
      {y | (x, y) ∈ U} := by
    obtain ⟨χ, hs, ht, hf, -, -, -, -, -, -, -, -, -⟩ := hcharts x
    rw [riemannianExp_ball_image_of_framed_chart c x x ρ χ (c.mem_cover x) hs hf]
    ext y
    rw [ht]
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true]
    exact and_iff_left (c.mem_cover x)
  have hphase : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : M × M => normalPhase (I := I) p.1 (Metric.ball 0 (8 * ρ)) p.2) U := by
    intro p hp
    obtain ⟨χ, hs, ht, hf, -, hsmInv, -, hb, -, -, -, -, -⟩ := hcharts p.1
    have hpχ : p ∈ χ.target := by
      rw [ht]
      exact ⟨hp, c.mem_cover p.1, mem_univ _⟩
    have hlocal := contMDiffOn_normalPhase_framed c p.1 ρ χ hs hf hb
      (fun q _ => hn q.1) hsmInv
    exact (hlocal.contMDiffAt (χ.open_target.mem_nhds hpχ)).contMDiffWithinAt
  refine ⟨ρ, hρ, U, hdiag, hn, hi, hphase, ?_, ?_, hcharts⟩
  · intro x
    exact normalPhase_self (hn x)
  · intro p hp
    exact norm_mgradient_normalPhase_sq (hn p.1) ((hi p.1).symm ▸ hp)

end Smoothability.SpinSpinCCompatibility
