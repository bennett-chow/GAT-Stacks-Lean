import Continuation.DiracNormalGeometry.DiagonalInverse
import Continuation.DiracNormalGeometry.FramedChart

/-! A common original exponential neighborhood with actual moving-frame coordinate charts. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The same original metric admits one common positive radius and diagonal neighborhood.
Every original frame chart gives genuine jointly smooth exponential coordinates there, with
an explicit closed-ball margin and the original exponential domain retained. -/
theorem exists_framed_diagonalExponential_charts :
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
        ∀ p ∈ χ.source,
          ((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2 ∈
            TauCeti.Manifold.expDomain I M p.1 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, Φ, hs, hf, hsm, hsmInv, hdiag, hdom, -, hbase, -, -, hzero⟩ :=
    exists_diagonalExponential_inverse (I := I) (M := M)
  refine ⟨ρ, hρ, ⟨Φ.target, Φ.open_target⟩, hdiag, ?_⟩
  intro a
  let e := metricCoframeChart c a
  let χ := e.symm.trans Φ
  have hsource : χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) := by
    ext p
    change (p ∈ e.target ∧ e.symm p ∈ Φ.source) ↔ _
    rw [hs]
    change ((p.1 ∈ c.cover a ∧ p.2 ∈ Set.univ) ∧
      ‖((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2‖ < 8 * ρ) ↔ _
    rw [norm_metricCoframe_symm]
    simp only [mem_univ, and_true, mem_prod, Metric.mem_ball, dist_zero_right]
    rfl
  have htarget : χ.target = Φ.target ∩ ((c.cover a : Set M) ×ˢ Set.univ) := by
    ext q
    change (q ∈ Φ.target ∧ (Φ.symm q).proj ∈ c.cover a) ↔
      (q ∈ Φ.target ∧ (q.1 ∈ c.cover a ∧ q.2 ∈ Set.univ))
    constructor
    · intro hq
      exact ⟨hq.1, (hbase q hq.1) ▸ hq.2, mem_univ _⟩
    · intro hq
      exact ⟨hq.1, (hbase q hq.1).symm ▸ hq.2.1⟩
  refine ⟨χ, hsource, htarget, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact hf (e.symm p)
  · exact hsm.comp' (contMDiffOn_metricCoframeChart_symm c a)
  · exact (contMDiffOn_metricCoframeChart c a).comp' hsmInv
  · intro p hp
    rw [hsource]
    refine ⟨hp.1, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hv : ‖p.2‖ ≤ 4 * ρ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hp.2
    linarith
  · intro q hq
    exact hbase q hq.1
  · intro x hx
    refine ⟨?_, ?_⟩
    · rw [htarget]
      exact ⟨hdiag x, hx, mem_univ _⟩
    change e (Φ.symm (x, x)) = (x, 0)
    rw [hzero]
    change (x, metricCoframe c a x 0) = (x, 0)
    rw [map_zero]
  · intro p hp
    exact hdom (e.symm p) hp.2

end Smoothability.SpinSpinCCompatibility
