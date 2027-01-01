import Continuation.DiracNormalPhase.NormalBallBridge

/-! Exact exponential images for the same joint framed chart. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The original tangent ball maps onto exactly the fixed-base slice of this joint target. -/
theorem riemannianExp_ball_image_of_framed_chart :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a x : M) (ρ : ℝ) (χ : OpenPartialHomeomorph (M × E4) (M × M)),
      x ∈ c.cover a →
      χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      (∀ p, χ p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      TauCeti.Manifold.riemannianExp I M x '' Metric.ball 0 (8 * ρ) =
        {y | (x, y) ∈ χ.target} := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a x ρ χ hx hs hf
  have hb : ∀ p ∈ χ.source, (χ p).1 = p.1 := fun p _ => congrArg Prod.fst (hf p)
  let ψ := χ.slice hb x
  let q := (metricCoframe c a x).toContinuousLinearEquiv s.metric
  have hsource : ψ.source = Metric.ball 0 (8 * ρ) := by
    ext v
    change (x, v) ∈ χ.source ↔ _
    rw [hs]
    exact and_iff_right hx
  have hformula (v : E4) : ψ v = TauCeti.Manifold.riemannianExp I M x (q.symm v) :=
    congrArg Prod.snd (hf (x, v))
  change TauCeti.Manifold.riemannianExp I M x '' Metric.ball 0 (8 * ρ) = ψ.target
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : q v ∈ ψ.source := by
      rw [hsource, Metric.mem_ball, dist_zero_right]
      change ‖metricCoframe c a x v‖ < 8 * ρ
      rw [(metricCoframe c a x).norm_map]
      simpa only [Metric.mem_ball, dist_zero_right] using hv
    have hm := ψ.map_source hv'
    rwa [hformula, ContinuousLinearEquiv.symm_apply_apply] at hm
  · intro hy
    refine ⟨q.symm (ψ.symm y), ?_, ?_⟩
    · have hv : ψ.symm y ∈ ψ.source := ψ.symm.map_source hy
      rw [hsource, Metric.mem_ball, dist_zero_right] at hv
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_metricCoframe_symm c a x (ψ.symm y)).trans_lt hv
    · rw [← hformula]
      exact ψ.right_inv hy

end Smoothability.SpinSpinCCompatibility
