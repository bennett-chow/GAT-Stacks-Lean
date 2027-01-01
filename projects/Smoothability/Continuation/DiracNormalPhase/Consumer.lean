import Continuation.DiracNormalPhase.All

/-! The actual Gaussian factor has the required radial derivative in the original common tube. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

-- This derivative is unrestricted at r=1, using the open original normal ball.
example :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∀ (x : M) (v : TangentSpace I x), v ∈ Metric.ball 0 (8 * ρ) →
      ∀ τ > 0, HasDerivAt
        (fun r : ℝ => Real.exp (-normalPhase (I := I) x (Metric.ball 0 (8 * ρ))
          (TauCeti.Manifold.riemannianExp I M x (r • v)) / (2 * τ)))
        (-(‖v‖ ^ 2 / (2 * τ)) * Real.exp (-(‖v‖ ^ 2) / (4 * τ))) 1 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, U, -, hn, -, -, -, -, -⟩ := exists_normal_density_phase_charts c
  refine ⟨ρ, hρ, ?_⟩
  intro x v hv τ hτ
  have hrad := hasDerivAt_normalPhase_radial (hn x) v (t := 1) (by simpa only [one_smul] using hv)
  have hd := (hrad.neg.div_const (2 * τ)).exp
  have he : -((1 / 2 : ℝ) * ‖v‖ ^ 2) / (2 * τ) = -(‖v‖ ^ 2) / (4 * τ) := by
    field_simp
    ring
  convert hd using 1
  simp only [Pi.neg_apply, one_mul, one_smul, normalPhase_riemannianExp (hn x) hv, he]
  ring

end Smoothability.SpinSpinCCompatibility
