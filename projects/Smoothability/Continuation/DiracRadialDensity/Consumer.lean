import Continuation.DiracRadialDensity.All

/-! The original normal phase has the correct Laplacian at every center. -/
noncomputable section
open Bundle Set IndexTheory.Index TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

example :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) ∧
      ∀ x : M, laplaceBeltrami I (normalPhase (I := I) x (Metric.ball 0 (8 * ρ))) x = 4 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, U, -, hn, -, -, -, -, hcharts⟩ :=
    exists_normal_density_phase_volume_radial_charts c
  refine ⟨ρ, hρ, hn, ?_⟩
  intro x
  obtain ⟨χ, -, -, -, -, -, -, -, -, -, -, -, hJ₀, -, hrad, -⟩ := hcharts x
  have hz : (0 : E4) ∈ Metric.ball 0 (8 * ρ) :=
    Metric.mem_ball_self (mul_pos (by norm_num) hρ)
  have hh := hrad x (c.mem_cover x) 0 hz
  simp only [map_zero, riemannianExp_zero, hJ₀ x (c.mem_cover x), mul_one] at hh
  linarith only [hh]

end Smoothability.SpinSpinCCompatibility
