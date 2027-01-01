import Continuation.DiracNormalDensity.All

/-! The leading scalar transport factor from the actual normalized exponential density. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

-- The actual reciprocal square-root factor is smooth, positive and normalized at every center.
example : ∃ ρ > 0, ∀ a : M,
    ContMDiffOn (I.prod 𝓘(ℝ, E4)) 𝓘(ℝ, ℝ) ∞
      (fun p => (Real.sqrt (framedExponentialDensity c a p))⁻¹)
      ((c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ)) ∧
    (∀ p ∈ (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ),
      0 < (Real.sqrt (framedExponentialDensity c a p))⁻¹) ∧
    ∀ x ∈ c.cover a, (Real.sqrt (framedExponentialDensity c a (x, 0)))⁻¹ = 1 := by
  obtain ⟨ρ, hρ, U, -, hcharts⟩ := exists_framed_exponential_density_charts c
  refine ⟨ρ, hρ, ?_⟩
  intro a
  obtain ⟨χ, hs, -, -, -, -, -, -, -, -, hpos, hsm, hcenter⟩ := hcharts a
  have hroot : ContMDiffOn (I.prod 𝓘(ℝ, E4)) 𝓘(ℝ, ℝ) ∞
      (fun p => Real.sqrt (framedExponentialDensity c a p)) χ.source := by
    intro p hp
    exact (Real.contDiffAt_sqrt (hpos p hp).ne').contMDiffAt.comp_contMDiffWithinAt
      p (hsm p hp)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hs]
    exact hroot.inv₀ (fun p hp => (Real.sqrt_pos.mpr (hpos p hp)).ne')
  · intro p hp
    exact inv_pos.mpr (Real.sqrt_pos.mpr (hpos p (hs.symm ▸ hp)))
  · intro x hx
    rw [hcenter x hx, Real.sqrt_one, inv_one]

end Smoothability.SpinSpinCCompatibility
