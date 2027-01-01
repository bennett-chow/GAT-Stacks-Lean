/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.TerminalDistanceSupport

/-! Smooth upper supports of actual triangle excess under nearby Ricci control. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- The actual triangle excess has smooth upper supports with a uniform local
Laplacian bound when both poles are far enough from the point. The curvature
hypothesis concerns only the ball around o, not neighborhoods of the poles. -/
theorem exists_upper_triangle_excess_support_of_nearby_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o p₁ p₂ x : M)
    {r s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q)
    (hxr : (riemannianEDistOf g o x).toReal ≤ r)
    (hfar₁ : s ≤ (riemannianEDistOf g p₁ x).toReal)
    (hfar₂ : s ≤ (riemannianEDistOf g p₂ x).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (r + 3 * s))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let e := fun y => (riemannianEDistOf g p₁ y).toReal +
      (riemannianEDistOf g p₂ y).toReal - (riemannianEDistOf g p₁ p₂).toReal
    ∃ ρ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ρ x ∧ ρ x = e x ∧
      (∀ᶠ y in 𝓝 x, e y ≤ ρ y) ∧
      laplacian (LeviCivita g) g ρ x ≤
        4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / s +
          2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q := by
  obtain ⟨f₁, hf₁, he₁, hu₁, _, hl₁⟩ :=
    exists_upper_riemannian_distance_support_of_nearby_ricci g hg o p₁ x hs hq
      hxr hfar₁ hRic
  obtain ⟨f₂, hf₂, he₂, hu₂, _, hl₂⟩ :=
    exists_upper_riemannian_distance_support_of_nearby_ricci g hg o p₂ x hs hq
      hxr hfar₂ hRic
  let c := (riemannianEDistOf g p₁ p₂).toReal
  let ρ := fun y => f₁ y - (c - f₂ y)
  have hρ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ρ x := hf₁.sub (contMDiffAt_const.sub hf₂)
  refine ⟨ρ, hρ, ?_, ?_, ?_⟩
  · dsimp only [ρ, c]
    rw [he₁, he₂]
    ring
  · filter_upwards [hu₁, hu₂] with y h₁ h₂
    dsimp only [ρ, c]
    linarith
  · have hΔ := Geometry.Topology.laplacian_sub_of_contMDiffAt (LeviCivita g) g
      hf₁ ((contMDiffAt_const (c := c)).sub hf₂)
    have hΔ' := Geometry.Topology.laplacian_sub_of_contMDiffAt (LeviCivita g) g
      (contMDiffAt_const (c := c)) hf₂
    change laplacian (LeviCivita g) g ρ x = _ at hΔ
    rw [hΔ', laplacian_const, zero_sub, sub_neg_eq_add] at hΔ
    rw [hΔ]
    convert add_le_add hl₁ hl₂ using 1
    ring
end DifferentialGeometry
