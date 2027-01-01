/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedBandDiagonal
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CenterModelInput

/-! # Intrinsic finite-order witnesses along each original heat-center sequence -/
noncomputable section
open Set Filter Manifold DifferentialGeometry Bamler
open scoped Topology ContDiff Manifold
universe u
namespace BryantBlueprint
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {z : ℝ → M} {c : ℝ → ℝ}

/-- The actual original centered charts before projection to angular Gram entries.
Their covariant metric errors vanish on entire exhausting axial bands. -/
def HasIntrinsicMarkedCenters (g : SmoothRiemannianMetric I₄ M) (z : ℝ → M)
    (c : ℝ → ℝ) : Prop :=
  ∀ a : ℕ → ℝ, Tendsto a atTop atTop → ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ∃ (q : RoundLink) (hc : ∀ n, 0 < c (a (σ n))),
      Tendsto (fun n => c (a (σ n))) atTop (𝓝 0) ∧
      ∀ n, Nonempty (MarkedBandStage g (z (a (σ n))) (c (a (σ n))) (hc n) ⟨-1,by norm_num⟩ q n)

/-- These same charts give the marked limit used in the collar sweep. -/
theorem HasIntrinsicMarkedCenters.toMarkedCenterLimits
    (h : HasIntrinsicMarkedCenters g z c) : MarkedCenterLimits g z c 4 := by
  refine ⟨by norm_num,?_⟩
  intro a ha
  obtain ⟨σ,hσ,q,hc,hc₀,hD⟩ := h a ha
  obtain ⟨D,hlink,hfix,hscale,hgram⟩ := marked_round_convergence_of_stages g
    (fun n => z (a (σ n))) (fun n => c (a (σ n))) hc hc₀ ⟨-1,by norm_num⟩ q (fun n => (hD n).some)
  exact ⟨σ,hσ,D,by simpa using hlink,hfix,hscale,hgram⟩

end BryantBlueprint
