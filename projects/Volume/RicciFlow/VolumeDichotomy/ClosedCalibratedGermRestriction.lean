/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSelectedRegularPathGerms

/-! # Restriction and local equality for a physical characteristic germ -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
  {a b : ℝ} (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
  (σ : ℕ → ℕ) (W : ℝ) {J : Set ℝ}

local notation "R" => restrictFamily P.poleRows (Ioo a b) none

/-- Restrict a path to a subset of its parameter set. The chart, density and
derivative realizing the germ stay the same. -/
theorem calibrated_characteristic_germ_restrict {K : Set ℝ} (sub : J ⊆ K)
    (c : K → (R).flow.regularPart) (q : J)
    (germ : P.HasCalibratedCharacteristicGerm htimes σ W c (inclusion sub q)) :
    P.HasCalibratedCharacteristicGerm htimes σ W (c ∘ inclusion sub) q := by
  obtain ⟨A,U,γ,ht,der,rep⟩ := germ
  exact ⟨A,U,γ,ht,der,(continuous_inclusion sub).continuousAt rep⟩

/-- Replacing the physical path by an equal germ preserves its chartwise ODE. -/
theorem calibrated_characteristic_germ_congr (c d : J → (R).flow.regularPart) (q : J)
    (germ : P.HasCalibratedCharacteristicGerm htimes σ W c q) (eq : c =ᶠ[𝓝 q] d) :
    P.HasCalibratedCharacteristicGerm htimes σ W d q := by
  obtain ⟨A,U,γ,ht,der,rep⟩ := germ
  refine ⟨A,U,γ,ht,der,?_⟩
  filter_upwards [eq,rep] with r same body
  exact same ▸ body

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
