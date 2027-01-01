/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the initial current in the regular atlases.
-/
import AtlasTopDensity
import AtlasTestHessian

/-! # Invariance of the pairing of a bounded potential with a top form -/

noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {V U : Type u} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace E V] [ChartedSpace E U]
    [IsManifold 𝓘(ℂ, E) ∞ V] [IsManifold 𝓘(ℂ, E) ∞ U]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

private local instance : MeasurableSpace V := borel V
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : BorelSpace U := ⟨rfl⟩
variable [T2Space V] [T2Space U] [SigmaCompactSpace V] [SigmaCompactSpace U]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Use the metric formula for both integrals, with the pullback metric
on the source. The weight is only assumed bounded and upper semicontinuous. -/
theorem atlas_weighted_test (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    (g : SmoothRiemannianMetric II U) {u : U → ℝ}
    (hu : UpperSemicontinuous u) (hl : ∃ L, ∀ y, |u y| ≤ L)
    {N : ℕ} (e : Module.Basis (Fin N) ℝ E) (τ : Form E U N) (hτ : IsTestForm τ) :
    weightedTopIntegral e (u ∘ b) (pullback b b.contMDiff τ) =
      weightedTopIntegral e u τ := by
  let : SecondCountableTopology V := ChartedSpace.secondCountable_of_sigmaCompact E V
  let : SecondCountableTopology U := ChartedSpace.secondCountable_of_sigmaCompact E U
  let G := Diffeomorph.pullbackMetricCross g b
  have hu' : IsPhysicalL1Loc G (u ∘ b) := initial_physical_integrable G (hu.comp b.continuous)
    (hl.imp fun _ h v => h (b v))
  rw [weightedTopIntegral_eq_integral G hu' e _ (atlas_test_support b hτ),
    weightedTopIntegral_eq_integral g (initial_physical_integrable g hu hl) e _ hτ]
  have he : MeasurableEmbedding (b : V → U) := b.toHomeomorph.measurableEmbedding
  refine Eq.trans ?_ ((atlas_volume b g).integral_comp he (fun y => u y * formDensity g e τ y))
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun v =>
    congrArg (u (b v) * ·) (atlas_form_density b hb g e τ v)

/-- In particular the unweighted pairing with a top form is invariant. -/
theorem atlas_top_test (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    (g : SmoothRiemannianMetric II U)
    {N : ℕ} (e : Module.Basis (Fin N) ℝ E) (τ : Form E U N) (hτ : IsTestForm τ) :
    topIntegral e (pullback b b.contMDiff τ) = topIntegral e τ := by
  let : SecondCountableTopology V := ChartedSpace.secondCountable_of_sigmaCompact E V
  let : SecondCountableTopology U := ChartedSpace.secondCountable_of_sigmaCompact E U
  rw [← weightedTopIntegral_one e, ← weightedTopIntegral_one e]
  exact atlas_weighted_test b hb g (u := fun _ => 1) continuous_const.upperSemicontinuous
    ⟨1, fun _ => by simp⟩ e τ hτ

end MMPCheck
end
