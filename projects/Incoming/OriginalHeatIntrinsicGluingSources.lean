/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatIntrinsicGluing
import OriginalHeatSmoothRecoverySources

/-! # Continuous heat on every proper time interval -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
local notation "Y" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
local notation "P" => ℝ × Y

/-- A bounded classical solution from every continuous bounded datum on the original locus. -/
def nativeProperHeatExistenceContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (α s c T B : ℝ) (f : M → ℝ), α < s → s < c → c < T →
    nativeVarianceGeometry S α T → Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) →
    ∃ U, nativeContinuousHeat S s c U ∧ U s = f ∧
      ∀ t ∈ Ico s c, ∀ x, |U t x| ≤ B

/-- Bounded heat with continuous trace, with no prior global heat on the original open locus. -/
theorem native_proper_heat_existence {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeProperHeatExistenceContract S := by
  intro hS α s c T B f hα h hc hg hf hB hb
  obtain ⟨v, hv, h0, hvB, hr⟩ :=
    native_heat_smooth_charts S hS α s c T B f hα h hc hg hf hB hb
  have ht : Icc s c ⊆ D.regular := fun _ ht => hg.1 ⟨hα.trans_le ht.1, ht.2.trans_lt hc⟩
  have hpath := native_heat_intrinsic_gluing S hS s c h ht f B v hf hv h0 hvB
  have hx : ∃ u, nativeInteriorHeat S s c u ∧ nativeInitialSquare S s f u ∧
      ∀ t ∈ Ioo s c, ∀ x, |u t x| ≤ B := by
    obtain ⟨u, hu, hs, he⟩ := hpath (by
      intro β O ho hco hsub κ ρ A a b ha hab hb'
      obtain ⟨w, hw, hp, hwv⟩ := hr β O ho hco hsub a b ha hab hb'
      exact ⟨w, hw, hp, fun t ht => (hwv t ht).1⟩)
    exact ⟨u, hu, hs, fun t ht => (he t ht).1⟩
  obtain ⟨u, hu, hs, he⟩ := hx
  obtain ⟨U, hU, hUf, hUu⟩ :=
    native_heat_square_continuity S hS s c h (Ico_subset_Icc_self.trans ht) f u hf hu hs
      (fun b h' => ⟨B, fun t ht => he t ⟨ht.1, ht.2.trans_lt h'.2⟩⟩)
  refine ⟨U, hU, hUf, ?_⟩
  intro t htt x
  rcases htt.1.eq_or_lt with h' | h'
  · rw [← h', hUf]
    exact hb x
  rw [hUu t ⟨h', htt.2⟩ x]
  exact he t ⟨h', htt.2⟩ x

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_proper_heat_existence))

end DifferentialGeometry.PDE.RicciFlow
end
