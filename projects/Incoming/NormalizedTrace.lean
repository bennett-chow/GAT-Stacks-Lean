/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the prescribed incoming trace.
-/
import IdentifiesTrace
import RegularMeasureSolution

/-! # From the prescribed solution to a normalization on two resolutions

Use a single proper slice for the integrability check. The known integral
limit on one smooth volume then transfers to every smooth volume. The
positive-time restart trace is used only on the outgoing resolution.
-/

noncomputable section
open Set Filter MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E V Y N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace V] [T2Space V] [SigmaCompactSpace V]
    [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V] [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [TopologicalSpace N]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- The same scalar works for all smooth metrics and every dense family of
common labels. The initial representative enters only through the given flow. -/
theorem MarkedTrace.normalization
    {Ω : TopologicalSpace.Opens Y} {q : Y → N} {i : Ω → V} {H : Y → E → ℝ}
    {T : ℝ} {φ : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯} {Ψ : N → ℝ}
    (tr : MarkedTrace Ω q H i T (fun t => ⇑(φ t)) Ψ)
    {A B : Form E V 2} {μ : Measure V} {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V}
    {u : V → ℝ} (sol : RegularMeasureSolution T A B μ φ g u)
    (hT : 0 < T) (hq : Continuous q) (hi : Continuous i) (hΨ : Continuous Ψ) :
    MarkedIntegralTrace (E := E) Ω q i T (fun t => ⇑(φ t)) Ψ ∧
    IdentifiesTrace Ω q i T (fun t => ⇑(φ t)) Ψ := by
  refine ⟨marked_integral_trace hT hq hΨ (fun t _ => (φ t).contMDiff.continuous.comp hi) ?_ tr,
    identifies_trace hΨ tr.2.2.1⟩
  intro t ht
  obtain ⟨C, hC⟩ := sol.2.1 t t ht.1 le_rfl ht.2
  exact ⟨C, fun x => hC t (Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) (i x)⟩

end MMPCheck
end
