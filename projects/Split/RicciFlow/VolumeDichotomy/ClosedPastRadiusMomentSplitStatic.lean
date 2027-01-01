/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.BamlerUnitRegularity
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentRadiusScaling
import RicciFlow.Bamler.Structure.ScaleNormalizedStaticScaling
import RicciFlow.Bamler.Structure.StrongSplittingScaling
import RicciFlow.Bamler.Entropy.NashScaling
import RicciFlow.Geometry.Compactness.Pointed.ParabolicSource

/-! # Application of the explicit unit split-static input to the genuine radius -/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [CompactSpace N] [ConnectedSpace N]

/-- At half the supplied tolerance, the literal cylinder conclusion of h17
is an admissible actual radius, including when the reference time is an endpoint. -/
theorem closedPast_unit_splitStatic_radius
    (h17 : BamlerUnitSplitStaticStatement E N) (hdim : Module.finrank ℝ E = 4)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc (0:ℝ) η₀, ∀ {D : RealTimeInterval}
      (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D), IsSolutionOn S →
      D.carrier.OrdConnected → interior D.carrier ⊆ D.regular →
      ∀ (K : KernelFunction N) (a T : ℝ) (p : N),
        a ≤ splittingStart T η 1 → IsEvolvingHeatKernel S.base.metric a T K →
        -A ≤ pointedNashEntropy S.base.metric K (T-1) T p →
        IsStronglySplit S.base.metric K T η 1 p 1 → IsAlmostStatic S K T η 1 p →
        ENNReal.ofReal (η/2) ≤ curvatureRadius S p T := by
  obtain ⟨η₀,hη₀,H⟩ := h17 hdim A hA
  refine ⟨η₀,hη₀,?_⟩
  intro η hη D S hS hD hreg K a T p ha hK hN hsplit hstatic
  have hb := H η hη S hS hD hreg K a T p ha hK hN hsplit hstatic
  have hadm : IsCurvatureRadius S p T (η/2) := by
    refine ⟨half_pos hη.1,?_⟩
    intro s hs hst y hy
    apply hb (η/2) ⟨half_pos hη.1,by linarith [hη.1]⟩ s hs
      (by rw [abs_le] at hst; constructor <;> linarith) y hy
  exact hadm.le_radius

end RicciFlow.VolumeDichotomy
