/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormedNormalResidualRegularity
import RicciFlow.Analysis.IntegralKernel.AmbientResolventJets
import RicciFlow.Analysis.IntegralKernel.AmbientResolventIdentity
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeIntegral

/-!
# The convergent actual geometric residual correction

The canonical alternating series uses the original causal differential residual
and the actual changing-volume spacetime measure. A bounded measurable truncation
is used only in the estimates; localization identifies every original iterate
and the original scalar sum on the full closed endpoint slab.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- The actual causal correction in the original normed model, formed with
its original changing-volume measure and differential residual. -/
def intrinsicNormalResidualResolvent
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) (ψ : ℕ → ℝ × (M × M) → ℝ)
    (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ) (a z : ℝ) (p q : ℝ × M) : ℝ :=
  leftKernelResolvent (riemannianSpacetimeMeasure q₀ g a z)
    (intrinsicNormalResidual g Q ψ D ρ N) p q

/-- Ambient finite regularity of the original differential residual gives
actual ambient regularity and locally uniform mixed derivative series of
its correction, using precisely the original integration slab and volume. -/
theorem intrinsicNormalResidualResolvent_ambient_regular
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J) (hJI : OrdConnected J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ) (N m : ℕ)
    (hR : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry (intrinsicNormalResidual g Q ψ D ρ N))
      ((J ×ˢ univ) ×ˢ (J ×ˢ univ)))
    {a z : ℝ} (haz : a ≤ z) (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry
        (intrinsicNormalResidualResolvent q₀ g Q ψ D ρ N a z))
      ((J ×ˢ univ) ×ˢ (J ×ˢ univ)) ∧
    ∀ c e : M, ∀ k ≤ m,
      TendstoLocallyUniformlyOn
        (fun L w => ∑ n ∈ Finset.range L, iteratedFDeriv ℝ k
          (fun v : (ℝ × E) × (ℝ × E) => (-1 : ℝ) ^ (n + 1) *
            leftKernelIterate (riemannianSpacetimeMeasure q₀ g a z)
              (intrinsicNormalResidual g Q ψ D ρ N) n
                (spacetimeChartPoint (I := I) c v.1) (spacetimeChartPoint (I := I) e v.2)) w)
        (fun w => iteratedFDeriv ℝ k
          (fun v : (ℝ × E) × (ℝ × E) =>
            intrinsicNormalResidualResolvent q₀ g Q ψ D ρ N a z
              (spacetimeChartPoint (I := I) c v.1) (spacetimeChartPoint (I := I) e v.2)) w)
        atTop ((J ×ˢ (extChartAt I c).target) ×ˢ (J ×ˢ (extChartAt I e).target)) := by
  obtain ⟨V, hV, hmass⟩ := exists_riemannianSpacetimeDensity_mass_bound q₀ g hJ₀ hg
    (hKJ.trans hJJ₀)
  have hρ := measurable_riemannianSpacetimeDensity q₀ g hJ₀ hg (hKJ.trans hJJ₀)
  have hz := fun p (_ : p ∈ J ×ˢ (univ : Set M)) q (_ : q ∈ J ×ˢ (univ : Set M)) =>
    intrinsicNormalResidual_causal g Q ψ D ρ N p q
  refine ⟨?_, ?_⟩
  · exact ambient_causal_resolvent_contMDiffOn
      (riemannianVolumeMeasure (I := I) (M := M) q₀) a z V haz hV
      (riemannianSpacetimeDensity q₀ g a z) hρ hmass hJ hJI hKJ hR hz
  · intro c e k hk
    exact ambient_causal_resolvent_derivative_series
      (riemannianVolumeMeasure (I := I) (M := M) q₀) a z V haz hV
      (riemannianSpacetimeDensity q₀ g a z) hρ hmass hJ hJI hKJ hR hz c e k hk

end HeatParametrix
