/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex- and Claude-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedRegularityModelTests
import RicciFlow.Bamler.Structure.Prop17ConeEngineAssembly
import RicciFlow.Topology.FiberBundle.Hausdorff

/-! # Conditional application to the actual VolumeDichotomy consumer (cone engine)

Application 005. The remaining inputs are the cone layer of the shared
cone-limit engine with one splitting coordinate and a two-dimensional link
(`SplitConeLimitStatement E 1 2 3`, Bamler III `Thm_limit_from_almost_cone`) and
Bamler III's working assumption at `Δ = 3` (`Aspt_working_ass`), both in the
common larger universe. Endpoint reduction, oriented cover rows, normalization,
the Gaussian mass bound and the link area contradiction are proved.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal

universe u uE uM
namespace RicciFlow.VolumeDichotomy

/-- The native geometric reduction supplies exactly the real receiving h17
slot, conditional only on the `k = 1` cone layer and the working assumption at `Δ = 3`. -/
theorem bamlerUnitSplitStaticStatement_of_splitConeLimit
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N]
    (hWA : WorkingAssumptionStatement.{max u uE} E 3)
    (hcone : SplitConeLimitStatement.{max u uE} E 1 2 3) :
    BamlerUnitSplitStaticStatement E N := by
  intro _ _ hdim A _
  obtain ⟨η₀, hη₀, hbound⟩ :=
    unitOneSplitStaticRadiusBound_of_splitConeLimit.{u} hdim hWA hcone A
  refine ⟨η₀, hη₀, ?_⟩
  intro η hη J S hS hJ hJreg K a T p ha hK hN hsplit hstatic ρ hρ s hs htime y hy
  let F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) J :=
    { M := N
      t2TangentBundle := FiberBundle.totalSpace_t2Space
      basepoint := p
      S := S
      isSolution := hS }
  let X : ClosedUnitRicciSource.{u} E :=
    { domain := J
      data := F
      compact := inferInstanceAs (CompactSpace N)
      connected := inferInstanceAs (ConnectedSpace N)
      interval := hJ
      regular := hJreg
      kernel := K
      kernelStart := a
      time := T
      isKernel := hK }
  simpa only [riemannNorm] using
    RicciFlow.Bamler.Regularity.riemann_norm_le_of_curvatureRadius_lower_bound X.data.S
      hη.1 (hbound η hη X ha hN hsplit hstatic) hρ hs htime hy

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type uM} {N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


open Function RicciFlow.Bamler.Structure
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

open RicciFlow.Bamler.Entropy
open scoped ENNReal

/-- A strict integrated compact-coordinate budget and a bound on the later
model scalar means give curvature bounds on the closed rows, including the
part of each row's time interval after the pole. -/
theorem eventually_closed_curvature_of_compact_model_tests_of_splitConeLimit
    [CompactSpace N]
    (hWA : WorkingAssumptionStatement.{max u uE} E 3)
    (hcone : SplitConeLimitStatement.{max u uE} E 1 2 3)
    (hLu : PengLuConjugateKernelCompactness E M N) (hdim : Module.finrank ℝ E = 4)
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hmin : HasMinimalRescaledPoleKernels hn μ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, η < 1 → ∀ δ ∈ Ioo (0 : ℝ) 1,
    δ ≤ weakToStrongSplittingThreshold η → ∀ (q : ℝ) (hq : 0 < q) (l u v : ℝ) (p : M)
    (J : ℕ → RealTimeInterval) (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := N) (J j))
    (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞) (K : ℕ → KernelFunction N),
    let G := localSignScaledMetric hn q hq
    let H := Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)
    (∀ j, IsSolutionOn (S j)) → (∀ j, (J j).carrier.OrdConnected) →
    (∀ j, interior (J j).carrier ⊆ (J j).regular) → (∀ j, Icc l 0 ⊆ (J j).regular) →
    (∀ j, IsEvolvingHeatKernel (S j).base.metric l 0 (K j)) →
    InnerKernelComparison l 0 G (fun j => (S j).base.metric) Φ →
    (∀ᶠ j in atTop, -A ≤ pointedNashEntropy (S j).base.metric (K j) (-1) 0 (Φ j p)) →
    H ⊆ Ioo l 0 → 2 / η ≤ splittingStart 0 η 1 - l → splittingEnd 0 η 1 ≤ u →
    u < v → v < 0 →
    (∀ t ∈ Icc u v, Integrable (metricScalarAt (G t)) (μ p (t/q))) →
    (∀ t ∈ Icc u v, (∫ x, metricScalarAt (G t) x ∂μ p (t/q)) ≤ η/4) →
    ∀ (w : ℝ → M → ℝ) (U : Set ℝ) (C : Set M), IsOpen U → H ⊆ U → IsCompact C →
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry w) (U ×ˢ univ) →
    (∀ t ∈ U, ∀ x ∉ C, w t x = 0) → ∀ τ : ℝ, 0 < τ →
    (∫⁻ t in H, ENNReal.ofReal (∫ x, unitCoordinateError G H w t x ∂μ p (t/q))) +
      ENNReal.ofReal τ * volume H ≤ ENNReal.ofReal δ →
    ∀ᶠ j in atTop, ∀ ρ ∈ Ioo 0 η, ∀ s ∈ (J j).carrier, s ∈ Icc (-ρ^2) (ρ^2) →
      ∀ y ∈ riemannianBallOf ((S j).base.metric 0) (Φ j p) ρ,
        riemannNorm ((S j).base.metric s) y ≤ (ρ⁻¹)^2 := by
  exact eventually_closed_curvature_of_compact_model_tests
    (bamlerUnitSplitStaticStatement_of_splitConeLimit hWA hcone)
    hLu hdim μ hprob hmin A hA


end RicciFlow.VolumeDichotomy
