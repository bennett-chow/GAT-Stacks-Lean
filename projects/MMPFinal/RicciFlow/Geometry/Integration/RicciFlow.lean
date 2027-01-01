/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.VolumeDensity
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity
import RicciFlow.Geometry.Integration.SmoothMetricIntegration

/-!
# Actual Ricci-flow volume density and compact first variation

The fixed-reference density evolves by the scalar curvature of the actual
Levi-Civita metric. Compact integration uses the genuine Riemannian measure.
The metric PDE adapter needs regularity only on an open time neighborhood;
the structured solution corollary derives that regularity from `IsSolutionOn`.
All derivatives occur at regular, interior times. No orientation is needed.

The existing total-volume definition uses a self-model manifold, so the final
corollary retains that interface. It also applies to the empty manifold.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.Coordinates MeasureTheory

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual fixed-reference volume density of an actual Ricci-flow solution. -/
theorem hasDerivAt_riemannianVolumeDensity_of_isSolutionOn [SigmaCompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    HasDerivAt (fun s => riemannianVolumeDensity q (S.base.metric s) x)
      (-S.scalar t x * riemannianVolumeDensity q (S.base.metric t) x) t := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x
  have hd := hasDerivAt_chartDensity_of_isSolutionOn S hS ht x hx
  have heq (s : ℝ) : riemannianVolumeDensity q (S.base.metric s) x =
      chartDensity (S.base.metric s) x x / chartDensity q x x :=
    riemannianVolumeDensity_apply_of_mem_chart_source q (S.base.metric s) x
      (mem_chart_source H x)
  simp only [heq]
  exact (hd.div_const (chartDensity q x x)).congr_deriv (by ring)

/-- Actual local Ricci metric PDE supplies the scalar term in compact first variation. -/
theorem hasDerivAt_riemannianIntegral_of_ricciFlow [I.Boundaryless] [CompactSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {f : ℝ → M → ℝ} {U : Set ℝ} {t : ℝ}
    (hU : IsOpen U) (ht : t ∈ U)
    (hg : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ))
    (hpde : ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) t) :
    HasDerivAt (fun s => ∫ x, f s x ∂riemannianVolumeMeasure I M (g s))
      (∫ x, deriv (fun s => f s x) t - metricScalarAt (g t) x * f t x
        ∂riemannianVolumeMeasure I M (g t)) t := by
  have h := first_var_joint hU ht hg hf
  apply h.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  rw [traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hpde x]
  ring

/-- The structured actual solution supplies both metric regularity and the PDE. -/
theorem hasDerivAt_riemannianIntegral_of_isSolutionOn [I.Boundaryless] [CompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {f : ℝ → M → ℝ} {U : Set ℝ} {t : ℝ}
    (hU : IsOpen U) (hUD : U ⊆ D.regular) (ht : t ∈ U)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ)) :
    HasDerivAt (fun s => ∫ x, f s x ∂riemannianVolumeMeasure I M (S.base.metric s))
      (∫ x, deriv (fun s => f s x) t - S.scalar t x * f t x
        ∂riemannianVolumeMeasure I M (S.base.metric t)) t := by
  apply hasDerivAt_riemannianIntegral_of_ricciFlow hU ht
    (fun α i j => MetricFamilySmoothOn.chartGramMatrix_contDiffOn
      (G := S.family) hS.smoothMetric hUD α i j) hf
  intro x v w
  simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
    metricDerivAt S hS ⟨t, hUD ht⟩ x v w

end DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.PDE.RicciFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The literal existing total volume has the Ricci-flow derivative. -/
theorem hasDerivAt_riemannianTotalVolume_of_isSolutionOn (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt (fun s => riemannianTotalVolume (S.base.metric s))
      (-(∫ x, S.scalar t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (S.base.metric t))) t := by
  have heq : (fun s => riemannianTotalVolume (S.base.metric s)) =
      (fun s => ∫ _ : M, (1 : ℝ) ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (S.base.metric s)) :=
    funext fun s => riemannianTotalVolume_eq_integral_one (S.base.metric s)
  rw [heq]
  have h := hasDerivAt_riemannianIntegral_of_isSolutionOn S hS D.regular_isOpen Subset.rfl ht
    (f := fun _ _ => (1 : ℝ)) contMDiffOn_const
  simpa only [deriv_const, zero_sub, mul_one, integral_neg] using h

end DifferentialGeometry.PDE.RicciFlow
