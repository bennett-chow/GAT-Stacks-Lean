/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Integration.RicciFlow
import RicciFlow.Analysis.Integration.DensityEvolution
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.IteratedDeriv
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity

/-!
# Actual compact Ricci-flow integrals in every time derivative order

The metric solution supplies the actual scalar curvature, fixed-reference
volume density, its evolution equation, and all required time regularity.
Only the original integrand's joint smoothness is an additional input.
The conclusions concern the actual Riemannian measures; the fixed reference
metric disappears from the public statements.
-/

noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
private theorem timeRegularity {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set ℝ} (hU : IsOpen U) {f : ℝ → M → F}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ)) :
    (∀ x, ContDiffOn ℝ ∞ (fun t => f t x) U) ∧
    (∀ n, ContinuousOn (fun q : ℝ × M =>
      iteratedDeriv n (fun t => f t q.2) q.1) (U ×ˢ univ)) := by
  refine ⟨fun x => (hf.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    (fun _ ht => ⟨ht, mem_univ x⟩)).contDiffOn, ?_⟩
  intro n
  have hs : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞
      (fun q : M × ℝ => f q.2 q.1) (univ ×ˢ U) :=
    hf.comp (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn (fun _ h => ⟨h.2, h.1⟩)
  exact (Analysis.continuousOn_iteratedDeriv_snd_of_contMDiffOn
    (isOpen_univ.prod hU) hs n).comp (continuous_snd.prodMk continuous_fst).continuousOn
      (fun _ h => ⟨h.2, h.1⟩)

/-- Every actual time derivative of a compact Ricci-flow integral is obtained
by iterating the canonical density-corrected derivative of its original
integrand. All regularity and the density equation are derived from the actual
metric solution, with no separately supplied density or scalar-curvature jets. -/
theorem iteratedDeriv_riemannianIntegral_of_isSolutionOn
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {f : ℝ → M → V} {U : Set ℝ} (hU : IsOpen U) (hUD : U ⊆ D.regular)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ))
    (n : ℕ) {t : ℝ} (ht : t ∈ U) :
    iteratedDeriv n
      (fun s => ∫ x, f s x ∂riemannianVolumeMeasure I M (S.base.metric s)) t =
      ∫ x, ((densityTimeDerivative S.scalar)^[n] f) t x
        ∂riemannianVolumeMeasure I M (S.base.metric t) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let q := S.base.metric 0
  let μ := riemannianVolumeMeasure I M q
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  let w : ℝ → M → ℝ := fun s x => riemannianVolumeDensity q (S.base.metric s) x
  have hws : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (U ×ˢ univ) :=
    (riemannianVolumeDensity_contMDiffOn_of_metricFamilySmoothOn
      (G := S.family) hS.smoothMetric q).mono (prod_mono hUD Subset.rfl)
  have hw := timeRegularity hU hws
  have hR := timeRegularity hU ((scalar_joint S hS).mono (prod_mono hUD Subset.rfl))
  have hfj := timeRegularity hU hf
  have hw₁ : ContinuousOn (fun p : ℝ × M => deriv (fun s => w s p.2) p.1)
      (U ×ˢ univ) := by
    simpa only [iteratedDeriv_one] using hw.2 1
  have hevol (s : ℝ) (hs : s ∈ U) (x : M) :
      deriv (fun a => w a x) s = -S.scalar s x * w s x :=
    (hasDerivAt_riemannianVolumeDensity_of_isSolutionOn S hS q (hUD hs) x).deriv
  have hn (s : ℝ) (_ : s ∈ U) (x : M) : 0 ≤ w s x :=
    (riemannianVolumeDensity_pos q (S.base.metric s) x).le
  have heq (s : ℝ) : riemannianVolumeMeasure I M (S.base.metric s) =
      μ.withDensity (fun x => ENNReal.ofReal (w s x)) :=
    riemannianVolumeMeasure_eq_withDensity q (S.base.metric s)
  simpa only [heq] using iteratedDeriv_integral_withDensity_evolution μ hU
    (fun x => (hw.1 x).of_le (by simp)) hR.1 hfj.1 hws.continuousOn hw₁
      hR.2 hfj.2 hn hevol n ht

/-- Jointly smooth integrands have smooth actual compact Ricci-flow integrals
on the original regular open time domain, in arbitrary Banach targets. -/
theorem contDiffOn_riemannianIntegral_of_isSolutionOn
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {f : ℝ → M → V} {U : Set ℝ} (hU : IsOpen U) (hUD : U ⊆ D.regular)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ)) :
    ContDiffOn ℝ ∞
      (fun s => ∫ x, f s x ∂riemannianVolumeMeasure I M (S.base.metric s)) U := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let q := S.base.metric 0
  let μ := riemannianVolumeMeasure I M q
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  let w : ℝ → M → ℝ := fun s x => riemannianVolumeDensity q (S.base.metric s) x
  have hws : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (U ×ˢ univ) :=
    (riemannianVolumeDensity_contMDiffOn_of_metricFamilySmoothOn
      (G := S.family) hS.smoothMetric q).mono (prod_mono hUD Subset.rfl)
  have hw := timeRegularity hU hws
  have hfj := timeRegularity hU hf
  have hn (s : ℝ) (_ : s ∈ U) (x : M) : 0 ≤ w s x :=
    (riemannianVolumeDensity_pos q (S.base.metric s) x).le
  have heq (s : ℝ) : riemannianVolumeMeasure I M (S.base.metric s) =
      μ.withDensity (fun x => ENNReal.ofReal (w s x)) :=
    riemannianVolumeMeasure_eq_withDensity q (S.base.metric s)
  simpa only [heq] using
    contDiffOn_integral_withDensity_ofReal_compactOn μ hU hw.1 hfj.1 hw.2 hfj.2 hn

end DifferentialGeometry.PDE.RicciFlow
