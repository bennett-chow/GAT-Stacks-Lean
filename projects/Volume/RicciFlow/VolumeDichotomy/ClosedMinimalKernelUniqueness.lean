/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedModelMinimalKernels

/-! # Uniqueness of the chosen strict-past measure family -/
noncomputable section
open Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Minimality in both directions identifies the represented measures on every
strict-past slice, without any probability hypothesis. -/
theorem HasMinimalRescaledPoleKernels.eq_on_past
    {μ ν : M → ℝ → Measure M} (H : HasMinimalRescaledPoleKernels hn μ)
    (H' : HasMinimalRescaledPoleKernels hn ν) (p : M) {t : ℝ} (ht : t < 0) :
    μ p t = ν p t := by
  have ht' : t ∈ Ioo (t - 1) 0 := ⟨by linarith, ht⟩
  obtain ⟨k, hk⟩ := H 1 (t - 1) 0 zero_lt_one (by linarith) zero_lt_one p
  obtain ⟨k', hk'⟩ := H' 1 (t - 1) 0 zero_lt_one (by linarith) zero_lt_one p
  have he : k t = k' t := funext fun x => le_antisymm
    (hk.minimal k' hk'.fundamental t ht' x) (hk'.minimal k hk.fundamental t ht' x)
  have hm := hk.represents t ht'
  rw [he, hk'.represents t ht'] at hm
  simpa only [transportedPoleMeasure_zero, div_one] using hm.symm

/-- The classical witness supplies exactly one family of measurable time kernels
with minimal rescaled rows and the specified extension by Dirac mass. -/
theorem CandidateCanonicalLimitWitness.existsUnique_minimal_markov_pole_family
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) :
    ∃! κ : M → Kernel ℝ M, (∀ p, IsMarkovKernel (κ p)) ∧
      HasMinimalRescaledPoleKernels hn (fun p t => κ p t) ∧
      ∀ p t, 0 ≤ t → κ p t = Measure.dirac p := by
  obtain ⟨κ, hκ, hmin, hfuture⟩ := W.exists_minimal_markov_pole_family
  refine ⟨κ, ⟨hκ, hmin, hfuture⟩, ?_⟩
  rintro ν ⟨_, hmin', hfuture'⟩
  funext p
  ext t A
  change ν p t A = κ p t A
  rcases lt_or_ge t 0 with ht | ht
  · rw [hmin'.eq_on_past hmin p ht]
  · rw [hfuture' p t ht, hfuture p t ht]

end RicciFlow.VolumeDichotomy
