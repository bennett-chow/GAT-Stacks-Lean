/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralEvaluation

/-! Joint smoothness from actual parameter regularity at every Sobolev order. -/

noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- Smoothness at one parameter in every scalar Sobolev norm gives joint
smoothness at that parameter and any target point. The parameter set may
have boundary, and no neighborhood uniform in Sobolev order is assumed. -/
theorem contMDiffWithinAt_uncurry_of_smoothScalarToHs (g : SmoothRiemannianMetric I M)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set V) (f : V → C^∞⟮I, M; ℝ⟯) (p : V) (y : M)
    (hf : ∀ k : ℕ, ContDiffWithinAt ℝ ∞ (fun z => smoothScalarToHs g (k : ℝ) (f z)) U p) :
    ContMDiffWithinAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => f z.1 z.2) (U ×ˢ univ) (p, y) := by
  rw [contMDiffWithinAt_infty]
  intro n
  let k := Module.finrank ℝ E / 2 + 1 + n + 1
  have he := (scalarHsEvaluation_contMDiff g n).comp_contMDiffOn
    (contMDiffOn_snd (I := 𝓘(ℝ, V)) (J := I) (s := (univ : Set (V × M))))
  have he' := he (p, y) (mem_univ _)
  rw [contMDiffWithinAt_univ] at he'
  have hparam := ((hf k).of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).contMDiffWithinAt.comp (p, y)
    (contMDiffWithinAt_fst (I := 𝓘(ℝ, V)) (J := I) (s := U ×ˢ (univ : Set M)))
      (fun _ hz => hz.1)
  apply (he'.contMDiffWithinAt.clm_apply hparam).congr
  · intro z _
    exact (scalarHsEvaluation_smoothScalarToHs g k (by omega) z.2 (f z.1)).symm
  · exact (scalarHsEvaluation_smoothScalarToHs g k (by omega) y (f p)).symm

/-- A family smooth in every scalar Sobolev norm is jointly smooth in its
parameter and target point. The conclusion includes all mixed derivatives;
it follows by composition with operator-norm smooth point evaluation. -/
theorem contMDiffOn_uncurry_of_smoothScalarToHs (g : SmoothRiemannianMetric I M)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set V) (f : V → C^∞⟮I, M; ℝ⟯)
    (hf : ∀ k : ℕ, ContDiffOn ℝ ∞ (fun p => smoothScalarToHs g (k : ℝ) (f p)) U) :
    ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => f z.1 z.2) (U ×ˢ univ) := by
  intro z hz
  exact contMDiffWithinAt_uncurry_of_smoothScalarToHs g U f z.1 z.2
    (fun k => hf k z.1 hz.1)

end RicciFlow.Analysis
