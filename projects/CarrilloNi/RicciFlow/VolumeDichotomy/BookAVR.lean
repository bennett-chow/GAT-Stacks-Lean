/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarCore
import RicciFlow.VolumeDichotomy.AVR
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The bounded-scalar alternative from MSM293 Proposition 2.18

Literature source: Chow–Kotschwar–Munteanu, *Ricci Solitons in Dimensions
4 and Higher*, MSM293, Chapter 2, Proposition 2.18, source
`MSM293/tex/Chapter-02.tex`, label `AVR_Conical`.

Only that external proposition is a literature input. Its complete noncompact
four-dimensional and bounded-scalar hypotheses are retained. The sequence
formulation uses properness of the normalized potential to express escape to
infinity. The global scalar gap below is proved by compactness and contradiction;
it is neither an input nor a reformulation of the imported proposition.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Failure of a uniform gap for a positive continuous function produces
small values escaping every potential level. Properness controls the core. -/
theorem exists_scalar_decay_sequence_of_no_uniform_gap
    {X : Type*} [TopologicalSpace X] {potential scalar : X → ℝ}
    (hproper : Tendsto potential (cocompact X) atTop)
    (hcont : Continuous scalar) (hpos : ∀ x, 0 < scalar x)
    (hgap : ¬ (∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ scalar x)) :
    ∃ xs : ℕ → X, Tendsto (fun n => potential (xs n)) atTop atTop ∧
      Tendsto (fun n => scalar (xs n)) atTop (𝓝 0) := by
  classical
  have hsmall (n : ℕ) : ∃ x, (n : ℝ) ≤ potential x ∧ scalar x < 1 / ((n : ℝ) + 1) := by
    by_contra hh
    push Not at hh
    apply hgap
    apply uniform_positive_lower_bound_of_exterior hproper hcont hpos
    exact ⟨n, 1 / ((n : ℝ) + 1), by positivity, hh⟩
  choose xs hxs using hsmall
  refine ⟨xs, ?_, ?_⟩
  · exact tendsto_atTop_mono (fun n => (hxs n).1) tendsto_natCast_atTop_atTop
  · exact squeeze_zero (fun n => (hpos (xs n)).le) (fun n => (hxs n).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat

section Shrinker
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- Exact sequence form of MSM293 Proposition 2.18. This names the external
literature input; it is not claimed as a kernel-checked geometric theorem. -/
def MSM293ScalarDecayPositiveAVRStatement (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  normalizedGradientRicciSoliton g f → Module.finrank ℝ E = 4 →
    ¬ IsCompact (univ : Set M) → BddAbove (range (metricScalarAt g)) →
    (¬ ∀ x, metricRm04At g x = 0) →
    ∀ xs : ℕ → M, Tendsto (fun n => f (xs n)) atTop atTop →
      Tendsto (fun n => metricScalarAt g (xs n)) atTop (𝓝 0) →
      ∀ o : M, PositiveVolumeRatio g o

/-- The bounded-scalar zero-AVR branch has a uniform positive scalar gap.
Nonflatness is separate; the only external book input is Proposition 2.18. -/
theorem scalar_lower_bound_of_zero_avr_bounded_scalar
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (hnoncompact : ¬ IsCompact (univ : Set M))
    (hbounded : BddAbove (range (metricScalarAt g)))
    (hbook : MSM293ScalarDecayPositiveAVRStatement g f)
    (hnonflat : ¬ (∀ x, metricRm04At g x = 0))
    {o : M} (hzero : BallVolumeRatioLimit g o 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ metricScalarAt g x := by
  by_contra hgap
  obtain ⟨xs, hfseq, hSseq⟩ := exists_scalar_decay_sequence_of_no_uniform_gap
    (normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn)
    (metricScalar_smooth g).continuous (shrinker_scalar_pos_of_nonflat hn hnonflat) hgap
  obtain ⟨_, L, hL, hlim⟩ := hbook hn hdim hnoncompact hbounded hnonflat xs hfseq hSseq o
  have heq : L = 0 := tendsto_nhds_unique hlim hzero
  exact (ne_of_gt hL) heq

end Shrinker
end RicciFlow.VolumeDichotomy
