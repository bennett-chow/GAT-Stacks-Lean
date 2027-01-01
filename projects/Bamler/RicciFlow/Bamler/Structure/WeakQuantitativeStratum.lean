/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingPoint
import RicciFlow.Bamler.Structure.AlmostStatic

/-! # The integral quantitative strata

Bamler III, arXiv:2009.03243v2, `Def_SS_weak`. The upper scale is an
extended nonnegative real, including infinity. For the source domain
0 < r₁ < r₂ this is the literal open scale interval. Staticity retains
the source's unnormalized scalar-mean bound; no rescaling is asserted.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Points in the actual flow time domain which, at every intermediate
scale, satisfy neither selfsimilar splitting in k+1 dimensions nor
selfsimilar static splitting in k-1 dimensions. The latter uses signed
subtraction, so k=0 and k=1 impose no splitting requirement in the static
alternative. Indices above n+2 remain defined by the same formula. -/
def weakQuantitativeStratum {J : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (ε : ℝ) (k : ℕ) (r₁ : ℝ) (r₂ : ℝ≥0∞) : Set (M × ℝ) :=
  {z | z.2 ∈ J.carrier ∧ ∀ r : ℝ, r₁ < r → ENNReal.ofReal r < r₂ →
    ¬ (IsAlmostSelfsimilar S K z.2 ε r z.1 ∧
      IsWeaklySplit S.base.metric K z.2 ε r z.1 ((k : ℤ) + 1)) ∧
    ¬ (IsAlmostSelfsimilar S K z.2 ε r z.1 ∧
      IsAlmostStatic S K z.2 ε r z.1 ∧
      IsWeaklySplit S.base.metric K z.2 ε r z.1 ((k : ℤ) - 1))}

/-- Coordinate selection gives the nesting of the source's effective
strata, without kernel equations or restrictions on the scale interval. -/
theorem weakQuantitativeStratum_mono_dimension
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (ε : ℝ) (r₁ : ℝ) (r₂ : ℝ≥0∞) {k l : ℕ} (hkl : k ≤ l) :
    weakQuantitativeStratum S K ε k r₁ r₂ ⊆ weakQuantitativeStratum S K ε l r₁ r₂ := by
  rintro z ⟨ht, hz⟩
  refine ⟨ht, fun r hr₁ hr₂ => ⟨?_, ?_⟩⟩
  · rintro ⟨hs, hw⟩
    exact (hz r hr₁ hr₂).1 ⟨hs, hw.mono_dimension (by omega)⟩
  · rintro ⟨hs, hstatic, hw⟩
    exact (hz r hr₁ hr₂).2 ⟨hs, hstatic, hw.mono_dimension (by omega)⟩

/-- Restricting the tested scale interval enlarges the stratum. This
includes infinite upper endpoints and empty intervals. -/
theorem weakQuantitativeStratum_mono_interval
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (ε : ℝ) (k : ℕ) {r₁ r₁' : ℝ} {r₂ r₂' : ℝ≥0∞}
    (hlo : r₁ ≤ r₁') (hhi : r₂' ≤ r₂) :
    weakQuantitativeStratum S K ε k r₁ r₂ ⊆ weakQuantitativeStratum S K ε k r₁' r₂' := by
  rintro z ⟨ht, hz⟩
  exact ⟨ht, fun r hr₁ hr₂ => hz r (hlo.trans_lt hr₁) (hr₂.trans_le hhi)⟩

/-- For tolerances in the source's nondegenerate range, increasing the
tolerance shrinks the stratum. No comparison across epsilon=1 is asserted. -/
theorem weakQuantitativeStratum_antitone_tolerance
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    {δ ε : ℝ} (k : ℕ) (r₁ : ℝ) (r₂ : ℝ≥0∞) (hδε : δ ≤ ε) (hε : ε < 1) :
    weakQuantitativeStratum S K ε k r₁ r₂ ⊆ weakQuantitativeStratum S K δ k r₁ r₂ := by
  rintro z ⟨ht, hz⟩
  refine ⟨ht, fun r hr₁ hr₂ => ⟨?_, ?_⟩⟩
  · rintro ⟨hs, hw⟩
    exact (hz r hr₁ hr₂).1 ⟨hs.mono hδε hε, hw.mono hs.epsilon_pos hδε⟩
  · rintro ⟨hs, hstatic, hw⟩
    exact (hz r hr₁ hr₂).2
      ⟨hs.mono hδε hε, hstatic.mono hδε hε, hw.mono hs.epsilon_pos hδε⟩

/-- In the lowest two strata, an intermediate selfsimilar scale cannot
also be static: the source's k-1 splitting condition is automatic. -/
theorem not_isAlmostStatic_of_mem_weakQuantitativeStratum_of_le_one
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {ε r₁ r T : ℝ} {r₂ : ℝ≥0∞} {p : M} {k : ℕ}
    (hz : (p, T) ∈ weakQuantitativeStratum S K ε k r₁ r₂)
    (hk : k ≤ 1) (hr₁ : r₁ < r) (hr₂ : ENNReal.ofReal r < r₂)
    (hs : IsAlmostSelfsimilar S K T ε r p) :
    ¬ IsAlmostStatic S K T ε r p := by
  intro hstatic
  exact (hz.2 r hr₁ hr₂).2 ⟨hs, hstatic,
    isWeaklySplit_of_nonpos S.base.metric K T ε r p (by omega)⟩

/-- The literal almost-selfsimilar predicate requires epsilon<1. Hence
for epsilon>=1 the literal integral stratum is the whole flow time domain;
using a small-tolerance extension would be a separate definition. -/
theorem weakQuantitativeStratum_eq_time_domain_of_one_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    {ε : ℝ} (k : ℕ) (r₁ : ℝ) (r₂ : ℝ≥0∞) (hε : 1 ≤ ε) :
    weakQuantitativeStratum S K ε k r₁ r₂ = univ ×ˢ J.carrier := by
  ext z
  constructor
  · intro hz
    exact ⟨mem_univ _, hz.1⟩
  · intro hz
    exact ⟨hz.2, fun _ _ _ =>
      ⟨fun h => (not_lt_of_ge hε) h.1.epsilon_lt_one,
        fun h => (not_lt_of_ge hε) h.1.epsilon_lt_one⟩⟩

end RicciFlow.Bamler.Structure
