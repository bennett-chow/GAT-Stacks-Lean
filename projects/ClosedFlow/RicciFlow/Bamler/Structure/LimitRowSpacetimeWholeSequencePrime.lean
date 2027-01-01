/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGluePointTendsto
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTests

/-! # The whole-sequence principle for glued maps tied to the convergence

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(c),
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

`limitRowSpacetimeWholeSequence'_of_tests` proves the frozen
`LimitRowSpacetimeWholeSequenceStatement' E` (`LimitRowSpacetimeGluePointTendsto.lean`) from two
children, by `exists_eventually_tests_of_forall_subseq` applied to the conjunction of their
tests:

* `LimitRowWholePrimeMapsTestsStatement E`: the countable determination of
  `LimitRowSpacetimeMapsAlong'` (as `LimitRowAlongWholeTestsStatement E`) by tests on the stage
  maps alone, whose conclusion keeps the maps: maps passing every test eventually are the maps
  of glued maps along the whole sequence;
* `LimitRowWholePrimePointTestsStatement E`: countably many tests on the stage maps, passed
  eventually by the maps of every `LimitRowSpacetimeMapsAlong''` along a subsequence, such that
  glued maps along the whole sequence whose maps pass them satisfy the point clause.

The tests of the second child are needed: the point clause is not determined by the other
fields, since composing the maps with an automorphism of the limit pair preserving `ℛ*` keeps
every field of `LimitRowSpacetimeMapsAlong'` but moves the within-`C` limits of the row points.

The file imports only `LimitRowSpacetimeGluePointTendsto` and `LimitRowAlongWholeTests`, whose
closures contain no `NashTransfer`, `Cor172Chain`, `ConeLimitCentred`, `Box210` or `StarCover`
module.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (countable determination of the glued maps, keeping the maps).** In the situation
of the core there are countably many tests `Q j k` on stage maps into `Z (φ k)` such that
(i) the maps of glued maps along every subsequence `κ` pass every test eventually (at the
indices `κ k`), and (ii) maps `ψ` passing every test eventually are the maps of glued maps
along the whole sequence.

*Why true.* This is `LimitRowAlongWholeTestsStatement E` with the tests read on the maps only
(the tests of `limitRowAlongWholeTests_of_children` read only the map), and with the maps kept
in (ii): the assembly there builds the glued maps from `LimitRowGlueEventual` with
`map := ψ`, and the threshold diagonal of the core changes only the domains. -/
def LimitRowWholePrimeMapsTestsStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∃ Q : ℕ → ∀ k : ℕ, (R.flow.SpaceTime → (Z (φ k)).M) → Prop,
        (∀ κ : ℕ → ℕ, StrictMono κ →
          ∀ D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ,
          ∀ j, ∀ᶠ k in atTop, Q j (κ k) (D.map k)) ∧
        ∀ ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ k)).M,
          (∀ j, ∀ᶠ k in atTop, Q j k (ψ k)) →
          ∃ D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id, D.map = ψ

variable (E) in
/-- **Child (countable determination of the point clause).** In the situation of the core
there are countably many tests `Q j k` on stage maps into `Z (φ k)` such that (i) the maps of
every `LimitRowSpacetimeMapsAlong''` along a subsequence `κ` pass every test eventually (at the
indices `κ k`), and (ii) glued maps along the whole sequence whose maps pass every test
eventually satisfy Theorem 9.31(c): for `x ∈ ℛ*` and slab times `sₖ → t(x)`, the row points
`(D.map k x, sₖ)` converge to `x` within `C`.

*Why true.* Take a countable dense subset `{q_i}` of `ℛ*` (the regular part is second
countable) and, for each `q_i`, the fixed slab times `max(t(q_i), shiftStart_k)`. Convergence
within `C` along these times is a countable family of per-index conditions: for rational
`[a', b'] ⊆ (-∞, t(q_i))` and `m`, an exceptional set of measure `≤ 1/m` off which the embedded
backward kernels are `1/m`-close in `W₁` (every real compact interval of the past lies in a
rational one, and the per-`m` exceptional sets are glued by the diagonal of
`exists_eventually_tests_of_forall_subseq`). (i) is the point clause at `q_i`. (ii): for
`x ∈ ℛ*` and `sₖ → t(x)`, choose `q_i` near `x` in `ℛ*`. On the row side the `W₁` distance at
any earlier time between the backward kernels of `(ψ_k x, sₖ)` and `(ψ_k q_i, t(q_i))` is at
most the parabolic length of the image under `ψ_k` of a short space-time segment from `q_i` to
`x` in `ℛ*` plus a term from `|sₖ - t(x)|`, both small uniformly in large `k` by the joint metric
and time-vector fields and the curvature-radius floor (the backward kernels are `1`-Lipschitz in
`W₁` at a fixed time, and Shi-type interior bounds control their time variation); on the limit
side `ν_{q_i}` is `W₁`-close to `ν_x` at the same earlier times since `x` is regular. The
embeddings of `C` are isometric, so the triangle inequality concludes. -/
def LimitRowWholePrimePointTestsStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∃ Q : ℕ → ∀ k : ℕ, (R.flow.SpaceTime → (Z (φ k)).M) → Prop,
        (∀ κ : ℕ → ℕ, StrictMono κ →
          ∀ D : LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat κ,
          ∀ j, ∀ᶠ k in atTop, Q j (κ k) (D.map k)) ∧
        ∀ D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id,
          (∀ j, ∀ᶠ k in atTop, Q j k (D.map k)) →
          ∀ x ∈ limitRowStar Z φ R C M a hI hIn hcompat, ∀ s : ℕ → ℝ,
            Tendsto s atTop (𝓝 (x.time : ℝ)) → (∀ k, s k ∈ Ico (Z (φ k)).shiftStart 0) →
            LimitRowAlongPointsConverge C id s (fun k => D.map k x) x

/-- **The whole-sequence principle for glued maps tied to the convergence**, over the two
children (`exists_eventually_tests_of_forall_subseq` for the conjunction of their tests). -/
theorem limitRowSpacetimeWholeSequence'_of_tests
    (hmaps : LimitRowWholePrimeMapsTestsStatement.{u} E)
    (hpt : LimitRowWholePrimePointTestsStatement.{u} E) :
    LimitRowSpacetimeWholeSequenceStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat hsub
  obtain ⟨Q, hQ1, hQ2⟩ := hmaps Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  obtain ⟨P, hP1, hP2⟩ := hpt Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  have hne : ∀ k, Nonempty (R.flow.SpaceTime → (Z (φ k)).M) :=
    fun k => ⟨fun _ => (Z (φ k)).p⟩
  obtain ⟨ψ, hψ⟩ := exists_eventually_tests_of_forall_subseq
    (X := fun k => R.flow.SpaceTime → (Z (φ k)).M) (fun j k f => Q j k f ∧ P j k f)
    (fun σ hσ => by
      obtain ⟨ns, hns, ⟨D⟩⟩ := hsub σ hσ
      exact ⟨ns, hns, D.map, fun j =>
        (hQ1 (σ ∘ ns) (hσ.comp hns) D.toLimitRowSpacetimeMapsAlong' j).and
          (hP1 (σ ∘ ns) (hσ.comp hns) D j)⟩)
  obtain ⟨D, hD⟩ := hQ2 ψ fun j => (hψ j).mono fun _ h => h.1
  subst hD
  exact ⟨{ D with point_tendsto := hP2 D fun j => (hψ j).mono fun _ h => h.2 }⟩

end RicciFlow.Bamler.Structure
