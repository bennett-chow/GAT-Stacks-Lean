/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarGeneric

/-! # The good-region child in subsequence form

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5894–5914. The source
argues "after passing to a subsequence": the `𝔽`-limit `eq_F_convergence_codim_2`
and the smooth convergence on its regular part are obtained only along
subsequences. This file records that the subsequence form of the good-region
child is equivalent to `CodimTwoGoodRegionStatementGen`.

* `CodimTwoBadRowGen.HasGoodRegions Z θ ε`: the conclusion for one row.
* `CodimTwoGoodRegionSubseqStatementGen E n`: every bad sequence with tolerances
  tending to zero has a subsequence along which, eventually, the rows have good
  regions.
* `codimTwoGoodRegionGen_iff_subseq`: the two forms are equivalent (every
  subsequence of bad rows is again such a sequence).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- One row has good regions for the band `[T - 2θ, T - θ]` at level `ε`: measurable
regions with `|R| ≤ ε` and an integrable majorant of the conjugate mass of their
complements with band integral at most `ε`. -/
def CodimTwoBadRowGen.HasGoodRegions {n : ℕ} {Y : ℝ} (Z : CodimTwoBadRowGen.{u} E n Y)
    (θ ε : ℝ) : Prop :=
  ∃ (U : ℝ → Set Z.M) (b : ℝ → ℝ),
    (∀ t, MeasurableSet (U t)) ∧
    (∀ t ∈ Icc (Z.T - 2 * θ) (Z.T - θ), ∀ x ∈ U t,
      |metricScalarAt (Z.S.base.metric t) x| ≤ ε) ∧
    (∀ t ∈ Icc (Z.T - 2 * θ) (Z.T - θ),
      (conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t).real (U t)ᶜ ≤ b t) ∧
    IntegrableOn b (Icc (Z.T - 2 * θ) (Z.T - θ)) ∧
    (∫ t in (Z.T - 2 * θ)..(Z.T - θ), b t) ≤ ε

variable (E) in
/-- **Good regions, subsequence form (lines 5894–5914).** Every sequence of bad rows
with tolerances tending to zero has, for each band and level, a subsequence along
which the rows eventually have good regions. -/
def CodimTwoGoodRegionSubseqStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ θ ∈ Ioc (0 : ℝ) (1 / 4), ∀ ε : ℝ, 0 < ε →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ i in atTop, (X (φ i)).HasGoodRegions θ ε

/-- The subsequence form of the good-region child is equivalent to the child. -/
theorem codimTwoGoodRegionGen_iff_subseq {n : ℕ} :
    CodimTwoGoodRegionStatementGen.{u} E n ↔ CodimTwoGoodRegionSubseqStatementGen.{u} E n := by
  constructor
  · intro h hdim Y X hlim θ hθ ε hε
    exact ⟨id, strictMono_id, h hdim Y X hlim θ hθ ε hε⟩
  · intro h hdim Y X hlim θ hθ ε hε
    by_contra hnot
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hnot)
    obtain ⟨ψ, -, hev⟩ := h hdim Y (fun i => X (φ i)) (hlim.comp hφ.tendsto_atTop) θ hθ ε hε
    obtain ⟨i, hi⟩ := hev.exists
    exact hbad (ψ i) hi

/-- **The generic flat-limit scalar step over the subsequence form.** -/
theorem codimTwoFlatLimitScalarGen_of_goodRegions_subseq {n : ℕ}
    (h : CodimTwoGoodRegionSubseqStatementGen.{u} E n) :
    CodimTwoFlatLimitScalarStatementGen.{u} E n :=
  codimTwoFlatLimitScalarGen_of_goodRegions (codimTwoGoodRegionGen_iff_subseq.mpr h)

end RicciFlow.Bamler.Structure
