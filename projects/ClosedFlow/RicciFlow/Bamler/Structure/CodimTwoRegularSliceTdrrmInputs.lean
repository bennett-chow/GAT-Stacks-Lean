/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialAveragedRows
import RicciFlow.Bamler.Structure.CodimTwoRegularSliceConeDataAtAgeProof
import RicciFlow.Bamler.Structure.RowSliceRegularConvergenceProof
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmProved

/-! # The Claim `eq_tdrrm_q_bound` on the regular slice `ℛ_{-a}`, frozen over its inputs

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`,
the Claim `eq_tdrrm_q_bound` (lines 5803–5836), with `k = n - 1`, `Δ = 1` (line 5925).

`CodimTwoTdrrmQBoundStatementGen E n` is the Claim as a named child over its three inputs:

* `NoncollapsedRFLimitTdrrmStatement` (`Lem_tdrrm`; proved, `noncollapsedRFLimitTdrrm`);
* `WorkingAssumptionStatement E 1` (`Aspt_working_ass` at the staged level `Δ = 1`; the source
  proves it at line 4595 from `Prop_eps_regularity_np2`);
* `LimitRowAlmostRadialAveragedStatement E (n - 1)` (`Prop_construction_almost_radial` in
  time-averaged form; proved, `limitRowAlmostRadialAveraged`).

Its conclusion `CodimTwoTdrrmQBoundConclusionGen E n` is about the regular slice manifold
`ℛ_{-a} = SliceManifold R.flow (-a) n` with its slice metric, for every slice convergence `L`
of the rows along a subsequence onto it whose chart images converge within `C` to the points of
`ℛ_{-a}` (the point identification of Bamler II, Theorem 9.31(c)), and for every pair of limits
`y∞`, `q∞` of the coordinates and radial functions along a further subsequence: there is
`c > 0` with `B_g(z, c √q∞(z))` relatively compact in `ℛ_{-a}` for every `z ∈ {q∞ > 0}`.

`codimTwoTdrrmQBound_of_workingAssumption` discharges the two proved inputs, so the Claim rests
on the child and `WorkingAssumptionStatement E 1` alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **The conclusion of the Claim `eq_tdrrm_q_bound` on `ℛ_{-a}`** (lines 5803–5836, `k = n - 1`):
see the module docstring. -/
def CodimTwoTdrrmQBoundConclusionGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-a)
        (MetricFlow.SliceManifold.metric R.flow (-a) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -a)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-a) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-a) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
        ∃ c : ℝ, 0 < c ∧ ∀ z, 0 < q z →
          IsCompact (closure {w | riemannianEDistOf (I := 𝓡 n)
            (MetricFlow.SliceManifold.metric R.flow (-a) n) z w <
              ENNReal.ofReal (c * Real.sqrt (q z))})

variable (E) in
/-- **Child (the Claim `eq_tdrrm_q_bound`; lines 5803–5836).** Over `Lem_tdrrm`, the working
assumption at `Δ = 1` and the time-averaged almost-radial Proposition, the conclusion
`CodimTwoTdrrmQBoundConclusionGen E n`.

Why true (the source's proof). Let `z ∈ ℛ_{-a}` with `q∞(z) > 0`; the chart points
`x'ᵢ = ψᵢ(z)` converge to `z` within `C` (the point identification), and lie in `P*(xᵢ, 0; r)`
for one `r` (`Lem_nu_Pstar_bound`); almost selfsimilarity gives `𝒩_{xᵢ,0}(r²) ≥ -Y - 1`. By
`Prop_extending_splitting_maps_almost_radial` (fed by the time-averaged almost-radial
estimates), if `τ'⁻¹ ∫∫_{[t'ᵢ-2τ', t'ᵢ-τ']} (qᵢ)₊ dν_{x'ᵢ} ≥ (λr)²` for infinitely many `i`, the
points `(x'ᵢ, t'ᵢ)` are strongly `(n, βλr, ε)`-split and, the rows being almost static,
`Aspt_working_ass` at `Δ = 1` (alternative (ii), `n + 1 - Δ = n`) and `Lem_tdrrm` give
`r̃_Rm(z) ≥ c(Y) λ r` with the parabolic neighbourhood of radius `c λ r` relatively compact in
`ℛ`. By `H_n`-concentration and `qᵢ ∘ ψᵢ → q∞` the hypothesis holds for small `τ'` once
`q∞(z) > r²`; hence the `d_{-a}`-ball of radius `c √q∞(z)` is relatively compact in `ℛ_{-a}`,
and the intrinsic ball of `g` lies in it (`d_{-a} ≤ d_g` on `ℛ_{-a}`). The constant `c`
depends only on `Y`. -/
def CodimTwoTdrrmQBoundStatementGen (n : ℕ) : Prop :=
  NoncollapsedRFLimitTdrrmStatement → WorkingAssumptionStatement.{u} E 1 →
    LimitRowAlmostRadialAveragedStatement.{u} E (codimTwoSplitDim n) →
    CodimTwoTdrrmQBoundConclusionGen.{u} E n

/-- **The Claim over the working assumption at `Δ = 1`**, the two proved inputs discharged. -/
theorem codimTwoTdrrmQBound_of_workingAssumption {n : ℕ}
    (hClaim : CodimTwoTdrrmQBoundStatementGen.{u} E n)
    (hWA : WorkingAssumptionStatement.{u} E 1) : CodimTwoTdrrmQBoundConclusionGen.{u} E n :=
  hClaim noncollapsedRFLimitTdrrm hWA (limitRowAlmostRadialAveraged _)

end RicciFlow.Bamler.Structure
