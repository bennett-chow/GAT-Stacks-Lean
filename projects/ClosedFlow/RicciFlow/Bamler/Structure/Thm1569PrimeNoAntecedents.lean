/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569BackwardNonSurvivorNullProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.ChartGradientFlowProof

/-! # Theorem 15.69 without the unprimed Nash-transfer core and Lemma 15.27 antecedents

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69 (`Thm_limit_from_selfsimilar`,
TeX l.5581), proof paragraph "Next, suppose that `Δ ≥ 3`" (TeX l.5722–5726).

In the chain `thm1569_of_children` (`Thm1569SelfSimilar.lean`), the unprimed
`NashTransferCoreStatement` and `Lem1527Statement` are only threaded as antecedents through
`Thm1569CompletenessStatement` into its open leaves (LimitCutoff, BackwardCutoffMass,
SurvivorTransport, EndpointLimit); no glue step uses them. This file restates the leaves and the
intermediate nodes without those two antecedents (primed siblings: the same text with the line
`NashTransferCoreStatement E → (∀ [NeZero n], Lem1527Statement n Δ) →` deleted), redoes the glue
(the proofs are the unprimed ones with the two names no longer threaded) and closes
`Thm1569Statement` in `thm1569'_of_children` and `thm1569'_of_leaves`.

* The endpoint-limit leaf is the only one whose source proof cites Theorem 15.45(c); it keeps
  that input in the form of Lane B's primed core `NashTransferCoreStatement'`
  (`NashSupportRowPrime.lean`, closed in `nashTransferCore'_of_children`), which becomes a
  binder of the composed closer.
* The proved leaves (local flow lines, openness of survivors) are reproved here without the
  antecedents; the local flow line proof is the one of
  `thm1569LocalFlowLine_of_chartGradientFlow` with the ODE child `chartGradientFlow`.
* Each primed leaf implies its unprimed sibling (`thm1569LimitCutoffStatement_of_prime`, …), so
  the primed leaves are no weaker than what the unprimed chain asked for, and on paper they are
  the same mathematical assertions (the dropped antecedents are theorems of the source:
  Theorem 15.45(a),(c) and Lemma 15.27).

Removed from the 15.69 route with these antecedents: `MetricFlowPairIndexInjectiveStatement`,
`NashTransferIntrinsicConvergenceStatement`, `NashSmallScaleNullAeStatement`,
`NashSmallScaleLowerBoundStatement`, Lem 15.9(b) and `Lem1527RegularBeforeTop`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The four open leaves, primed -/

variable (E) in
/-- **Leaf (Lemma 15.27 on the limit, with clause (b6) for `∂_𝔱 - ∇f`), primed.**
`Thm1569LimitCutoffStatement` without the antecedents `NashTransferCoreStatement E` and
`Lem1527Statement n Δ`. *Why true:* as for the unprimed leaf; the cutoff data are those of
Lemma 15.27 transported to the limit, which is available without the unprimed Lemma 15.27
statement (`Thm1560LimitCutoffNoLem1527.lean`, `thm1560LimitCutoff'_of_children`), and the
extra clause for flow lines of `∂_𝔱 - ∇f` uses (15.70) and Lemma 15.16(g) only. -/
def Thm1569LimitCutoffStatement' (n Δ : ℕ) : Prop :=
  LimitRowRegularStarStatement.{u} E →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
          (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
          ∃ (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
            0 < C₀ ∧ Thm1560IsLimitCutoff R hI hIn hcompat Δ C₀ Rad η ∧
            Thm1569FlowLineCutoff R.flow (thm1569Potential R.flow n x₀) η

variable (E) in
/-- **Leaf (cutoff mass bound for `∂_𝔱 - ∇f`), primed.** `Thm1569BackwardCutoffMassStatement`
without the two antecedents. *Why true:* the source argument (TeX l.5553–5566) uses the given
cutoff data, (15.70), (15.71), the heat kernel bound and Lemma 15.12, none of them through the
dropped antecedents. -/
def Thm1569BackwardCutoffMassStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
          (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
          Thm1560IsLimitCutoff R hI hIn hcompat Δ C₀ Rad η →
          Thm1569FlowLineCutoff R.flow (thm1569Potential R.flow n x₀) η →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J, σ₂ ≤ σ₁ → ∀ (hτ : 0 < a * -σ₁)
            (hs : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times), ∀ L : ℕ, ∃ Cst : ℝ,
            ∀ r : ℝ, 0 < r → r < 1 →
              thm1560NashMeasure R.flow (γ σ₁) hτ hs
                (thm1569CutoffMassSet R.flow (thm1569Potential R.flow n x₀) (γ σ₁) (a * -σ₁)
                  (((γ σ₂).time : ℝ) - a * -σ₂) hs η L r) ≤
              ENNReal.ofReal (Cst * Real.sqrt r)

variable (E) in
/-- **Leaf (the flow of `∂_𝔱 - ∇f` transports the potential on survivors), primed.**
`Thm1569SurvivorTransportStatement` without the two antecedents. *Why true:* the argument uses
only (15.70), (15.71) and `ν = K dg` on `ℛ` (Bamler II Thm 9.12(f)). -/
def Thm1569SurvivorTransportStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J, ∀ (G : ℝ → ℝ) (hτ₁ : 0 < a * -σ₁)
            (hs₁ : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times) (hτ₂ : 0 < a * -σ₂)
            (hs₂ : ((γ σ₂).time : ℝ) - a * -σ₂ ∈ R.times),
            ∫ y in thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                (((γ σ₂).time : ℝ) - a * -σ₂),
                G (-Real.log (R.flow.regularPartHeatKernel (γ σ₁) ⟨⟨_, hs₁⟩, y⟩) -
                  (n : ℝ) / 2 * Real.log (4 * Real.pi * (a * -σ₁)))
              ∂thm1560NashMeasure R.flow (γ σ₁) hτ₁ hs₁ =
            ∫ y in thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₂
                (((γ σ₁).time : ℝ) - a * -σ₁),
                G (-Real.log (R.flow.regularPartHeatKernel (γ σ₂) ⟨⟨_, hs₂⟩, y⟩) -
                  (n : ℝ) / 2 * Real.log (4 * Real.pi * (a * -σ₂)))
              ∂thm1560NashMeasure R.flow (γ σ₂) hτ₂ hs₂

variable (E) in
/-- **Leaf (convergence at a finite endpoint), primed.** `Thm1569EndpointLimitStatement` with the
antecedents `NashTransferCoreStatement E` and `Lem1527Statement n Δ` replaced by Lane B's primed
core `NashTransferCoreStatement' E` (Theorem 15.45(c), the only one of them the source proof
cites here; implied by the leaf with no antecedent at all). *Why true:* as for the unprimed
leaf: 15.45(c) through `NashTransferCoreStatement'` on far-tail windows, 15.45(b)'
(`Thm1545bStatement'`), (15.70) and the relative compactness of Lemma 15.27(b4), which is part
of the cutoff construction on the limit (`Thm1560LimitCutoffNoLem1527.lean`). -/
def Thm1569EndpointLimitStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Thm1545bStatement'.{u} E → Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  NashTransferCoreStatement'.{u} E →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J.Nonempty →
          J ⊆ Iio 0 → J ≠ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          (∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J,
            limitPointedNash R.flow n (γ σ₁) (a * -σ₁) =
              limitPointedNash R.flow n (γ σ₂) (a * -σ₂)) →
          ∀ σs ∈ closure J, σs ∉ J → σs < 0 →
            ∃ y ∈ R.flow.regularPart, (y.time : ℝ) = σs ∧ Tendsto γ (𝓝[J] σs) (𝓝 y)

/-! ## The primed leaves imply the unprimed ones -/

/-- The primed cutoff leaf implies the unprimed one. -/
theorem thm1569LimitCutoffStatement_of_prime {n Δ : ℕ}
    (h : Thm1569LimitCutoffStatement'.{u} E n Δ) : Thm1569LimitCutoffStatement.{u} E n Δ :=
  fun hstar _ hn hΔ h3 _ _ => h hstar hn hΔ h3

/-- The primed cutoff-mass leaf implies the unprimed one. -/
theorem thm1569BackwardCutoffMassStatement_of_prime {n Δ : ℕ}
    (h : Thm1569BackwardCutoffMassStatement'.{u} E n Δ) :
    Thm1569BackwardCutoffMassStatement.{u} E n Δ :=
  fun hn hΔ h3 _ _ => h hn hΔ h3

/-- The primed transport leaf implies the unprimed one. -/
theorem thm1569SurvivorTransportStatement_of_prime {n Δ : ℕ}
    (h : Thm1569SurvivorTransportStatement'.{u} E n Δ) :
    Thm1569SurvivorTransportStatement.{u} E n Δ :=
  fun hn hΔ h3 _ _ => h hn hΔ h3

/-- The primed endpoint leaf, with Lane B's primed core, implies the unprimed one. -/
theorem thm1569EndpointLimitStatement_of_prime {n Δ : ℕ}
    (h : Thm1569EndpointLimitStatement'.{u} E n Δ)
    (hN' : ∀ [NeZero (Module.finrank ℝ E)], NashTransferCoreStatement'.{u} E) :
    Thm1569EndpointLimitStatement.{u} E n Δ :=
  fun h1545 hn hΔ h3 _ _ => h h1545 hn hΔ h3 hN'

/-! ## Intermediate nodes, primed -/

variable (E) in
/-- `Thm1569NonSurvivorNullStatement` without the two antecedents. -/
def Thm1569NonSurvivorNullStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J, ∀ (hτ : 0 < a * -σ₁)
            (hs : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times),
            thm1560NashMeasure R.flow (γ σ₁) hτ hs
              (regularSlice R.flow ⟨_, hs⟩ \
                thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs
                  (((γ σ₂).time : ℝ) - a * -σ₂)) = 0

variable (E) in
/-- `Thm1569BackwardNonSurvivorNullStatement` without the two antecedents. -/
def Thm1569BackwardNonSurvivorNullStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J, σ₂ ≤ σ₁ → ∀ (hτ : 0 < a * -σ₁)
            (hs : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times),
            thm1560NashMeasure R.flow (γ σ₁) hτ hs
              (regularSlice R.flow ⟨_, hs⟩ \
                thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs
                  (((γ σ₂).time : ℝ) - a * -σ₂)) = 0

variable (E) in
/-- `Thm1569SurvivorsOpenStatement` without the two antecedents. -/
def Thm1569SurvivorsOpenStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (s s' : ℝ) (hs : s ∈ R.times), s < 0 → s' < 0 →
          IsOpen (thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs s')

variable (E) in
/-- `Thm1569EntropyConstancyStatement` without the two antecedents. -/
def Thm1569EntropyConstancyStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J,
            limitPointedNash R.flow n (γ σ₁) (a * -σ₁) =
              limitPointedNash R.flow n (γ σ₂) (a * -σ₂)

variable (E) in
/-- `Thm1569LocalFlowLineStatement` without the two antecedents. -/
def Thm1569LocalFlowLineStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ x ∈ R.flow.regularPart, (x.time : ℝ) < 0 →
          ∃ J : Set ℝ, IsOpen J ∧ J.OrdConnected ∧ (x.time : ℝ) ∈ J ∧ J ⊆ Iio 0 ∧
            ∃ γ : ℝ → R.flow.SpaceTime, γ x.time = x ∧
              Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J

variable (E) in
/-- `Thm1569ContinuationStatement` without the two antecedents. -/
def Thm1569ContinuationStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Thm1545bStatement'.{u} E → Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J.Nonempty →
          J ⊆ Iio 0 → J ≠ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          (∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J,
            limitPointedNash R.flow n (γ σ₁) (a * -σ₁) =
              limitPointedNash R.flow n (γ σ₂) (a * -σ₂)) →
          ∃ (J' : Set ℝ) (γ' : ℝ → R.flow.SpaceTime), IsOpen J' ∧ J'.OrdConnected ∧
            J ⊂ J' ∧ J' ⊆ Iio 0 ∧ EqOn γ' γ J ∧
            Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ' J'

variable (E) in
/-- **`Thm1569CompletenessStatement` without the two antecedents** (`Δ ≥ 3`: `∂_𝔱 - ∇f` is
complete on `(-∞, 0)`). -/
def Thm1569CompletenessStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ → Thm1569Complete R.flow n x₀

/-! ## The glue, primed -/

/-- **Backward non-survivors are null, primed**, over `ℛ ⊆ ℛ*` and the two primed cutoff leaves
(the proof of `thm1569BackwardNonSurvivorNull`). -/
theorem thm1569BackwardNonSurvivorNull' {n Δ : ℕ}
    (hstar : LimitRowRegularStarStatement.{u} E)
    (hcut : Thm1569LimitCutoffStatement'.{u} E n Δ)
    (hmass : Thm1569BackwardCutoffMassStatement'.{u} E n Δ) :
    Thm1569BackwardNonSurvivorNullStatement'.{u} E n Δ := by
  intro _ hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs hfl
    a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ hs
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hI : R.times.OrdConnected := by rw [hI0]; exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by
    rw [hI0]; exact ⟨-1, mem_Iic.2 (by norm_num), 0, mem_Iic.2 le_rfl, by norm_num⟩
  have hcompat := thm1560_compat hZ
  obtain ⟨C₀, Rad, η, -, hcd, hfc⟩ := hcut hstar hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W
    hB hsol hsc hker hI hIn hcompat
  have hM := hmass hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hI hIn hcompat
    C₀ Rad η hcd hfc J γ hJo hJc hJs hfl a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ hs
  set f := thm1569Potential R.flow n x₀ with hf
  set ν := thm1560NashMeasure R.flow (γ σ₁) hτ hs with hν
  set N := regularSlice R.flow ⟨_, hs⟩ \
    thm1569Survivors R.flow f hs (((γ σ₂).time : ℝ) - a * -σ₂) with hN
  have ht0 : ((γ σ₁).time : ℝ) - a * -σ₁ < 0 := by
    have ht₁ : ((γ σ₁).time : ℝ) = σ₁ := (hfl σ₁ hσ₁).1
    have hσ₁0 : σ₁ < 0 := hJs hσ₁
    rw [ht₁]; nlinarith
  -- the pieces `A L k`
  let A : ℕ → ℕ → Set (R.flow.Slice ⟨_, hs⟩) := fun L k => {y | y ∈ N ∧
    ∃ hy : (⟨⟨_, hs⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart,
      f ⟨⟨_, hs⟩, y⟩ ≤ L ∧ ∀ r : ℝ, 0 < r → r < 1 / ((k : ℝ) + 1) → η r ⟨_, hy⟩ = 1}
  have hcover : N ⊆ ⋃ L, ⋃ k, A L k := by
    intro y hy
    have hyr : (⟨⟨_, hs⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := hy.1
    obtain ⟨L, hL'⟩ := exists_nat_ge (f ⟨⟨_, hs⟩, y⟩)
    have ht0' : (((⟨_, hyr⟩ : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) < 0 := ht0
    obtain ⟨r₀, hr₀, hr₀b⟩ := exists_ofReal_two_mul_le (hcd.1 ⟨_, hyr⟩ ht0')
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr₀
    exact mem_iUnion.2 ⟨L, mem_iUnion.2 ⟨k, hy, hyr, hL', fun r hr hrk =>
      (hcd.2.2 r hr).2.2.1 _ ht0' (hr₀b r (hrk.trans hk))⟩⟩
  -- each piece is null
  have hnull : ∀ L k, ν (A L k) = 0 := by
    intro L k
    obtain ⟨Cst, hCst⟩ := hM L
    have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (Cst * Real.sqrt r)) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun r : ℝ => ENNReal.ofReal (Cst * Real.sqrt r)) (𝓝 0)
          (𝓝 (ENNReal.ofReal (Cst * Real.sqrt 0))) :=
        (ENNReal.continuous_ofReal.comp (continuous_const.mul Real.continuous_sqrt)).tendsto 0
      rw [Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hpos : (0 : ℝ) < min 1 (1 / ((k : ℝ) + 1)) := lt_min one_pos (by positivity)
    refine le_antisymm (ge_of_tendsto ht ?_) bot_le
    filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
    refine (measure_mono fun y hy => ?_).trans
      (hCst r hr.1 (lt_of_lt_of_le hr.2 (min_le_left _ _)))
    obtain ⟨hyN, hyr, hyf, hyη⟩ := hy
    exact ⟨hyN, hyr, hyf, hyη r hr.1 (lt_of_lt_of_le hr.2 (min_le_right _ _))⟩
  exact measure_mono_null hcover
    (measure_iUnion_null fun L => measure_iUnion_null fun k => hnull L k)

variable (E) in
/-- **Openness of survivors, primed, proved** (`thm1569_isOpen_survivors`). -/
theorem thm1569SurvivorsOpen' {n Δ : ℕ} : Thm1569SurvivorsOpenStatement'.{u} E n Δ := by
  intro _ _ _ _ Y Z _ φ R C hZ _ x₀ hx₀ W _ _ _ _ s s' hs _ _
  exact thm1569_isOpen_survivors hZ.2.1 hx₀ (thm1560_compat hZ) hs

/-- **Non-survivors are null, primed**, over the backward child, openness, transport and
Theorem 15.28(a),(b) (the proof of `thm1569NonSurvivorNull_of_children`). -/
theorem thm1569NonSurvivorNull'_of_children {n Δ : ℕ}
    (hcov : Thm1528CoverStatement.{u} E n Δ) (hsel : Thm1528RadiusSelectionStatement.{u} E)
    (hback : Thm1569BackwardNonSurvivorNullStatement'.{u} E n Δ)
    (hopen : Thm1569SurvivorsOpenStatement'.{u} E n Δ)
    (hT : Thm1569SurvivorTransportStatement'.{u} E n Δ) :
    Thm1569NonSurvivorNullStatement'.{u} E n Δ := by
  intro _ hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs hfl
    a ha σ₁ hσ₁ σ₂ hσ₂ hτ₁ hs₁
  rcases le_or_gt σ₂ σ₁ with hle | hgt
  · exact hback hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs
      hfl a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ₁ hs₁
  have hσ₁0 : σ₁ < 0 := hJs hσ₁
  have hσ₂0 : σ₂ < 0 := hJs hσ₂
  have ht₁ : ((γ σ₁).time : ℝ) = σ₁ := (hfl σ₁ hσ₁).1
  have ht₂ : ((γ σ₂).time : ℝ) = σ₂ := (hfl σ₂ hσ₂).1
  have hτ₂ := thm1569_scale_pos ha hσ₂0
  have hs₂ : ((γ σ₂).time : ℝ) - a * -σ₂ ∈ R.times :=
    (Set.ext_iff.1 hZ.2.1 _).2 (mem_Iic.2 (by rw [ht₂]; nlinarith))
  set f := thm1569Potential R.flow n x₀ with hf
  set ν₁ := thm1560NashMeasure R.flow (γ σ₁) hτ₁ hs₁ with hν₁
  set ν₂ := thm1560NashMeasure R.flow (γ σ₂) hτ₂ hs₂ with hν₂
  set S₁ := thm1569Survivors R.flow f hs₁ (((γ σ₂).time : ℝ) - a * -σ₂) with hS₁
  set S₂ := thm1569Survivors R.flow f hs₂ (((γ σ₁).time : ℝ) - a * -σ₁) with hS₂
  have hP₁ : IsProbabilityMeasure ν₁ := by
    rw [hν₁, thm1560NashMeasure]; infer_instance
  have hP₂ : IsProbabilityMeasure ν₂ := by
    rw [hν₂, thm1560NashMeasure]; infer_instance
  -- backward non-survivors from `γ σ₂`
  have hN₂ : ν₂ (regularSlice R.flow ⟨_, hs₂⟩ \ S₂) = 0 :=
    hback hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs
      hfl a ha σ₂ hσ₂ σ₁ hσ₁ hgt.le hτ₂ hs₂
  -- the singular slice is null
  have hsing : ν₂ {y | (⟨⟨_, hs₂⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart} = 0 := by
    have hts : (⟨((γ σ₂).time : ℝ) - a * -σ₂, hs₂⟩ : R.times) < (γ σ₂).time := by
      change ((γ σ₂).time : ℝ) - a * -σ₂ < (γ σ₂).time
      linarith
    exact thm1528SingularSlice_isMeasureZero hcov hsel hn hΔ h3 hlim hZ
      ⟨_, hs₂⟩ (by change ((γ σ₂).time : ℝ) - a * -σ₂ < 0; rw [ht₂]; nlinarith) _ hts
      (γ σ₂).point
  -- full mass of `S₂`
  have hS₂one : ν₂ S₂ = 1 := by
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = ν₂ univ := measure_univ.symm
      _ ≤ ν₂ ((regularSlice R.flow ⟨_, hs₂⟩ \ S₂ ∪
            {y | (⟨⟨_, hs₂⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart}) ∪ S₂) := by
          refine measure_mono fun y _ => ?_
          by_cases hy : y ∈ S₂
          · exact Or.inr hy
          · by_cases hr : (⟨⟨_, hs₂⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart
            · exact Or.inl (Or.inl ⟨hr, hy⟩)
            · exact Or.inl (Or.inr hr)
      _ ≤ ν₂ (regularSlice R.flow ⟨_, hs₂⟩ \ S₂ ∪
            {y | (⟨⟨_, hs₂⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart}) + ν₂ S₂ :=
          measure_union_le _ _
      _ ≤ (ν₂ (regularSlice R.flow ⟨_, hs₂⟩ \ S₂) +
            ν₂ {y | (⟨⟨_, hs₂⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart}) + ν₂ S₂ := by
          gcongr
          exact measure_union_le _ _
      _ = ν₂ S₂ := by rw [hN₂, hsing, zero_add, zero_add]
  -- transport with `G = 1`
  have hT' := hT hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs
    hfl a ha σ₁ hσ₁ σ₂ hσ₂ (fun _ => (1 : ℝ)) hτ₁ hs₁ hτ₂ hs₂
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hT'
  have hS₁one : ν₁ S₁ = 1 := by
    have h : ν₁.real S₁ = 1 := by
      rw [hT', measureReal_def, hS₂one, ENNReal.toReal_one]
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h
    exact h
  -- `S₁` is open, hence measurable
  have hX : MeasurableSet S₁ :=
    (hopen hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker _ _ hs₁
      (by rw [ht₁]; nlinarith) (by rw [ht₂]; nlinarith)).measurableSet
  refine measure_mono_null (fun y hy => hy.2) ?_
  exact (prob_compl_eq_zero_iff hX).2 hS₁one

/-- **Entropy constancy along flow lines, primed**, over its two children (the proof of
`thm1569EntropyConstancy_of_children`). -/
theorem thm1569EntropyConstancy'_of_children {n Δ : ℕ}
    (hN : Thm1569NonSurvivorNullStatement'.{u} E n Δ)
    (hT : Thm1569SurvivorTransportStatement'.{u} E n Δ) :
    Thm1569EntropyConstancyStatement'.{u} E n Δ := by
  intro _ hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs hfl
    a ha σ₁ hσ₁ σ₂ hσ₂
  have hσ₁0 : σ₁ < 0 := hJs hσ₁
  have hσ₂0 : σ₂ < 0 := hJs hσ₂
  have ht₁ : ((γ σ₁).time : ℝ) = σ₁ := (hfl σ₁ hσ₁).1
  have ht₂ : ((γ σ₂).time : ℝ) = σ₂ := (hfl σ₂ hσ₂).1
  have hτ₁ := thm1569_scale_pos ha hσ₁0
  have hτ₂ := thm1569_scale_pos ha hσ₂0
  have hs₁ : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times :=
    (Set.ext_iff.1 hZ.2.1 _).2 (mem_Iic.2 (by rw [ht₁]; nlinarith))
  have hs₂ : ((γ σ₂).time : ℝ) - a * -σ₂ ∈ R.times :=
    (Set.ext_iff.1 hZ.2.1 _).2 (mem_Iic.2 (by rw [ht₂]; nlinarith))
  have hN₁ := hN hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs
    hfl a ha σ₁ hσ₁ σ₂ hσ₂ hτ₁ hs₁
  have hN₂ := hN hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs
    hfl a ha σ₂ hσ₂ σ₁ hσ₁ hτ₂ hs₂
  have hT' := hT hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs
    hfl a ha σ₁ hσ₁ σ₂ hσ₂ (fun k => k) hτ₁ hs₁ hτ₂ hs₂
  rw [limitPointedNash, dite_eq_left_of_eq_true (eq_true ⟨hτ₁, hs₁⟩), limitPointedNash,
    dite_eq_left_of_eq_true (eq_true ⟨hτ₂, hs₂⟩)]
  congr 1
  exact setIntegral_eq_of_null_diff (thm1569Survivors_subset _ _ _ _)
    (thm1569Survivors_subset _ _ _ _) hN₁ hN₂ hT'

variable (E) in
/-- **Local flow lines of `∂_𝔱 - ∇f`, primed, proved** (the proof of
`thm1569LocalFlowLine_of_chartGradientFlow`, with `chartGradientFlow`). -/
theorem thm1569LocalFlowLine' {n Δ : ℕ} : Thm1569LocalFlowLineStatement'.{u} E n Δ := by
  classical
  intro _ _ _ _ Y Z _ φ R C hZ _ x₀ hx₀ W _ _ _ _ x hx hxt
  have hT : R.times = Iic 0 := hZ.2.1
  obtain ⟨c, hcN, ⟨p, t⟩, hp⟩ := hx
  have hxσ : (x.time : ℝ) = t := by rw [← hp]; rfl
  set σ₀ : ℝ := (t : ℝ) with hσ₀
  have hσ0 : σ₀ < 0 := hxσ ▸ hxt
  have hcn : c.times ∈ 𝓝 σ₀ := by
    rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hσ0), ← hxσ]
    exact hcN
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hcn
  set δ : ℝ := min ε (-σ₀) / 4 with hδ
  have hδ0 : 0 < δ := by
    have : 0 < min ε (-σ₀) := lt_min hε (by linarith)
    positivity
  have hδε : δ * 4 ≤ ε := by
    have := min_le_left ε (-σ₀)
    rw [hδ]; linarith
  have hδσ : δ * 4 ≤ -σ₀ := by
    have := min_le_right ε (-σ₀)
    rw [hδ]; linarith
  -- the open interval `O` of interior chart times, all negative
  have hO : Ioo (σ₀ - 2 * δ) (σ₀ + 2 * δ) ⊆ interior c.times := by
    refine interior_maximal (fun s hs => hball ?_) isOpen_Ioo
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hOneg : ∀ s ∈ Ioo (σ₀ - 2 * δ) (σ₀ + 2 * δ), s < 0 := fun s hs => by linarith [hs.2]
  have hx0 : (x₀.time : ℝ) = 0 := hx₀
  have hOk : ∀ s ∈ Ioo (σ₀ - 2 * δ) (σ₀ + 2 * δ), s ∈ c.kernelTimes x₀.time := fun s hs =>
    thm1569_mem_kernelTimes hT x₀ c (hO hs) (by rw [hx0]; exact hOneg s hs)
  have hamem : σ₀ - δ ∈ Ioo (σ₀ - 2 * δ) (σ₀ + 2 * δ) := ⟨by linarith, by linarith⟩
  have hbmem : σ₀ + δ ∈ Ioo (σ₀ - 2 * δ) (σ₀ + 2 * δ) := ⟨by linarith, by linarith⟩
  have hab : Ioo (σ₀ - δ) (σ₀ + δ) ⊆ Ioo (σ₀ - 2 * δ) (σ₀ + 2 * δ) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hsm : MetricFamilyLocallySmoothOn c.metric (σ₀ - δ) (σ₀ + δ) :=
    c.isRicciFlowOn.locallySmooth _ (interior_subset (hO hamem)) _
      (interior_subset (hO hbmem)) (by linarith)
  have hF := thm1569_chartValue_potential_contMDiffOn hT n x₀ c (hOk _ hamem) (hOk _ hbmem)
    (by linarith) fun s hs => thm1569_mem_openTimes (hO (hab hs))
  obtain ⟨ε₁, hε₁, β, hβ0, hβ⟩ := chartGradientFlow c.dim c.Carrier c.metric _ _ hsm _ hF σ₀
    ⟨by linarith, by linarith⟩ p
  set ε₂ : ℝ := min ε₁ δ with hε₂
  have hε₂0 : 0 < ε₂ := lt_min hε₁ hδ0
  have hJβ : Ioo (σ₀ - ε₂) (σ₀ + ε₂) ⊆ Ioo (σ₀ - ε₁) (σ₀ + ε₁) :=
    Ioo_subset_Ioo (by linarith [min_le_left ε₁ δ]) (by linarith [min_le_left ε₁ δ])
  have hJO : Ioo (σ₀ - ε₂) (σ₀ + ε₂) ⊆ Ioo (σ₀ - 2 * δ) (σ₀ + 2 * δ) :=
    Ioo_subset_Ioo (by linarith [min_le_right ε₁ δ]) (by linarith [min_le_right ε₁ δ])
  let γ : ℝ → R.flow.SpaceTime := fun s =>
    if h : s ∈ c.times then c.toSpaceTime (β s, ⟨s, h⟩) else x
  have hγ : ∀ s (h : s ∈ c.times), γ s = c.toSpaceTime (β s, ⟨s, h⟩) :=
    fun s h => by simp only [γ, dite_eq_left h]
  refine ⟨Ioo (σ₀ - ε₂) (σ₀ + ε₂), isOpen_Ioo, ordConnected_Ioo, ?_, ?_, γ, ?_, ?_⟩
  · rw [hxσ]; exact ⟨by linarith, by linarith⟩
  · exact fun s hs => hOneg s (hJO hs)
  · rw [hxσ, hγ _ t.2, ← hp]
    exact congrArg (fun q => c.toSpaceTime (q, t)) hβ0
  intro s hs
  have hsI := hO (hJO hs)
  have hs0 := hOneg s (hJO hs)
  have hsO := thm1569_mem_openTimes hsI
  refine ⟨by rw [hγ s hsO.1]; rfl, by rw [hγ s hsO.1]; exact c.isRegularPoint _ hsO.2, ?_⟩
  intro c' hσ' p' hp'
  have hsO' := thm1569_mem_openTimes hσ'
  have hpp : c.toSpaceTime (β s, ⟨s, hsO.1⟩) = c'.toSpaceTime (p', ⟨s, hsO'.1⟩) :=
    (hγ s hsO.1).symm.trans hp'.symm
  obtain ⟨χ, U, Jt, hU, hβU, hχp, hJt, hJc, hJc', hdiff, hiso, htr⟩ :=
    thm1560_compat hZ c c' (β s, ⟨s, hsO⟩) (p', ⟨s, hsO'⟩) (Subtype.ext hpp)
  have hJt' : Jt ∈ 𝓝 s := by
    rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hs0)]
    exact hJt
  have hsJt : s ∈ Jt := mem_of_mem_nhds hJt'
  have htr' : ∀ y ∈ U, ∀ s' (h1 : s' ∈ c.openTimes) (h2 : s' ∈ c'.openTimes), s' ∈ Jt →
      c.toSpaceTime (y, ⟨s', h1.1⟩) = c'.toSpaceTime (χ y, ⟨s', h2.1⟩) :=
    fun y hy s' h1 h2 h3 => congrArg Subtype.val (htr y hy s' h1 h2 h3)
  have hβs := hβ s (hJβ hs)
  let χ₀ : c.Carrier → c'.Carrier := χ
  refine ⟨χ₀ ∘ β, hχp, ?_, ?_⟩
  · have hU' : β ⁻¹' U ∈ 𝓝 s := hβs.continuousAt.preimage_mem_nhds (hU.mem_nhds hβU)
    filter_upwards [hJt', hU', isOpen_Ioo.mem_nhds hs] with s' h1 h2 h3 hs'c'
    rw [hγ s' (interior_subset (hO (hJO h3)))]
    exact (htr' (β s') h2 s' (hJc h1) (hJc' h1) h1).symm
  · have hd : IsLocalDiffeomorphAt (𝓡 c.dim) (𝓡 c'.dim) ∞ χ₀ (β s) := hdiff ⟨β s, hβU⟩
    have hmd : MDifferentiableAt (𝓡 c.dim) (𝓡 c'.dim) χ₀ (β s) := hd.mdifferentiableAt (by simp)
    have hf' := (thm1569_potential_slice_contMDiff hT n x₀ c' hσ'
      (by rw [hx0]; exact hs0)).mdifferentiableAt (by simp) (x := χ₀ (β s))
    have hff : c.chartValue (thm1569Potential R.flow n x₀) s =ᶠ[𝓝 (β s)]
        (fun q => thm1569Potential R.flow n x₀ (c'.toSpaceTime (q, ⟨s, interior_subset hσ'⟩)))
          ∘ χ₀ := by
      filter_upwards [hU.mem_nhds hβU] with y hy
      rw [c.chartValue_of_mem _ hsO.1]
      exact congrArg (thm1569Potential R.flow n x₀) (htr' y hy s hsO hsO' hsJt)
    have hnat := mfderiv_gradientFun_eq_of_isometry (c.metric s) (c'.metric s) hd
      (hiso s hsJt (β s) hβU) hf' hff
    refine (HasMFDerivAt.comp s hmd.hasMFDerivAt hβs).congr_mfderiv ?_
    have key : ∀ (r : ℝ) (v : TangentSpace (𝓡 c.dim) (β s)),
        mfderiv (𝓡 c.dim) (𝓡 c'.dim) χ₀ (β s) (r • -v) =
          r • -(mfderiv (𝓡 c.dim) (𝓡 c'.dim) χ₀ (β s) v) := fun r v => by
      rw [map_smul, map_neg]
    exact ContinuousLinearMap.ext fun (r : ℝ) =>
      (key r _).trans (congrArg (fun v => r • -v) hnat)

/-- **Continuation of flow lines, primed**, over the primed endpoint-limit leaf and Lane B's
primed core (the proof of `thm1569Continuation_of_endpointLimit`). -/
theorem thm1569Continuation'_of_endpointLimit {n Δ : ℕ}
    (hA : Thm1569EndpointLimitStatement'.{u} E n Δ)
    (hN' : ∀ [NeZero (Module.finrank ℝ E)], NashTransferCoreStatement'.{u} E) :
    Thm1569ContinuationStatement'.{u} E n Δ := by
  intro _ h1545 hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJne
    hJs hJ hfl hent
  have hT : R.times = Iic 0 := hZ.2.1
  obtain ⟨σs, hcl, hnot, hneg, δ₁, hδ₁, hfar⟩ := thm1569_exists_endpoint hJo hJc hJne hJs hJ
  obtain ⟨y, hy, hyt, hyl⟩ := hA h1545 hn hΔ h3 hN' Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc
    hker J γ hJo hJc hJne hJs hJ hfl hent σs hcl hnot hneg
  obtain ⟨J₀, hJ₀o, -, hyJ₀, hJ₀s, η, hη0, hηfl⟩ := thm1569LocalFlowLine' E hn hΔ h3 Y Z
    hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker y hy (by rw [hyt]; exact hneg)
  rw [hyt] at hyJ₀ hη0
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.1 hJ₀o σs hyJ₀
  rw [Real.ball_eq_Ioo] at hball
  set δ := min δ₁ δ₂
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
  have hsub₁ : Ioo (σs - δ) (σs + δ) ⊆ Ioo (σs - δ₁) (σs + δ₁) :=
    Ioo_subset_Ioo (by linarith [min_le_left δ₁ δ₂]) (by linarith [min_le_left δ₁ δ₂])
  have hsub₂ : Ioo (σs - δ) (σs + δ) ⊆ J₀ := (Ioo_subset_Ioo
    (by linarith [min_le_right δ₁ δ₂]) (by linarith [min_le_right δ₁ δ₂])).trans hball
  exact thm1569_glue_endpoint hT hx₀ hJo hJc hJs hδ0 (hsub₂.trans hJ₀s) hcl hnot
    (fun σ hσ => hfar σ (hsub₁ hσ)) hfl (hηfl.mono hsub₂) (by rw [hη0]; exact hyl)

/-- **Completeness, primed**, over its three children and 15.45(b)' (the proof of
`thm1569Completeness_of_children`). -/
theorem thm1569Completeness'_of_children {n Δ : ℕ}
    (hLoc : Thm1569LocalFlowLineStatement'.{u} E n Δ)
    (hEnt : Thm1569EntropyConstancyStatement'.{u} E n Δ)
    (hCont : Thm1569ContinuationStatement'.{u} E n Δ)
    (h1545 : ∀ [NeZero (Module.finrank ℝ E)], Thm1545bStatement'.{u} E) :
    Thm1569CompletenessStatement'.{u} E n Δ := by
  intro _ hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker x hx hxt
  rw [hx₀] at hxt
  obtain ⟨γ, hγ, hfl⟩ := thm1569_exists_flowLine_Iio x
    (hLoc hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker x hx hxt)
    (fun J γ hJo hJc hxJ hJs hJne _ hγJ =>
      hCont h1545 hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc
        ⟨_, hxJ⟩ hJs hJne hγJ
        (hEnt hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs
          hγJ))
  refine ⟨γ, hγ, hfl.mono ?_⟩
  rw [hx₀]
  exact inter_subset_right

/-- **Completeness, primed, over the four primed leaves**, with Theorem 15.28(a),(b)
(`Thm1528CoverStatement`) and Lane B's primed core; `ℛ ⊆ ℛ*` (`limitRowRegularStar`), radius
selection (`thm1528RadiusSelection`), 15.45(b)' (`thm1545b'`), local flow lines and openness of
survivors are discharged. -/
theorem thm1569Completeness'_of_leaves {n Δ : ℕ}
    (hcov : Thm1528CoverStatement.{u} E n Δ)
    (hcut : Thm1569LimitCutoffStatement'.{u} E n Δ)
    (hmass : Thm1569BackwardCutoffMassStatement'.{u} E n Δ)
    (hT : Thm1569SurvivorTransportStatement'.{u} E n Δ)
    (hA : Thm1569EndpointLimitStatement'.{u} E n Δ)
    (hN' : ∀ [NeZero (Module.finrank ℝ E)], NashTransferCoreStatement'.{u} E) :
    Thm1569CompletenessStatement'.{u} E n Δ :=
  thm1569Completeness'_of_children (thm1569LocalFlowLine' E)
    (thm1569EntropyConstancy'_of_children
      (thm1569NonSurvivorNull'_of_children hcov thm1528RadiusSelection
        (thm1569BackwardNonSurvivorNull' (limitRowRegularStar E) hcut hmass)
        (thm1569SurvivorsOpen' E) hT) hT)
    (thm1569Continuation'_of_endpointLimit hA hN') (thm1545b' E)

/-! ## Theorem 15.69, primed closers -/

/-- **Theorem 15.69 over its children, with the primed completeness child** (the proof of
`thm1569_of_children`; no `NashTransferCoreStatement` / `Lem1527Statement` binder). -/
theorem thm1569'_of_children {n Δ : ℕ}
    (hA : Thm1569SelfsimilarConstantStatement.{u} E)
    (hT : Thm1569TensorStatement.{u} E)
    (hS : Thm1569ScalarStatement.{u} E)
    (hK : Thm1569KernelStatement.{u} E)
    (hV : Thm1569CompletenessStatement'.{u} E n Δ)
    (hP : Thm1569StructureStatement.{u} E n Δ) :
    Thm1569Statement.{u} E n Δ := by
  intro _ hn hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hcase
  have hB : Thm1569CaseB E R x₀ W := hcase.elim
    (hA Y Z hlim φ R C hZ hW x₀ hx₀ W) id
  subst hn
  have hsol := hT Y Z hlim φ R C hZ hW x₀ hx₀ W hB
  have hsc := hS Y Z hlim φ R C hZ hW x₀ hx₀ W hB
  have hker := hK Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc
  have hcomp : 3 ≤ Δ → Thm1569Complete R.flow (Module.finrank ℝ E) x₀ := fun h3 =>
    hV rfl hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker
  exact ⟨hsol, hsc, hker, hcomp, fun h4 =>
    hP rfl hΔ h4 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker (hcomp (by omega))⟩

/-- **Theorem 15.69 over its leaves**: the five non-completeness children, Theorem 15.28(a),(b),
the four primed completeness leaves and Lane B's primed core `NashTransferCoreStatement'`. -/
theorem thm1569'_of_leaves {n Δ : ℕ}
    (hA : Thm1569SelfsimilarConstantStatement.{u} E)
    (hT : Thm1569TensorStatement.{u} E)
    (hS : Thm1569ScalarStatement.{u} E)
    (hK : Thm1569KernelStatement.{u} E)
    (hP : Thm1569StructureStatement.{u} E n Δ)
    (hcov : Thm1528CoverStatement.{u} E n Δ)
    (hcut : Thm1569LimitCutoffStatement'.{u} E n Δ)
    (hmass : Thm1569BackwardCutoffMassStatement'.{u} E n Δ)
    (hTr : Thm1569SurvivorTransportStatement'.{u} E n Δ)
    (hEnd : Thm1569EndpointLimitStatement'.{u} E n Δ)
    (hN' : ∀ [NeZero (Module.finrank ℝ E)], NashTransferCoreStatement'.{u} E) :
    Thm1569Statement.{u} E n Δ :=
  thm1569'_of_children hA hT hS hK
    (thm1569Completeness'_of_leaves hcov hcut hmass hTr hEnd hN') hP

end RicciFlow.Bamler.Structure
