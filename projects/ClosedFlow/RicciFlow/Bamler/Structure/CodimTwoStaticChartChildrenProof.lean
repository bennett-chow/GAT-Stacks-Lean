/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoAgeCompatChildrenProof
import RicciFlow.Bamler.Structure.Thm1560SurvivorTransportProof

/-! # The static chart child, over worldline completeness

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5826–5840 (proof of
`Thm_limit_from_almost_cone`): "every trajectory `γ` of `∂_𝔱` with `𝔱(γ(t)) = t` is defined
on an interval `(-∞, t*)` ... any such trajectory is defined over `ℝ₋`", so that a small ball of
`ℛ_{-a}` flows along `∂_𝔱` to a regular chart over a long time interval.

The frozen child `CodimTwoRegularPointStaticChartStatementGen E n`
(`CodimTwoAgeCompatChildrenProof.lean`) is proved here over one child,
`CodimTwoRegularWorldlineCompleteStatementGen E n`: in the same situation, every `∂_𝔱`
trajectory through a regular point of `R` at a time `< 0` is defined at every time `< 0`
(the paper's sentence at l.5827–5829).

## Proof

1. `isBadRowSlabLimit_compat` (**proved**): the limit is `H_n`-concentrated
   (`CompactnessBounds`), so the slice transitions are time independent and all regular charts
   of `R` are compatible (Bamler II, Theorem 9.12(a)); the regular part is a Ricci flow
   spacetime.
2. The point `x = c(y₀, -a)` is regular (`-a` is interior to the times of `c`).
3. By the child, `x` survives until `-3` and `-1/2`.
4. The flow-box chart (`thm1560_exists_flowBox`, Bamler II, Theorem 9.12) along the worldlines
   through `ℛ_{-a}` has times `(-3, -1/2) ⊇ [-2, -1]`, and its line through `x` passes through
   `x` at time `-a`.

No static metric or heat / conjugate-heat clause has to be built by hand: they come with the
flow-box regular chart.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `(-∞, 0]` is non-degenerate. -/
theorem nontrivial_Iic_zero : (Iic (0 : ℝ)).Nontrivial :=
  ⟨-1, by norm_num, 0, mem_Iic.2 le_rfl, by norm_num⟩

/-- **The regular charts of an `𝔽`-limit of bad rows are compatible**: the limit flow is
`H_n`-concentrated (`CompactnessBounds`), so chart transitions are time independent (Bamler II,
Theorem 9.12(a)). -/
theorem isBadRowSlabLimit_compat [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRowGen.{u} E n Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))}
    (hRC : IsBadRowSlabLimit X φ R C) :
    ∀ c₁ c₂ : R.flow.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart :=
  RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
    (transitionsTimeIndependent_of_isHConcentrated RicciFlow.Analysis.Heat.localInitialRegularity
      (hRC.2.2.2.1 (Iic 0) subset_rfl).concentrated)

/-- The times of an `𝔽`-limit of bad rows, `(-∞, 0]`, form an interval. -/
theorem isBadRowSlabLimit_ordConnected [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRowGen.{u} E n Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))}
    (hRC : IsBadRowSlabLimit X φ R C) : R.times.OrdConnected := by
  rw [hRC.2.1]
  exact ordConnected_Iic

/-- The times of an `𝔽`-limit of bad rows, `(-∞, 0]`, are non-degenerate. -/
theorem isBadRowSlabLimit_nontrivial [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRowGen.{u} E n Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))}
    (hRC : IsBadRowSlabLimit X φ R C) : R.times.Nontrivial := by
  rw [hRC.2.1]
  exact nontrivial_Iic_zero

variable (E) in
/-- **Child (worldline completeness of the static limit; Bamler III, l.5826–5829).** In the
situation of `CodimTwoRegularPointStaticChartStatementGen`, every trajectory of `∂_𝔱` through a
regular point `x` of the limit `R` with `𝔱(x) < 0` is defined at every time `s < 0`: `x`
survives until `s` in the Ricci flow spacetime `ℛ` (Bamler II, Theorem 9.12(a)).

Why true. This is the paper's sentence: by `Lem_tdrrm` a trajectory with `𝔱(γ(t)) = t` is
defined on `(-∞, t*)` with `t* ≤ 0`, and `f_∞ → ∞` as `t ↗ t*` if `t* < 0`; this contradicts
the identities `eq_q_infty_idenitities` and `∂_𝔱 y^∞_j = 0`, so `t* = 0`. -/
def CodimTwoRegularWorldlineCompleteStatementGen (n : ℕ) : Prop :=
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
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
      (hRC : IsBadRowSlabLimit X φ R C) (x : R.flow.regularPart),
      ((x : R.flow.SpaceTime).time : ℝ) < 0 → ∀ s : ℝ, s < 0 →
        s ∈ (R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
          (isBadRowSlabLimit_nontrivial hRC)
          (isBadRowSlabLimit_compat hRC)).survivalTimes x

/-- **The static chart child** over worldline completeness: the flow-box chart along the
worldlines through `ℛ_{-a}` over the times `(-3, -1/2)`. -/
theorem codimTwoRegularPointStaticChart_of_worldlineComplete {n : ℕ}
    (hW : CodimTwoRegularWorldlineCompleteStatementGen.{u} E n) :
    CodimTwoRegularPointStaticChartStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC a ha c y₀ h hint
  set x : R.flow.regularPart :=
    ⟨c.toSpaceTime (y₀, ⟨-a, h⟩), regularChart_toSpaceTime_mem_regularPart c y₀ hint h⟩
  have hxt : ((x : R.flow.SpaceTime).time : ℝ) = -a := rfl
  have hx0 : ((x : R.flow.SpaceTime).time : ℝ) < 0 := by rw [hxt]; linarith [ha.1]
  have hlo := hW hE Y X y δ htol hδ hsplit hst hss φ R C hRC x hx0 (-3) (by norm_num)
  have hhi := hW hE Y X y δ htol hδ hsplit hst hss φ R C hRC x hx0 (-1 / 2) (by norm_num)
  obtain ⟨c₂, base, hct, -, -, hline, q, hq⟩ :=
    thm1560_exists_flowBox (isBadRowSlabLimit_ordConnected hRC)
      (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC) x
      (lo := -3) (hi := -1 / 2)
      (fun r hr => by rw [hRC.2.1]; exact mem_Iic.2 (by linarith [hr.2])) hlo hhi
  have h₂ : -a ∈ c₂.times := by
    rw [hct]
    exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
  refine ⟨c₂, h₂, q, ?_, ?_⟩
  · rw [hct, interior_Ioo]
    intro r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · rw [hline q (-a) h₂, hq]
    have h0 := (R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
      (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)).survivalPoint_time x
    rw [regularPartSpacetime_time, hxt] at h0
    rw [h0]

end RicciFlow.Bamler.Structure
