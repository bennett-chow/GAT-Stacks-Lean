/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section15
public import GenericTypeI.FastBranch.PropTest
public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.SingularityType
public import DGExt.Geometry.Metric.SpaceOfMetrics.Basic
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Defs.Sequences
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Fixed-source exclusion

This file isolates and proves the final contradiction in the proof of
`prop:fixed-source-exclusion` (`paper/generic-type-i.tex`, lines 18022--18119).

The geometric input of Step 1 of the manuscript is packaged as the explicit
predicate `SourceSequenceUniformData`: for every source sequence it supplies

* a compact family `K` of normalized initial metrics of lifespan one containing the
  source and all selected targets (Step 1);
* a uniform `C^0` bound `B_0` for the normalized secants `h = (b' - b)/γ`, a uniform
  signed-arc constant `A_y`, and the reflected plane-class condition, i.e. exactly the
  hypotheses of `LemUniformFastSecantsStatement` (Step 2 start);
* a positive lower bound `c` for `|T_b(h)| + |Λ_b(h)|` along the selected subsequence
  (Step 1 end).

Step 2 (`LemUniformFastSecantsStatement`) supplies `C_nec ≥ 0`, `ω(γ) → 0`, and a
comparison `comp` through `H` satisfying `eq:necessary-two-flow-bound`:
`|T_b(h)| + |Λ_b(h)| ≤ C_nec M_H / (γ e^{λ H}) + ω(γ)`.
Step 3 (`StoppedTerminalScalarDecay`) supplies `M_H ≤ C' e^{-β H}`.
Combining these yields `SourceSequenceNecessaryData`, and `propFixedSourceExclusion_of_necessary`
executes the manuscript's exponent arithmetic `1 < D_exp (β + λ)` to reach a contradiction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.SpaceOfMetrics
open DifferentialGeometry.RicciFlow
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u

section FixedSource

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M]

local instance w16FixedSourceOne : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
  IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
    (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))

local instance w16FixedSourceMeas : MeasurableSpace M := borel M

local instance w16FixedSourceBorel : BorelSpace M := ⟨rfl⟩

/-- The normalized Step 1 data of `prop:fixed-source-exclusion`
(`paper/generic-type-i.tex`, lines 18046--18070).

For every source sequence `(w_i, L_i)` there are a strictly increasing subsequence `φ`,
a compact family `K` of normalized initial metrics of lifespan one, constants `B_0`,
`A_y`, and a positive `c`, such that along the subsequence

* the normalized source and target metrics lie in `K`;
* the increments `γ_i = L_i + |T_i - T|` are positive and `< 1`;
* the normalized secants `(b_i - b)/γ_i` are uniformly bounded in `C^0`;
* on a signed axis `|y_i - y| ≤ A_y γ_i^α`;
* on a reflected axis the target has the marked plane class of the source;
* `|T_b(h_i)| + |Λ_b(h_i)| ≥ c`.

This is exactly the output of the compactness and lower-bound argument of Step 1.  It is
proved from `IsSourceSequence` and the `MarkedWitness` fields by
`sourceSequenceUniformData` below. -/
def SourceSequenceUniformData (X : CylinderExponents)
    (L : Marking (M := M) X)
    (w : MarkedWitness X L) : Prop :=
  ∀ (w_i : ℕ → MarkedWitness X L) (Li : ℕ → ℝ),
    IsSourceSequence X L w w_i Li →
      ∃ (K : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
        (B0 Ay c : ℝ) (φ : ℕ → ℕ),
        StrictMono φ ∧
        0 ≤ B0 ∧ 0 ≤ Ay ∧ 0 < c ∧
        IsCompact K ∧
        (∀ g ∈ K, (1 : ℝ≥0∞) ≤ maximalTime g.toMetric) ∧
        (⟨w.flow.base.metric 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ∈ K ∧
        (∀ i : ℕ,
          (⟨(w_i (φ i)).flow.base.metric 0⟩ :
            Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ∈ K) ∧
        (∀ i : ℕ,
          0 < Li (φ i) + |(w_i (φ i)).T - w.T| ∧
            Li (φ i) + |(w_i (φ i)).T - w.T| < 1) ∧
        (∀ᶠ i in atTop,
          tensorCNormSup L.background 0
            (fastSecant (normalizedInitial w) (normalizedInitial (w_i (φ i)))
              (Li (φ i) + |(w_i (φ i)).T - w.T|)) ≤ B0) ∧
        (¬ L.kind.isReflected →
          ∀ i : ℕ, ∀ y y' : ℝ,
            (w_i (φ i)).mark_arc = some y' → w.mark_arc = some y →
              |y' - y| ≤ Ay *
                (Li (φ i) + |(w_i (φ i)).T - w.T|) ^ X.alpha) ∧
        (L.kind.isReflected →
          ∀ r : ReflectedAxisData M, L.reflected = some r →
            ∀ i : ℕ, ∃ P : ReflectedPlaneClass X L (w_i (φ i)).chart,
              P.planeClass = r.planeClass) ∧
        (∀ i : ℕ,
          c ≤ |necessaryRemainder w (w_i (φ i))
            (Li (φ i) + |(w_i (φ i)).T - w.T|)|)


omit [CompactSpace M] [ConnectedSpace M] in
/-- The exponent inequality `1 < D_exp (β + λ)` that makes the final geometric series
decay in both the signed and the reflected case (`paper/generic-type-i.tex`, lines
18095--18102). -/
private lemma exponent_gt_one (X : CylinderExponents)
    (L : Marking (M := M) X) :
    1 < (if L.kind.isReflected then X.Dref else X.D) * (X.beta + axisLambda L.kind) := by
  cases hk : L.kind with
  | reflected =>
      simpa [hk, axisLambda, CylinderType.isReflected] using X.Dref_beta_reflected
  | product =>
      simpa [hk, axisLambda, CylinderType.isReflected] using X.D_beta_signed
  | projective =>
      simpa [hk, axisLambda, CylinderType.isReflected] using X.D_beta_signed

/-- The elementary identity
`exp (-(β + λ) * (D log (1/γ))) / γ = γ ^ ((β + λ) D - 1)` for `γ > 0`. -/
private lemma exp_neg_mul_div_eq_rpow (D β lam γ : ℝ) (hγ : 0 < γ) :
    Real.exp (-(β + lam) * (D * Real.log (1 / γ))) / γ =
      γ ^ ((β + lam) * D - 1) := by
  have hlog : Real.log (1 / γ) = -Real.log γ := by
    rw [one_div, Real.log_inv]
  have harg : -(β + lam) * (D * -Real.log γ) =
      Real.log γ * ((β + lam) * D) := by ring
  rw [hlog, harg, ← Real.rpow_def_of_pos hγ]
  nth_rewrite 2 [← Real.rpow_one γ]
  rw [← Real.rpow_sub hγ]

/-- If `γ i → 0` through positive values, then `γ i ^ p → 0` for every `p > 0`. -/
private lemma tendsto_rpow_zero_of_tendsto_zero {γ : ℕ → ℝ} {p : ℝ}
    (hp : 0 < p) (hγ : Tendsto γ atTop (𝓝 0)) (hpos : ∀ᶠ i in atTop, 0 < γ i) :
    Tendsto (fun i => γ i ^ p) atTop (𝓝 0) := by
  have hγ' : Tendsto γ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ, hpos⟩
  have hinv : Tendsto (fun i => (γ i)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hγ'
  have hneg : Tendsto (fun i => ((γ i)⁻¹) ^ (-p)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp hinv
  refine hneg.congr' ?_
  filter_upwards [hpos] with i hi
  rw [Real.inv_rpow hi.le, Real.rpow_neg hi.le, inv_inv]


/-- Step 3 terminal scalar decay of `prop:fixed-source-exclusion`
(`paper/generic-type-i.tex`, lines 18090--18097 and 17495): on the stopped comparison
through `H = D_exp log(1/γ)`, the slice scalar measurement maximum `M_H` satisfies
`M_H ≤ C' e^{-β H}` uniformly for small `γ`. -/
def StoppedTerminalScalarDecay : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M],
    letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
      IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
  ∀ (X : CylinderExponents) (L : Marking X (M := M))
    (T : ScalarTestPair) (B₀ Ay : ℝ)
    (K : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)),
    IsAxialTest T → MatchesAxisKind L.kind T →
    0 ≤ B₀ → 0 ≤ Ay → IsCompact K →
    (∀ g ∈ K, (1 : ℝ≥0∞) ≤ maximalTime g.toMetric) →
    ∃ (C' r₁ : ℝ), 0 ≤ C' ∧ 0 < r₁ ∧
      ∀ (gamma : ℝ) (w w' : MarkedWitness X L),
        0 < gamma → gamma < 1 → gamma ≤ r₁ →
        (⟨w.flow.base.metric 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ∈ K →
        (⟨w'.flow.base.metric 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ∈ K →
        (∀ s : ℝ, 0 < s → tensorCNormSup L.background 0
          (fastSecant (normalizedInitial w) (normalizedInitial w') gamma) ≤ B₀) →
        (¬ L.kind.isReflected →
          ∀ y y' : ℝ, w.mark_arc = some y → w'.mark_arc = some y' →
            |y' - y| ≤ Ay * gamma ^ X.alpha) →
        (L.kind.isReflected → ∀ r₀' : ReflectedAxisData M, L.reflected = some r₀' →
          ∃ P : ReflectedPlaneClass X L w'.chart, P.planeClass = r₀'.planeClass) →
        ∀ (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
          (fun t : ℝ => w'.flow.base.metric t)),
          comp.S = X.a0 * Real.log (1 / gamma) →
          comp.H = (if L.kind.isReflected then X.Dref else X.D) * Real.log (1 / gamma) →
          comp.chart0 = w.chart → comp.chart1 = w'.chart →
          sliceScalarMeasurementMax T comp.H w w' comp ≤ C' * Real.exp (-(X.beta * comp.H))

/-- Derived consequence of `eq:necessary-two-flow-bound` (`paper:17535`) and the terminal
scalar decay `M_H ≤ C' e^{-β H}` (`paper:18097`): for `H = Dexp log(1/γ)`,
`necessaryRemainder w w' γ ≤ C_nec * C' * γ ^ (Dexp * (axisLambda L.kind + X.beta) - 1) + ω`.
-/
theorem necessaryRemainder_le_rpow_of_decay
    {X : CylinderExponents} {L : Marking (M := M) X}
    {T : ScalarTestPair} {w w' : MarkedWitness X L}
    {comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t)}
    {γ H C_nec C' om : ℝ}
    (hγ : 0 < γ)
    (hCnec : 0 ≤ C_nec)
    (hH : H = (if L.kind.isReflected then X.Dref else X.D) * Real.log (1 / γ))
    (hnec : necessaryRemainder w w' γ ≤
      C_nec * sliceScalarMeasurementMax T H w w' comp /
        (γ * Real.exp (axisLambda L.kind * H)) + om)
    (hdecay : sliceScalarMeasurementMax T H w w' comp ≤ C' * Real.exp (-(X.beta * H))) :
    necessaryRemainder w w' γ ≤
      C_nec * C' *
        γ ^ ((if L.kind.isReflected then X.Dref else X.D) *
          (axisLambda L.kind + X.beta) - 1) + om := by
  let Dexp : ℝ := if L.kind.isReflected then X.Dref else X.D
  have hexp_pos : 0 < Real.exp (axisLambda L.kind * H) := Real.exp_pos _
  have hden_pos : 0 < γ * Real.exp (axisLambda L.kind * H) := mul_pos hγ hexp_pos
  have h1 : C_nec * sliceScalarMeasurementMax T H w w' comp /
        (γ * Real.exp (axisLambda L.kind * H)) ≤
      C_nec * (C' * Real.exp (-(X.beta * H))) /
        (γ * Real.exp (axisLambda L.kind * H)) := by
    gcongr
  have hexp : Real.exp (-(X.beta * H)) / (γ * Real.exp (axisLambda L.kind * H)) =
      γ ^ (Dexp * (axisLambda L.kind + X.beta) - 1) := by
    have hEq : Real.exp (-(X.beta * H)) / (γ * Real.exp (axisLambda L.kind * H)) =
        Real.exp (-(X.beta + axisLambda L.kind) * H) / γ := by
      have hsub : Real.exp (-(X.beta + axisLambda L.kind) * H) =
          Real.exp (-(X.beta * H)) / Real.exp (axisLambda L.kind * H) := by
        rw [← Real.exp_sub]
        congr 1
        ring
      rw [hsub]
      field_simp [hγ.ne', hexp_pos.ne']
    rw [hEq, hH]
    have hpow := exp_neg_mul_div_eq_rpow Dexp X.beta (axisLambda L.kind) γ hγ
    simpa [Dexp, add_comm, mul_comm, mul_left_comm, mul_assoc] using hpow
  calc
    necessaryRemainder w w' γ ≤
        C_nec * sliceScalarMeasurementMax T H w w' comp /
          (γ * Real.exp (axisLambda L.kind * H)) + om := hnec
    _ ≤ C_nec * (C' * Real.exp (-(X.beta * H))) /
          (γ * Real.exp (axisLambda L.kind * H)) + om := by linarith
    _ = C_nec * C' *
          (Real.exp (-(X.beta * H)) / (γ * Real.exp (axisLambda L.kind * H))) + om := by
      ring
    _ = C_nec * C' * γ ^ (Dexp * (axisLambda L.kind + X.beta) - 1) + om := by
      rw [hexp]

/-- Vanishing corollary of `necessaryRemainder_le_rpow_of_decay` using `exponent_gt_one`:
along any sequence `γ i → 0` (`γ i > 0`) with `om i → 0` and `M_i ≤ C' e^{-β H_i}`, the
upper bound `C_nec * C' * γ i ^ (Dexp * (axisLambda L.kind + X.beta) - 1) + om i` tends to
`0`, and hence `necessaryRemainder w (w_i i) (γ i) → 0`. -/
theorem tendsto_necessaryRemainder_zero_of_decay
    {X : CylinderExponents} {L : Marking (M := M) X}
    {T : ScalarTestPair} {w : MarkedWitness X L}
    {w_i : ℕ → MarkedWitness X L}
    {comp : ∀ i : ℕ, HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => (w_i i).flow.base.metric t)}
    {γ H om : ℕ → ℝ} {C_nec C' : ℝ}
    (hCnec : 0 ≤ C_nec)
    (hγ_pos : ∀ i : ℕ, 0 < γ i)
    (hγ_tendsto : Tendsto γ atTop (𝓝 0))
    (hom_tendsto : Tendsto om atTop (𝓝 0))
    (hH : ∀ i : ℕ, H i = (if L.kind.isReflected then X.Dref else X.D) * Real.log (1 / γ i))
    (hnec : ∀ i : ℕ, necessaryRemainder w (w_i i) (γ i) ≤
      C_nec * sliceScalarMeasurementMax T (H i) w (w_i i) (comp i) /
        (γ i * Real.exp (axisLambda L.kind * H i)) + om i)
    (hdecay : ∀ i : ℕ,
      sliceScalarMeasurementMax T (H i) w (w_i i) (comp i) ≤ C' * Real.exp (-(X.beta * H i))) :
    Tendsto (fun i => necessaryRemainder w (w_i i) (γ i)) atTop (𝓝 0) := by
  let Dexp : ℝ := if L.kind.isReflected then X.Dref else X.D
  have hExp : 1 < Dexp * (X.beta + axisLambda L.kind) := by
    simpa [Dexp] using exponent_gt_one X L
  have hp : 0 < Dexp * (axisLambda L.kind + X.beta) - 1 := by
    nlinarith [hExp]
  have hrpow : Tendsto (fun i => γ i ^ (Dexp * (axisLambda L.kind + X.beta) - 1))
      atTop (𝓝 0) :=
    tendsto_rpow_zero_of_tendsto_zero hp hγ_tendsto (Eventually.of_forall hγ_pos)
  have hlim : Tendsto
      (fun i => C_nec * C' * γ i ^ (Dexp * (axisLambda L.kind + X.beta) - 1) + om i)
      atTop (𝓝 0) := by
    simpa using (hrpow.const_mul (C_nec * C')).add hom_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro i
    unfold necessaryRemainder
    positivity
  · intro i
    exact necessaryRemainder_le_rpow_of_decay (hγ_pos i) hCnec (hH i) (hnec i) (hdecay i)

/-- The *faithful* Step 2--3 data of `prop:fixed-source-exclusion`
(`paper/generic-type-i.tex`, lines 18078--18105).

For every source sequence, along a subsequence of increments `γ i = L_i + |T_i - T|`
and comparison times `H i = D_exp log (1/γ i)`, there are a scalar-curvature
measurement `M i`, a modulus `ω i → 0`, and constants `C, C' ≥ 0` such that

* the terminal response obeys the manuscript's
  `|T_b(h)| + |Λ_b(h)| ≤ C M_i / (γ_i e^{λ H_i}) + ω_i`
  (`eq:necessary-two-flow-bound`, lines 17534--17540 and 18083--18086);
* the scalar measurement decays as `M_i ≤ C' e^{-β H_i}`
  (the first line of `eq:stopped-intrinsic-scalar`, Step 3, lines 18087--18090);
* the response stays bounded below by a positive constant `c` (Step 1, line
  `eq:fixed-source-rank`).

This is the corrected form of the input.  It differs from the encoded
`LemUniformFastSecantsStatement` exactly in the first item: the encoded lemma puts
`ω` on the left-hand side itself, whereas the manuscript bounds the left-hand side
by `C M_H/(γ e^{λH}) + ω`.  The proof below is the manuscript's exponent arithmetic
showing that the right-hand side still tends to zero, using
`1 < D_exp (β + λ)` in both the signed and reflected cases. -/
def SourceSequenceNecessaryData (X : CylinderExponents)
    (L : Marking (M := M) X)
    (w : MarkedWitness X L) : Prop :=
  ∀ (w_i : ℕ → MarkedWitness X L) (Li : ℕ → ℝ),
    IsSourceSequence X L w w_i Li →
      ∃ (φ : ℕ → ℕ) (γ H Mseq omega : ℕ → ℝ) (C C' : ℝ),
        StrictMono φ ∧
        (∀ i : ℕ, γ i = Li (φ i) + |(w_i (φ i)).T - w.T|) ∧
        (∀ i : ℕ, 0 < γ i ∧ γ i < 1) ∧
        (∀ i : ℕ, H i =
          (if L.kind.isReflected then X.Dref else X.D) * Real.log (1 / γ i)) ∧
        (∀ i : ℕ, 0 ≤ Mseq i) ∧
        0 ≤ C ∧ 0 ≤ C' ∧
        Tendsto omega atTop (𝓝 0) ∧
        (∀ i : ℕ,
          |necessaryRemainder w (w_i (φ i)) (γ i)| ≤
            C * Mseq i / (γ i * Real.exp (axisLambda L.kind * H i)) + omega i) ∧
        (∀ i : ℕ, Mseq i ≤ C' * Real.exp (-(X.beta * H i))) ∧
        (∃ c : ℝ, 0 < c ∧ ∀ i : ℕ,
          c ≤ |necessaryRemainder w (w_i (φ i)) (γ i)|)

/-- The normalized initial metric of a marked witness has maximal existence time exactly
one.  This is the `1 <= maximalTime` hypothesis of `LemUniformFastSecantsStatement` for the
element of the compact family supplied by a marked witness.  It follows from
`start : b = T^{-1} g`, `T_eq : maximalTime g = T` and the scaling law
`maximalTime (c g) = c * maximalTime g`. -/
theorem maximalTime_normalizedFlow {X : CylinderExponents}
    {L : Marking (M := M) X}
    (w : MarkedWitness X L) :
    maximalTime (w.flow.base.metric 0) = 1 := by
  rw [w.start,
    DifferentialGeometry.RicciFlow.maximalTime_scaleMetric _ _
      (inv_pos.mpr w.T_pos), w.T_eq,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr w.T_pos.le)]
  rw [inv_mul_cancel₀ w.T_pos.ne', ENNReal.ofReal_one]

private lemma src_normalizedInitial_eq_smul {X : CylinderExponents}
    {L : Marking (M := M) X}
    (w : MarkedWitness X L) :
    (w.flow.base.metric 0).toSymmTensor02Field =
      (w.T)⁻¹ • w.metric.toMetric.toSymmTensor02Field := by
  rw [w.start]
  apply SymmTensor02Field.ext_apply
  intro x v u
  rw [SymmTensor02Field.apply_smul,
    SmoothRiemannianMetric.toSymmTensor02Field_apply,
    SmoothRiemannianMetric.toSymmTensor02Field_apply,
    scaleMetric_inner]

private lemma src_metric_eq_smul {X : CylinderExponents}
    {L : Marking (M := M) X}
    (w : MarkedWitness X L) :
    w.metric.toMetric.toSymmTensor02Field =
      w.T • (w.flow.base.metric 0).toSymmTensor02Field := by
  rw [src_normalizedInitial_eq_smul w, smul_smul, mul_comm w.T (w.T)⁻¹,
    inv_mul_cancel₀ w.T_pos.ne', one_smul]

omit [CompactSpace M] [ConnectedSpace M] in
private lemma src_tensorCNormSup_nonneg
    (gRef : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (k : ℕ) (A : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    0 ≤ tensorCNormSup gRef k A := by
  unfold tensorCNormSup
  exact Real.sSup_nonneg (by
    rintro r ⟨x, rfl⟩
    exact Real.sqrt_nonneg _)

omit [ConnectedSpace M] in
private lemma src_tensor02SeminormFun_le_sum
    (gRef : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (p : ℕ) (A : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    tensor02SeminormFun gRef Set.univ p A ≤
      ∑ k ∈ Finset.range (p + 1), tensorCNormSup gRef k A := by
  classical
  refine tensor02SeminormFun_le_of_forall gRef Set.univ p A ?_ ?_
  · exact Finset.sum_nonneg fun k _ => src_tensorCNormSup_nonneg gRef k A
  · intro a ha x _
    have hbdd : BddAbove {r : ℝ | ∃ y : M,
        r = CheegerGromovCompactness.tensor02CovDerivNormWith (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          a A.toTensor0SField gRef gRef y} := by
      refine (tensor02CovDerivNormWith_bddAbove gRef isCompact_univ p A).mono ?_
      rintro r ⟨y, rfl⟩
      exact ⟨a, ha, y, Set.mem_univ y, rfl⟩
    have hle : CheegerGromovCompactness.tensor02CovDerivNormWith
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) a A.toTensor0SField gRef gRef x ≤
        tensorCNormSup gRef a A := le_csSup hbdd ⟨x, rfl⟩
    have hsummand : tensorCNormSup gRef a A ≤
        ∑ k ∈ Finset.range (p + 1), tensorCNormSup gRef k A := by
      refine Finset.single_le_sum (f := fun k => tensorCNormSup gRef k A) ?_ ?_
      · intro k _
        exact src_tensorCNormSup_nonneg gRef k A
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
    exact hle.trans hsummand

omit [ConnectedSpace M] in
private lemma src_tendsto_of_cnorm
    (gRef : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    {u : ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    {u0 : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    (hu : ∀ (k : ℕ) (eps : ℝ), 0 < eps → ∀ᶠ i in atTop,
      tensorCNormSup gRef k (u i - u0) ≤ eps) :
    Tendsto u atTop (𝓝 u0) := by
  classical
  rw [SymmTensor02Field.tendsto_iff_compact gRef]
  intro p
  have hsum : Tendsto (fun i =>
      ∑ k ∈ Finset.range (p + 1), tensorCNormSup gRef k (u i - u0)) atTop
        (𝓝 (∑ k ∈ Finset.range (p + 1), (0 : ℝ))) := by
    refine tendsto_finsetSum (s := Finset.range (p + 1)) ?_
    intro k _
    rw [Metric.tendsto_atTop]
    intro eps heps
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu k (eps / 2) (by positivity))
    refine ⟨N, fun i hi => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (src_tensorCNormSup_nonneg gRef k (u i - u0))]
    linarith [hN i hi]
  have hsum0 : Tendsto (fun i =>
      ∑ k ∈ Finset.range (p + 1), tensorCNormSup gRef k (u i - u0)) atTop (𝓝 0) := by
    simpa using hsum
  exact squeeze_zero (fun i => tensor02SeminormFun_nonneg gRef Set.univ p (u i - u0))
    (fun i => src_tensor02SeminormFun_le_sum gRef p (u i - u0)) hsum0


private lemma src_source_secant_tendsto {X : CylinderExponents}
    {L : Marking (M := M) X}
    {w : MarkedWitness X L} {w_i : ℕ → MarkedWitness X L} {Li : ℕ → ℝ}
    (hsrc : IsSourceSequence X L w w_i Li) :
    Tendsto (fun i => (Li i)⁻¹ •
      ((w_i i).metric.toSymmTensor02Field - w.metric.toSymmTensor02Field))
      atTop (𝓝 L.tensor) := by
  refine src_tendsto_of_cnorm L.background (u0 := L.tensor) ?_
  intro k eps heps
  simpa [fastSecant] using hsrc.2.2.1 k eps heps

private lemma src_source_metric_tendsto {X : CylinderExponents}
    {L : Marking (M := M) X}
    {w : MarkedWitness X L} {w_i : ℕ → MarkedWitness X L} {Li : ℕ → ℝ}
    (hsrc : IsSourceSequence X L w w_i Li) :
    Tendsto (fun i => (⟨(w_i i).metric.toMetric⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
      atTop (𝓝 (⟨w.metric.toMetric⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)) := by
  have hLi_tendsto : Tendsto Li atTop (𝓝 0) := by
    refine squeeze_zero (fun i => (hsrc.1 i).le) (fun i => ?_) hsrc.2.1
    linarith [abs_nonneg ((w_i i).T - w.T)]
  have hs := src_source_secant_tendsto (M := M) hsrc
  have hq : Tendsto (fun i =>
      (w_i i).metric.toSymmTensor02Field - w.metric.toSymmTensor02Field)
      atTop (𝓝 0) := by
    have h := hLi_tendsto.smul hs
    have hEq : (fun i : ℕ => Li i • ((Li i)⁻¹ •
        ((w_i i).metric.toSymmTensor02Field -
          w.metric.toSymmTensor02Field))) =
        (fun i : ℕ => (w_i i).metric.toSymmTensor02Field -
          w.metric.toSymmTensor02Field) := by
      funext i
      rw [smul_smul, mul_inv_cancel₀ (hsrc.1 i).ne', one_smul]
    simpa [hEq] using h
  rw [Met.isInducing_toSymmTensor02Field.tendsto_nhds_iff]
  change Tendsto (fun i => (w_i i).metric.toSymmTensor02Field) atTop
    (𝓝 w.metric.toSymmTensor02Field)
  have h : Tendsto (fun i => w.metric.toSymmTensor02Field +
      ((w_i i).metric.toSymmTensor02Field - w.metric.toSymmTensor02Field))
      atTop (𝓝 (w.metric.toSymmTensor02Field + 0)) :=
    tendsto_const_nhds.add hq
  have h' : Tendsto (fun i => w.metric.toSymmTensor02Field +
      ((w_i i).metric.toSymmTensor02Field - w.metric.toSymmTensor02Field))
      atTop (𝓝 w.metric.toSymmTensor02Field) := by
    simpa using h
  convert h' using 1
  ext i
  abel_nf


private lemma src_source_T_tendsto {X : CylinderExponents}
    {L : Marking (M := M) X}
    {w : MarkedWitness X L} {w_i : ℕ → MarkedWitness X L} {Li : ℕ → ℝ}
    (hsrc : IsSourceSequence X L w w_i Li) :
    Tendsto (fun i => (w_i i).T) atTop (𝓝 w.T) := by
  have habs : Tendsto (fun i => |(w_i i).T - w.T|) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => abs_nonneg _) (fun i => ?_) hsrc.2.1
    exact le_add_of_nonneg_left (hsrc.1 i).le
  have hsub : Tendsto (fun i => (w_i i).T - w.T) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact habs
  have h : Tendsto (fun i => w.T + ((w_i i).T - w.T)) atTop (𝓝 (w.T + 0)) :=
    tendsto_const_nhds.add hsub
  simpa [add_sub_cancel] using h

private lemma src_source_normalized_tendsto {X : CylinderExponents}
    {L : Marking (M := M) X}
    {w : MarkedWitness X L} {w_i : ℕ → MarkedWitness X L} {Li : ℕ → ℝ}
    (hsrc : IsSourceSequence X L w w_i Li) :
    Tendsto (fun i => (⟨(w_i i).flow.base.metric 0⟩ :
        Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
      atTop (𝓝 (⟨w.flow.base.metric 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)) := by
  have hT := src_source_T_tendsto (M := M) hsrc
  have hTinv : Tendsto (fun i => ((w_i i).T)⁻¹) atTop (𝓝 (w.T)⁻¹) :=
    hT.inv₀ w.T_pos.ne'
  have hgten : Tendsto (fun i => (w_i i).metric.toSymmTensor02Field) atTop
      (𝓝 w.metric.toSymmTensor02Field) :=
    Met.isInducing_toSymmTensor02Field.tendsto_nhds_iff.mp
      (src_source_metric_tendsto (M := M) hsrc)
  have h := hTinv.smul hgten
  rw [Met.isInducing_toSymmTensor02Field.tendsto_nhds_iff]
  have hEq : ∀ i, (⟨(w_i i).flow.base.metric 0⟩ :
      Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M).toSymmTensor02Field =
      ((w_i i).T)⁻¹ • (w_i i).metric.toSymmTensor02Field := by
    intro i
    simpa [Met.toSymmTensor02Field] using src_normalizedInitial_eq_smul (w_i i)
  change Tendsto (fun i => (⟨(w_i i).flow.base.metric 0⟩ :
      Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M).toSymmTensor02Field) atTop
    (𝓝 (⟨w.flow.base.metric 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M).toSymmTensor02Field)
  have hEq0 : (⟨w.flow.base.metric 0⟩ :
      Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M).toSymmTensor02Field =
      w.T⁻¹ • w.metric.toSymmTensor02Field := by
    simpa [Met.toSymmTensor02Field] using src_normalizedInitial_eq_smul w
  rw [hEq0]
  simpa [hEq] using h


omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
private lemma src_secant_decomp (g g' : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (T T' L γ : ℝ) (hT : 0 < T) (hT' : 0 < T') (hL : 0 < L)
    (hγ : γ = L + |T' - T|) :
    γ⁻¹ • ((T')⁻¹ • g' - T⁻¹ • g) =
      (L / γ / T') • (L⁻¹ • (g' - g)) - ((T' - T) / (γ * T' * T)) • g := by
  have hγpos : 0 < γ := by rw [hγ]; positivity
  apply SymmTensor02Field.ext_apply
  intro x v u
  simp only [SymmTensor02Field.apply_smul, SymmTensor02Field.apply_sub]
  field_simp [hT.ne', hT'.ne', hL.ne', hγpos.ne']
  ring


private lemma src_tendsto_div_pointwise {a b : ℕ → ℝ} {A B : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) (hB : B ≠ 0) :
    Tendsto (fun i => a i / b i) atTop (𝓝 (A / B)) := by
  convert ha.div hb hB using 1

private lemma src_source_normalized_secant_tendsto {X : CylinderExponents}
    {L : Marking (M := M) X}
    {w : MarkedWitness X L} {w_i : ℕ → MarkedWitness X L} {Li : ℕ → ℝ}
    (hsrc : IsSourceSequence X L w w_i Li)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (p : ℝ × ℝ)
    (ha : Tendsto (fun i => Li (φ i) / (Li (φ i) + |(w_i (φ i)).T - w.T|))
      atTop (𝓝 p.1))
    (ht : Tendsto (fun i => ((w_i (φ i)).T - w.T) /
      (Li (φ i) + |(w_i (φ i)).T - w.T|)) atTop (𝓝 p.2)) :
    Tendsto (fun i => (Li (φ i) + |(w_i (φ i)).T - w.T|)⁻¹ •
      (((w_i (φ i)).flow.base.metric 0).toSymmTensor02Field -
        (w.flow.base.metric 0).toSymmTensor02Field)) atTop
      (𝓝 ((p.1 / w.T) • L.tensor -
        (p.2 / (w.T * w.T)) • w.metric.toMetric.toSymmTensor02Field)) := by
  let γ0 : ℕ → ℝ := fun i => Li i + |(w_i i).T - w.T|
  let gTen : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
    w.metric.toMetric.toSymmTensor02Field
  let bTen : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
    (w.flow.base.metric 0).toSymmTensor02Field
  let biTen : ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
    fun i => ((w_i i).flow.base.metric 0).toSymmTensor02Field
  let s : ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
    fun i => (Li i)⁻¹ • ((w_i i).metric.toMetric.toSymmTensor02Field - gTen)
  have hTcomp : Tendsto (fun i => (w_i (φ i)).T) atTop (𝓝 w.T) :=
    (src_source_T_tendsto (M := M) hsrc).comp hφ.tendsto_atTop
  have hscomp : Tendsto (fun i => s (φ i)) atTop (𝓝 L.tensor) := by
    have h := (src_source_secant_tendsto (M := M) hsrc).comp hφ.tendsto_atTop
    convert h using 1
    ext i
    rfl
  have hcoef1 : Tendsto (fun i => Li (φ i) / γ0 (φ i) / (w_i (φ i)).T) atTop
      (𝓝 (p.1 / w.T)) := by
    simpa [γ0] using src_tendsto_div_pointwise ha hTcomp w.T_pos.ne'
  have hcoef2 : Tendsto (fun i =>
      (((w_i (φ i)).T - w.T) / γ0 (φ i)) / ((w_i (φ i)).T * w.T)) atTop
      (𝓝 (p.2 / (w.T * w.T))) := by
    simpa [γ0] using src_tendsto_div_pointwise ht
      (hTcomp.mul tendsto_const_nhds) (mul_ne_zero w.T_pos.ne' w.T_pos.ne')
  have hterm1 : Tendsto (fun i =>
      (Li (φ i) / γ0 (φ i) / (w_i (φ i)).T) • s (φ i)) atTop
      (𝓝 ((p.1 / w.T) • L.tensor)) := hcoef1.smul hscomp
  have hterm2 : Tendsto (fun i =>
      ((((w_i (φ i)).T - w.T) / γ0 (φ i)) / ((w_i (φ i)).T * w.T)) • gTen) atTop
      (𝓝 ((p.2 / (w.T * w.T)) • gTen)) := hcoef2.smul tendsto_const_nhds
  have hmain := hterm1.sub hterm2
  have hdecomp : ∀ i, (γ0 (φ i))⁻¹ • (biTen (φ i) - bTen) =
      (Li (φ i) / γ0 (φ i) / (w_i (φ i)).T) • s (φ i) -
      ((((w_i (φ i)).T - w.T) / γ0 (φ i)) / ((w_i (φ i)).T * w.T)) • gTen := by
    intro i
    have hbi : biTen (φ i) =
        ((w_i (φ i)).T)⁻¹ • (w_i (φ i)).metric.toMetric.toSymmTensor02Field := by
      simpa [biTen, Met.toSymmTensor02Field] using
        src_normalizedInitial_eq_smul (w_i (φ i))
    have hb : bTen = w.T⁻¹ • w.metric.toMetric.toSymmTensor02Field := by
      simpa [bTen, Met.toSymmTensor02Field] using src_normalizedInitial_eq_smul w
    rw [hbi, hb]
    simp only [s, γ0]
    rw [src_secant_decomp (g := w.metric.toMetric.toSymmTensor02Field)
      (g' := (w_i (φ i)).metric.toMetric.toSymmTensor02Field)
      (T := w.T) (T' := (w_i (φ i)).T) (L := Li (φ i))
      (γ := Li (φ i) + |(w_i (φ i)).T - w.T|)
      w.T_pos (w_i (φ i)).T_pos (hsrc.1 (φ i)) rfl]
    simp only [gTen]
    congr 1
    field_simp
  exact hmain.congr' (Eventually.of_forall fun i => by
    simpa [γ0, biTen, bTen] using (hdecomp i).symm)


private lemma src_exists_pair_subseq {a t : ℕ → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (ht : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun i => a (φ i)) atTop (𝓝 p.1) ∧
        Tendsto (fun i => t (φ i)) atTop (𝓝 p.2) := by
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hKC : IsCountablyCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
    IsCompact.isCountablyCompact hK
  obtain ⟨p, hp, φ, hφ, hφt⟩ := hKC.isSeqCompact
    (x := fun i => (a i, t i)) (fun i => ⟨ha i, ht i⟩)
  have hpair : Tendsto (fun i => (a (φ i), t (φ i))) atTop (𝓝 p) := by
    convert hφt using 1
    ext i <;> rfl
  exact ⟨p, hp, φ, hφ,
    by
      convert (continuous_fst.tendsto p).comp hpair using 1
      ext i
      rfl,
    by
      convert (continuous_snd.tendsto p).comp hpair using 1
      ext i
      rfl⟩


omit [ConnectedSpace M] in
private lemma src_tendsto_functional
    {X : CylinderExponents}
    {L : Marking (M := M) X}
    {f : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M →ₗ[ℝ] ℝ} {C : ℝ}
    (hf : FunctionalBoundedBy L.background f C)
    {u : ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    {u0 : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    (hu : Tendsto u atTop (𝓝 u0)) :
    Tendsto (fun i => f (u i)) atTop (𝓝 (f u0)) := by
  have hsem : Tendsto (fun i => tensor02SeminormFun L.background Set.univ 0 (u i - u0))
      atTop (𝓝 0) :=
    (SymmTensor02Field.tendsto_iff_compact L.background).mp hu 0
  have hEq : ∀ A, tensor02SeminormFun L.background Set.univ 0 A =
      tensorCNormSup L.background 0 A := by
    intro A
    unfold tensor02SeminormFun tensorCNormSup
    congr 1
    ext r
    constructor
    · rintro ⟨a, ha, x, _, h⟩
      have ha0 : a = 0 := Nat.le_zero.mp ha
      subst a
      exact ⟨x, h.symm⟩
    · rintro ⟨x, h⟩
      exact ⟨0, le_rfl, x, Set.mem_univ x, h.symm⟩
  have hnorm : Tendsto (fun i => tensorCNormSup L.background 0 (u i - u0))
      atTop (𝓝 0) := by
    simpa [hEq] using hsem
  have hbound : ∀ i, |f (u i - u0)| ≤
      C * tensorCNormSup L.background 0 (u i - u0) := fun i => hf _
  have hCnorm : Tendsto (fun i => C * tensorCNormSup L.background 0 (u i - u0))
      atTop (𝓝 0) := by
    simpa using hnorm.const_mul C
  have habs : Tendsto (fun i => |f (u i - u0)|) atTop (𝓝 0) :=
    squeeze_zero (fun i => abs_nonneg _) hbound hCnorm
  have hdiff : Tendsto (fun i => f (u i - u0)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact habs
  have hsum : Tendsto (fun i => f u0 + f (u i - u0)) atTop (𝓝 (f u0 + 0)) :=
    tendsto_const_nhds.add hdiff
  have heq : (fun i => f u0 + f (u i - u0)) = fun i => f (u i) := by
    funext i
    rw [← map_add]
    congr 1
    abel_nf
  simpa [heq] using hsum


private lemma src_eventually_functional_lower
    {X : CylinderExponents}
    {L : Marking (M := M) X}
    (w : MarkedWitness X L)
    {u : ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    {u0 : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    (hu : Tendsto u atTop (𝓝 u0))
    (hpos : 0 < |w.functionals.time u0| + |w.functionals.shape u0|) :
    ∀ᶠ i in atTop,
      (|w.functionals.time u0| + |w.functionals.shape u0|) / 2 ≤
        |w.functionals.time (u i)| + |w.functionals.shape (u i)| := by
  have hCreg : 0 ≤ (L.Creg : ℝ) := by exact_mod_cast L.Creg_pos.le
  have hT : Tendsto (fun i => w.functionals.time (u i)) atTop
      (𝓝 (w.functionals.time u0)) :=
    src_tendsto_functional w.regular.1 hu
  have hL : Tendsto (fun i => w.functionals.shape (u i)) atTop
      (𝓝 (w.functionals.shape u0)) :=
    src_tendsto_functional w.regular.2 hu
  have hsum : Tendsto (fun i => |w.functionals.time (u i)| +
      |w.functionals.shape (u i)|) atTop
      (𝓝 (|w.functionals.time u0| + |w.functionals.shape u0|)) := hT.abs.add hL.abs
  refine hsum.eventually (Ici_mem_nhds ?_)
  linarith


omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
private lemma src_eventually_gamma_log_le_rpow {γ : ℕ → ℝ} {α : ℝ}
    (_hα0 : 0 < α) (hα1 : α < 1) (hγ : Tendsto γ atTop (𝓝 0))
    (hpos : ∀ᶠ i in atTop, 0 < γ i) :
    ∀ᶠ i in atTop, γ i * Real.log (1 / γ i) ≤ γ i ^ α := by
  have hγ' : Tendsto γ atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hγ, hpos⟩
  have hbase : Tendsto (fun i => Real.log (γ i) * (γ i) ^ (1 - α)) atTop (𝓝 0) :=
    (tendsto_log_mul_rpow_nhdsGT_zero (by linarith)).comp hγ'
  have hneg : Tendsto (fun i => -(Real.log (γ i) * (γ i) ^ (1 - α))) atTop (𝓝 0) := by
    simpa using hbase.neg
  have hprod : Tendsto (fun i => (γ i) ^ (1 - α) * Real.log (1 / γ i)) atTop (𝓝 0) := by
    refine hneg.congr' ?_
    filter_upwards [hpos] with i hi
    rw [one_div, Real.log_inv]
    ring
  have hsmall : ∀ᶠ i in atTop, (γ i) ^ (1 - α) * Real.log (1 / γ i) < 1 :=
    hprod.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hpos, hsmall] with i hi hlt
  have hpow : 0 < γ i ^ α := Real.rpow_pos_of_pos hi α
  have hγeq : γ i ^ α * γ i ^ (1 - α) = γ i := by
    rw [← Real.rpow_add hi]
    have : α + (1 - α) = 1 := by ring
    rw [this, Real.rpow_one]
  calc
    γ i * Real.log (1 / γ i)
        = (γ i ^ α * γ i ^ (1 - α)) * Real.log (1 / γ i) := by rw [hγeq]
    _ = γ i ^ α * (γ i ^ (1 - α) * Real.log (1 / γ i)) := by ring
    _ ≤ γ i ^ α * 1 := by
      exact mul_le_mul_of_nonneg_left hlt.le hpow.le
    _ = γ i ^ α := mul_one _


omit [CompactSpace M] [ConnectedSpace M] in
private lemma src_tensor02Seminorm_zero_eq
    (gRef : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (A : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    tensor02SeminormFun gRef Set.univ 0 A = tensorCNormSup gRef 0 A := by
  unfold tensor02SeminormFun tensorCNormSup
  congr 1
  ext r
  constructor
  · rintro ⟨a, ha, x, _, h⟩
    have ha0 : a = 0 := Nat.le_zero.mp ha
    subst a
    exact ⟨x, h.symm⟩
  · rintro ⟨x, h⟩
    exact ⟨0, le_rfl, x, Set.mem_univ x, h.symm⟩

omit [ConnectedSpace M] in
private lemma src_continuous_tensorCNormSup
    (gRef : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    Continuous (fun A : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M =>
      tensorCNormSup gRef 0 A) := by
  have hcont : Continuous (fun A : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M =>
      tensor02Seminorm gRef isCompact_univ 0 A) :=
    (withSeminorms_tensor02SeminormFamily (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M))
      |>.continuous_seminorm ⟨gRef, Set.univ, isCompact_univ, 0⟩
  convert hcont using 1
  ext A
  rw [tensor02Seminorm_apply]
  exact (src_tensor02Seminorm_zero_eq gRef A).symm


theorem sourceSequenceUniformData (X : CylinderExponents)
    (L : Marking (M := M) X)
    (w : MarkedWitness X L) :
    SourceSequenceUniformData (M := M) X L w := by
  classical
  intro w_i Li hsrc
  let γ0 : ℕ → ℝ := fun i => Li i + |(w_i i).T - w.T|
  let bMet : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M := ⟨w.flow.base.metric 0⟩
  let biMet : ℕ → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
    fun i => ⟨(w_i i).flow.base.metric 0⟩
  let bTen : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
    (w.flow.base.metric 0).toSymmTensor02Field
  let biTen : ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
    fun i => ((w_i i).flow.base.metric 0).toSymmTensor02Field
  let sec : ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
    fun i => (γ0 i)⁻¹ • (biTen i - bTen)
  have hγ0_pos : ∀ i, 0 < γ0 i := by
    intro i
    dsimp [γ0]
    linarith [hsrc.1 i, abs_nonneg ((w_i i).T - w.T)]
  have hb : Tendsto biMet atTop (𝓝 bMet) := by
    simpa [biMet, bMet] using src_source_normalized_tendsto (M := M) hsrc
  let K : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) := insert bMet (Set.range biMet)
  have hK : IsCompact K := by
    simpa [K] using hb.isCompact_insert_range
  have hbK : bMet ∈ K := by simp [K]
  have hbiK : ∀ i, biMet i ∈ K := by
    intro i
    simp only [K, Set.mem_insert_iff, Set.mem_range]
    exact Or.inr ⟨i, rfl⟩
  have hmax : ∀ g ∈ K, (1 : ℝ≥0∞) ≤ maximalTime g.toMetric := by
    intro g hg
    simp only [K, Set.mem_insert_iff, Set.mem_range] at hg
    rcases hg with rfl | ⟨i, rfl⟩
    · rw [maximalTime_normalizedFlow w]
    · rw [maximalTime_normalizedFlow (w_i i)]
  -- scalar parameter subsequence
  let a : ℕ → ℝ := fun i => Li i / γ0 i
  let t : ℕ → ℝ := fun i => ((w_i i).T - w.T) / γ0 i
  have ha_mem : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have hγ := hγ0_pos i
    constructor
    · dsimp [a]
      exact div_nonneg (hsrc.1 i).le hγ.le
    · dsimp [a]
      rw [div_le_one hγ]
      dsimp [γ0]
      linarith [abs_nonneg ((w_i i).T - w.T)]
  have ht_mem : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    have hγ := hγ0_pos i
    have h : |t i| ≤ 1 := by
      dsimp [t]
      rw [abs_div, abs_of_pos hγ, div_le_one hγ]
      dsimp [γ0]
      linarith [abs_nonneg ((w_i i).T - w.T), hsrc.1 i]
    exact abs_le.mp h
  obtain ⟨p, hp, φ, hφ, ha_tendsto, ht_tendsto⟩ :=
    src_exists_pair_subseq ha_mem ht_mem
  -- convergence of the normalized secants
  let hInf : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
    (p.1 / w.T) • L.tensor - (p.2 / (w.T * w.T)) •
      w.metric.toMetric.toSymmTensor02Field
  have hconv : Tendsto (fun i => sec (φ i)) atTop (𝓝 hInf) := by
    have h := src_source_normalized_secant_tendsto (M := M) hsrc φ hφ p
      (by simpa [a, γ0] using ha_tendsto) (by simpa [t, γ0] using ht_tendsto)
    simpa [sec, γ0, biTen, bTen, hInf] using h
  -- positive response at the limit
  have hTb_hInf : w.functionals.time hInf =
      (p.1 / w.T) * w.functionals.time L.tensor - p.2 / w.T := by
    dsimp [hInf]
    rw [map_sub, map_smul, map_smul, w.func_time]
    simp only [smul_eq_mul]
    field_simp [w.T_pos.ne']
  have hLb_hInf : w.functionals.shape hInf =
      (p.1 / w.T) * w.functionals.shape L.tensor := by
    dsimp [hInf]
    rw [map_sub, map_smul, map_smul, w.func_shape]
    simp only [smul_eq_mul, mul_zero, sub_zero]
  have hsum_const : ∀ i, a (φ i) + |t (φ i)| = 1 := by
    intro i
    have hγ := hγ0_pos (φ i)
    dsimp [a, t, γ0]
    rw [abs_div, abs_of_pos hγ, ← add_div]
    exact div_self (ne_of_gt hγ)
  have hsum_tendsto : Tendsto (fun i => a (φ i) + |t (φ i)|) atTop
      (𝓝 (p.1 + |p.2|)) := ha_tendsto.add ht_tendsto.abs
  have hsum_p : p.1 + |p.2| = 1 := by
    refine tendsto_nhds_unique hsum_tendsto ?_
    simp [hsum_const]
  have hresp : 0 < |w.functionals.time hInf| + |w.functionals.shape hInf| := by
    by_cases ha0 : p.1 = 0
    · have hp2 : |p.2| = 1 := by
        have := hsum_p
        rw [ha0, zero_add] at this
        exact this
      rw [hTb_hInf, hLb_hInf, ha0]
      simp only [zero_div, zero_mul, abs_zero, add_zero]
      have hp2' : |p.2 / w.T| = 1 / w.T := by
        rw [abs_div, abs_of_pos w.T_pos, hp2]
      have hfirst : |0 - p.2 / w.T| = 1 / w.T := by
        rw [zero_sub, abs_neg, hp2']
      rw [hfirst]
      exact div_pos one_pos w.T_pos
    · have hapos : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm ha0)
      have hcoef : 0 < p.1 / w.T := div_pos hapos w.T_pos
      have hv : 0 < |w.functionals.shape L.tensor| := by
        have hn : (0 : ℝ) < (L.n : ℝ) := by exact_mod_cast L.n_pos
        exact lt_trans (div_pos one_pos hn) w.response
      have hterm : 0 < |(p.1 / w.T) * w.functionals.shape L.tensor| := by
        rw [abs_mul, abs_of_pos hcoef]
        exact mul_pos hcoef hv
      rw [hLb_hInf]
      linarith [abs_nonneg (w.functionals.time hInf)]
  -- eventual facts along φ
  let c : ℝ := (|w.functionals.time hInf| + |w.functionals.shape hInf|) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hlow_sec : ∀ᶠ i in atTop,
      c ≤ |w.functionals.time (sec (φ i))| + |w.functionals.shape (sec (φ i))| := by
    have h := src_eventually_functional_lower w hconv hresp
    simpa [c] using h
  have hlow_ev : ∀ᶠ i in atTop, c ≤ |necessaryRemainder w (w_i (φ i)) (γ0 (φ i))| := by
    filter_upwards [hlow_sec] with i hi
    have hEq : sec (φ i) =
        fastSecant (normalizedInitial w) (normalizedInitial (w_i (φ i))) (γ0 (φ i)) := rfl
    rw [hEq] at hi
    have hnn : 0 ≤ |w.functionals.time
        (fastSecant (normalizedInitial w) (normalizedInitial (w_i (φ i))) (γ0 (φ i)))| +
        |w.functionals.shape
          (fastSecant (normalizedInitial w) (normalizedInitial (w_i (φ i))) (γ0 (φ i)))| := by
      positivity
    simpa [necessaryRemainder, abs_of_nonneg hnn] using hi
  have hγ_tendsto : Tendsto (fun i => γ0 (φ i)) atTop (𝓝 0) :=
    hsrc.2.1.comp hφ.tendsto_atTop
  have hγlt_ev : ∀ᶠ i in atTop, γ0 (φ i) < 1 :=
    hγ_tendsto.eventually (Iio_mem_nhds zero_lt_one)
  have hγpos_ev : ∀ᶠ i in atTop, 0 < γ0 (φ i) :=
    Eventually.of_forall fun i => hγ0_pos (φ i)
  have hα0 : 0 < X.alpha := by linarith [X.D_gt_one, X.alpha_gt]
  have harc_small : ∀ᶠ i in atTop,
      γ0 (φ i) * Real.log (1 / γ0 (φ i)) ≤ (γ0 (φ i)) ^ X.alpha :=
    src_eventually_gamma_log_le_rpow hα0 X.alpha_lt_one hγ_tendsto hγpos_ev
  have hcond_ev : ∀ᶠ i in atTop,
      (¬ L.kind.isReflected → ∀ y y' : ℝ, (w_i (φ i)).mark_arc = some y' →
        w.mark_arc = some y → |y' - y| ≤ (γ0 (φ i)) ^ X.alpha) ∧
      (L.kind.isReflected → ∀ r : ReflectedAxisData M, L.reflected = some r →
        ∃ P : ReflectedPlaneClass X L (w_i (φ i)).chart, P.planeClass = r.planeClass) := by
    by_cases hrefl : L.kind.isReflected
    · have href_all : ∀ᶠ i in atTop,
          ∀ r : ReflectedAxisData M, L.reflected = some r →
            ∃ P : ReflectedPlaneClass X L (w_i (φ i)).chart, P.planeClass = r.planeClass := by
        cases hr : L.reflected with
        | none =>
            filter_upwards with i r hr'
            simp at hr'
        | some r =>
            have hkind : L.kind = CylinderType.reflected := by
              cases hk : L.kind <;> simp [hk, CylinderType.isReflected] at hrefl ⊢
            have h := hsrc.2.2.2.2 hkind r hr
            have hcomp := hφ.tendsto_atTop.eventually h
            filter_upwards [hcomp] with i hi r' hr'
            have hr'eq : r' = r := by simpa [hr, eq_comm] using hr'
            subst hr'eq
            exact hi
      filter_upwards [href_all] with i hi
      exact ⟨fun hnot => False.elim (hnot hrefl), fun _ r hr => hi r hr⟩
    · have harc_src : ∀ᶠ i in atTop,
          ∀ y y' : ℝ, (w_i (φ i)).mark_arc = some y' → w.mark_arc = some y →
            |y' - y| ≤ γ0 (φ i) * Real.log (1 / γ0 (φ i)) := by
        have h := hsrc.2.2.2.1 hrefl 1 zero_lt_one
        have hcomp := hφ.tendsto_atTop.eventually h
        simpa [γ0, Function.comp_apply] using hcomp
      filter_upwards [harc_src, harc_small] with i hi hsmall
      exact ⟨fun _ y y' hy' hy => (hi y y' hy' hy).trans hsmall,
        fun h => False.elim (hrefl h)⟩
  -- uniform C^0 bound from continuity
  let B0 : ℝ := tensorCNormSup L.background 0 hInf + 1
  have hB0_nonneg : 0 ≤ B0 := by
    dsimp [B0]
    linarith [src_tensorCNormSup_nonneg L.background 0 hInf]
  have hsec_ev : ∀ᶠ i in atTop, tensorCNormSup L.background 0 (sec (φ i)) ≤ B0 := by
    have hcont := src_continuous_tensorCNormSup L.background
    have hlim : Tendsto (fun i => tensorCNormSup L.background 0 (sec (φ i))) atTop
        (𝓝 (tensorCNormSup L.background 0 hInf)) :=
      (hcont.continuousAt.tendsto).comp hconv
    refine hlim.eventually (Iic_mem_nhds ?_)
    dsimp [B0]
    linarith
  -- shift the subsequence so that all eventual facts hold for every index
  have hAll_ev : ∀ᶠ i in atTop, γ0 (φ i) < 1 ∧
      c ≤ |necessaryRemainder w (w_i (φ i)) (γ0 (φ i))| ∧
      tensorCNormSup L.background 0 (sec (φ i)) ≤ B0 ∧
      ((¬ L.kind.isReflected → ∀ y y' : ℝ, (w_i (φ i)).mark_arc = some y' →
        w.mark_arc = some y → |y' - y| ≤ (γ0 (φ i)) ^ X.alpha) ∧
      (L.kind.isReflected → ∀ r : ReflectedAxisData M, L.reflected = some r →
        ∃ P : ReflectedPlaneClass X L (w_i (φ i)).chart, P.planeClass = r.planeClass)) := by
    filter_upwards [hγlt_ev, hlow_ev, hsec_ev, hcond_ev] with i hi1 hi2 hi3 hi4
    exact ⟨hi1, hi2, hi3, hi4⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hAll_ev
  let ψ : ℕ → ℕ := fun i => φ (i + N)
  have hψ : StrictMono ψ := by
    intro i j hij
    exact hφ (Nat.add_lt_add_right hij N)
  refine ⟨K, B0, 1, c, ψ, hψ, hB0_nonneg, zero_le_one, hc, hK, hmax,
    hbK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hbiK (ψ i)
  · intro i
    have h := (hN (i + N) (Nat.le_add_left N i)).1
    exact ⟨hγ0_pos (ψ i), h⟩
  · exact Eventually.of_forall fun i => by
      simpa [sec, γ0, normalizedInitial, fastSecant] using
        (hN (i + N) (Nat.le_add_left N i)).2.2.1
  · intro hnot i y y' hy' hy
    have h := (hN (i + N) (Nat.le_add_left N i)).2.2.2.1 hnot y y' hy' hy
    simpa using h
  · intro hrefl r hr i
    have h := (hN (i + N) (Nat.le_add_left N i)).2.2.2.2 hrefl r hr
    exact h
  · intro i
    simpa [sec, γ0, necessaryRemainder, biTen, bTen, normalizedInitial, fastSecant]
      using (hN (i + N) (Nat.le_add_left N i)).2.1


/-- There is an axial scalar test pair matching the axis kind of every marking.  On a
signed axis use `testScalarPair` (`P = x`), on a reflected axis use
`testScalarPairReflected` (`P = x² - 2`); both are constructed in
`GenericTypeI/FastBranch/PropTest.lean` from the fixed cutoff bump. -/
theorem exists_axialTest_matching (k : CylinderType) :
    ∃ T : ScalarTestPair, IsAxialTest T ∧ MatchesAxisKind k T := by
  by_cases h : k.isReflected
  · refine ⟨testScalarPairReflected, testScalarPairReflected_axial, ?_⟩
    simp [MatchesAxisKind, h, testScalarPairReflected_reflected]
  · refine ⟨testScalarPair, testScalarPair_axial, ?_⟩
    simp [MatchesAxisKind, h, testScalarPair_signed]

/-- Build `SourceSequenceNecessaryData` from Step 1 (`sourceSequenceUniformData`), Step 2
(`LemUniformFastSecantsStatement`), and Step 3 (`StoppedTerminalScalarDecay`). -/
theorem sourceSequenceNecessaryData_of_uniform
    {X : CylinderExponents}
    {L : Marking (M := M) X}
    {w : MarkedWitness X L}
    (huniform : LemUniformFastSecantsStatement.{u})
    (hdecay : StoppedTerminalScalarDecay.{u})
    (hstep : SourceSequenceUniformData (M := M) X L w) :
    SourceSequenceNecessaryData (M := M) X L w := by
  classical
  intro w_i Li hsrc
  obtain ⟨K, B0, Ay, c, φ, hφ, hB0, hAy, hc, hK, hmax, hbK, hbiK,
    hγ, hsec, harc, href, hlow⟩ := hstep w_i Li hsrc
  obtain ⟨T, hTaxial, hTmatch⟩ := exists_axialTest_matching L.kind
  let ctrim : ℝ := min (1 / 4) ((L.cstar : ℝ) / 2)
  have hctrim_pos : 0 < ctrim := by
    refine lt_min (by norm_num) ?_
    have hcstar : 0 < (L.cstar : ℝ) := by exact_mod_cast L.bounds_pos.1
    linarith
  have hctrim_le : ctrim ≤ 1 / 4 := min_le_left _ _
  have hctrim_cstar : ctrim ≤ (L.cstar : ℝ) := by
    refine (min_le_right _ _).trans ?_
    have hcstar : 0 < (L.cstar : ℝ) := by exact_mod_cast L.bounds_pos.1
    linarith
  have heta : IsEvenCutoffProfile standardEvenCutoffProfile :=
    standardEvenCutoffProfile_isEvenCutoffProfile
  obtain ⟨omega, r0, C_nec, _C_b, hr0, hCnec, _hCb, _homega_nonneg, _homega_mono,
    homega_tendsto, hbound⟩ :=
    huniform M X L T B0 Ay ctrim standardEvenCutoffProfile K hTaxial hTmatch hB0 hAy
      hctrim_pos hctrim_le hctrim_cstar heta hK hmax
  obtain ⟨C', r1, hC', hr1, hdecayBound⟩ :=
    hdecay M X L T B0 Ay K hTaxial hTmatch hB0 hAy hK hmax
  let γ0 : ℕ → ℝ := fun i => Li (φ i) + |(w_i (φ i)).T - w.T|
  have hγ_tendsto : Tendsto γ0 atTop (𝓝 0) := hsrc.2.1.comp hφ.tendsto_atTop
  have hsmall : ∀ᶠ i in atTop, γ0 i ≤ r0 ∧ γ0 i ≤ r1 ∧
      tensorCNormSup L.background 0
        (fastSecant (normalizedInitial w) (normalizedInitial (w_i (φ i))) (γ0 i)) ≤ B0 := by
    have h1 : ∀ᶠ i in atTop, γ0 i ≤ r0 := hγ_tendsto.eventually (Iic_mem_nhds hr0)
    have h2 : ∀ᶠ i in atTop, γ0 i ≤ r1 := hγ_tendsto.eventually (Iic_mem_nhds hr1)
    have h3 : ∀ᶠ i in atTop,
        tensorCNormSup L.background 0
          (fastSecant (normalizedInitial w) (normalizedInitial (w_i (φ i))) (γ0 i)) ≤ B0 := by
      simpa [γ0] using hsec
    filter_upwards [h1, h2, h3] with i hi1 hi2 hi3
    exact ⟨hi1, hi2, hi3⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  let ψ : ℕ → ℕ := fun i => φ (i + N)
  have hψ : StrictMono ψ := fun i j hij => hφ (Nat.add_lt_add_right hij N)
  let γ : ℕ → ℝ := fun i => Li (ψ i) + |(w_i (ψ i)).T - w.T|
  let Dexp : ℝ := if L.kind.isReflected then X.Dref else X.D
  let H : ℕ → ℝ := fun i => Dexp * Real.log (1 / γ i)
  have hexistsM : ∀ i : ℕ, ∃ m : ℝ, 0 ≤ m ∧
      |necessaryRemainder w (w_i (ψ i)) (γ i)| ≤
        C_nec * m / (γ i * Real.exp (axisLambda L.kind * H i)) + omega (γ i) ∧
      m ≤ C' * Real.exp (-(X.beta * H i)) := by
    intro i
    have hNi := hN (i + N) (Nat.le_add_left N i)
    have hγi_eq : γ i = γ0 (i + N) := rfl
    have hpos : 0 < γ i := (hγ (i + N)).1
    have hlt1 : γ i < 1 := (hγ (i + N)).2
    have hle_r0 : γ i ≤ r0 := hγi_eq ▸ hNi.1
    have hle_r1 : γ i ≤ r1 := hγi_eq ▸ hNi.2.1
    have hsec_i : tensorCNormSup L.background 0
        (fastSecant (normalizedInitial w) (normalizedInitial (w_i (ψ i))) (γ i)) ≤ B0 :=
      hγi_eq ▸ hNi.2.2
    obtain ⟨κ, comp, Xhom, b, _hroot, _hb_quarter, _hb_lin, _hb_quad,
      _hclock, _htheta, _hseed, hcompS, hcompH,
      hchart0, hchart1, _hseedL2, _hcut, _hX0, _hXbnd, _hseedRem,
      _hinit, _haxial, hnecessary⟩ :=
      hbound (γ i) (γ i) w (w_i (ψ i)) hpos hlt1 le_rfl hle_r0
        hbK (hbiK (i + N)) (fun _ _ => hsec_i)
        (fun hnot y y' hy hy' => harc hnot (i + N) y y' hy' hy)
        (fun hrefl r hr => href hrefl r hr (i + N))
    have hdec := hdecayBound (γ i) w (w_i (ψ i)) hpos hlt1 hle_r1
      hbK (hbiK (i + N)) (fun _ _ => hsec_i)
      (fun hnot y y' hy hy' => harc hnot (i + N) y y' hy' hy)
      (fun hrefl r hr => href hrefl r hr (i + N))
      comp hcompS hcompH hchart0 hchart1
    refine ⟨sliceScalarMeasurementMax T (H i) w (w_i (ψ i)) comp, ?_, ?_, ?_⟩
    · exact le_max_of_le_left (abs_nonneg _)
    · have hnn : 0 ≤ necessaryRemainder w (w_i (ψ i)) (γ i) := by
        unfold necessaryRemainder
        positivity
      rw [abs_of_nonneg hnn]
      exact hnecessary
    · simpa [H, Dexp, hcompH] using hdec
  let Mseq : ℕ → ℝ := fun i => Classical.choose (hexistsM i)
  have hMspec : ∀ i : ℕ, 0 ≤ Mseq i ∧
      |necessaryRemainder w (w_i (ψ i)) (γ i)| ≤
        C_nec * Mseq i / (γ i * Real.exp (axisLambda L.kind * H i)) + omega (γ i) ∧
      Mseq i ≤ C' * Real.exp (-(X.beta * H i)) :=
    fun i => Classical.choose_spec (hexistsM i)
  have hγψ_tendsto : Tendsto γ atTop (𝓝 0) := hsrc.2.1.comp hψ.tendsto_atTop
  refine ⟨ψ, γ, H, Mseq, fun i => omega (γ i), C_nec, C', hψ, ?_, ?_, ?_, ?_,
    hCnec, hC', homega_tendsto.comp hγψ_tendsto, ?_, ?_, ⟨c, hc, ?_⟩⟩
  · intro i
    rfl
  · intro i
    exact hγ (i + N)
  · intro i
    rfl
  · intro i
    exact (hMspec i).1
  · intro i
    exact (hMspec i).2.1
  · intro i
    exact (hMspec i).2.2
  · intro i
    exact hlow (i + N)

/-- The manuscript's final contradiction in faithful form
(`paper/generic-type-i.tex`, lines 18078--18105), from the corrected Step 2--3 data.

Write `D = D_exp`, `λ = axisLambda L.kind` and `p = (β + λ) D - 1 > 0`.  The two
displayed bounds give
`|T_b(h)| + |Λ_b(h)| ≤ C C' e^{-(β+λ)H}/γ + ω = C C' γ^p + ω`,
and both terms tend to zero as `γ → 0`; this contradicts the positive lower bound
`c`.  The exponent is positive on a signed axis by `D(β + 1/2) > 1` and on a
reflected axis by `Dref β > 1`. -/
theorem propFixedSourceExclusion_of_necessary
    {X : CylinderExponents}
    {L : Marking (M := M) X}
    {w : MarkedWitness X L}
    (hdata : SourceSequenceNecessaryData (M := M) X L w) :
    ¬ ∃ (w_i : ℕ → MarkedWitness X L) (Li : ℕ → ℝ),
      IsSourceSequence X L w w_i Li := by
  classical
  rintro ⟨w_i, Li, hsrc⟩
  obtain ⟨φ, γ, H, Mseq, omega, C, C', hφ, hγ_eq, hγ_pos, hH, _hM_nonneg,
    hC, hC', homega, hnec, hM, hlow⟩ := hdata w_i Li hsrc
  let Dexp : ℝ := if L.kind.isReflected then X.Dref else X.D
  have hExp : 1 < Dexp * (X.beta + axisLambda L.kind) := by
    simpa [Dexp] using exponent_gt_one X L
  have hγ_tendsto : Tendsto γ atTop (𝓝 0) := by
    have h' : Tendsto (fun i => Li (φ i) + |(w_i (φ i)).T - w.T|) atTop (𝓝 0) :=
      hsrc.2.1.comp hφ.tendsto_atTop
    rw [funext hγ_eq]
    exact h'
  have hγ_pos_ev : ∀ᶠ i in atTop, 0 < γ i :=
    Eventually.of_forall fun i => (hγ_pos i).1
  have hp : 0 < (X.beta + axisLambda L.kind) * Dexp - 1 := by
    nlinarith [hExp]
  have hratio : Tendsto
      (fun i => Real.exp (-(X.beta + axisLambda L.kind) * H i) / γ i)
      atTop (𝓝 0) := by
    refine (tendsto_rpow_zero_of_tendsto_zero hp hγ_tendsto hγ_pos_ev).congr' ?_
    filter_upwards [hγ_pos_ev] with i hi
    rw [hH i]
    exact (exp_neg_mul_div_eq_rpow Dexp X.beta (axisLambda L.kind) (γ i) hi).symm
  have hupper : ∀ i : ℕ,
      |necessaryRemainder w (w_i (φ i)) (γ i)| ≤
        C * C' * (Real.exp (-(X.beta + axisLambda L.kind) * H i) / γ i) + omega i := by
    intro i
    have hγi : 0 < γ i := (hγ_pos i).1
    have hexp_pos : 0 < Real.exp (axisLambda L.kind * H i) := Real.exp_pos _
    have hden : 0 < γ i * Real.exp (axisLambda L.kind * H i) := mul_pos hγi hexp_pos
    calc
      |necessaryRemainder w (w_i (φ i)) (γ i)| ≤
          C * Mseq i / (γ i * Real.exp (axisLambda L.kind * H i)) + omega i :=
        hnec i
      _ ≤ C * (C' * Real.exp (-(X.beta * H i))) /
            (γ i * Real.exp (axisLambda L.kind * H i)) + omega i := by
        gcongr
        exact hM i
      _ = C * C' * (Real.exp (-(X.beta + axisLambda L.kind) * H i) / γ i) +
            omega i := by
        have hexpG : Real.exp (-(X.beta + axisLambda L.kind) * H i) =
            Real.exp (-(X.beta * H i)) / Real.exp (axisLambda L.kind * H i) := by
          rw [← Real.exp_sub]
          congr 1
          ring
        rw [hexpG]
        field_simp [hγi.ne', hexp_pos.ne']
  have hlim : Tendsto
      (fun i => C * C' * (Real.exp (-(X.beta + axisLambda L.kind) * H i) / γ i) +
        omega i) atTop (𝓝 0) := by
    simpa using (hratio.const_mul (C * C')).add homega
  have hzero : Tendsto
      (fun i => |necessaryRemainder w (w_i (φ i)) (γ i)|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun i => abs_nonneg _) hupper
  obtain ⟨c, hc, hlow'⟩ := hlow
  have hcle : c ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hzero (Eventually.of_forall hlow')
  linarith

/-- The final contradiction of `prop:fixed-source-exclusion`
(`paper/generic-type-i.tex`, lines 18078--18105), from the normalized Step 1 data,
Step 2 (`LemUniformFastSecantsStatement`), and Step 3 (`StoppedTerminalScalarDecay`). -/
theorem propFixedSourceExclusion_of_uniform
    {X : CylinderExponents}
    {L : Marking (M := M) X}
    {w : MarkedWitness X L}
    (huniform : LemUniformFastSecantsStatement.{u})
    (hdecay : StoppedTerminalScalarDecay.{u})
    (hstep : SourceSequenceUniformData (M := M) X L w) :
    ¬ ∃ (w_i : ℕ → MarkedWitness X L) (Li : ℕ → ℝ),
      IsSourceSequence X L w w_i Li :=
  propFixedSourceExclusion_of_necessary (M := M)
    (sourceSequenceNecessaryData_of_uniform huniform hdecay hstep)

/-- `prop:fixed-source-exclusion` (`paper/generic-type-i.tex`, lines 18022--18045) from
`LemUniformFastSecantsStatement` and `StoppedTerminalScalarDecay`.

The normalized Step 1 data are proved in `sourceSequenceUniformData`; Step 2
(`huniform`) supplies `eq:necessary-two-flow-bound`, Step 3 (`hdecay`) supplies
`M_H ≤ C' e^{-β H}`, and `propFixedSourceExclusion_of_uniform` derives the
contradiction via `SourceSequenceNecessaryData`. -/
theorem propFixedSourceExclusion_of
    (huniform : LemUniformFastSecantsStatement.{u})
    (hdecay : StoppedTerminalScalarDecay.{u}) :
    PropFixedSourceExclusionStatement.{u} := by
  intro M _ _ _ _ _ _ X L _hv w
  exact propFixedSourceExclusion_of_uniform (M := M) huniform hdecay
    (sourceSequenceUniformData (M := M) X L w)
/-- The faithful global form of `prop:fixed-source-exclusion`: from the Step 2--3 data for
every marked witness, prove the exclusion statement. -/
theorem propFixedSourceExclusion_of_necessary_all
    (hdata : ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
      [ConnectedSpace M],
      letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
        IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
          (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ (X : CylinderExponents)
        (L : Marking (M := M) X)
        (w : MarkedWitness X L), SourceSequenceNecessaryData (M := M) X L w) :
    PropFixedSourceExclusionStatement.{u} := by
  intro M _ _ _ _ _ _ X L _hv w
  exact propFixedSourceExclusion_of_necessary (M := M) (hdata M X L w)

end FixedSource

end GenericTypeI
