/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Defs.SlowBranch
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage

/-!
# Statement layer for Section 9 (`A Type I neighborhood on the slow branch`)

This file states, as `def ...Statement : Prop`, the 23 results of Section 9 of
`paper/generic-type-i.tex`, lines 4646--9063.  The statements are unweakened paraphrases of the
manuscript, with the quantitative constants and quantifier order preserved.  The reusable
Section 9 vocabulary is in `GenericTypeI/Defs/SlowBranch.lean`.

## Sources
* Manuscript (`paper/generic-type-i.tex`), Section 9, lines 4646--9063.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Topology
open DifferentialGeometry.SpaceOfMetrics

universe u

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [BoundarylessManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M]

local instance sec09LocalInst1 : MeasurableSpace M := borel M
local instance sec09LocalInst2 : BorelSpace M := ⟨rfl⟩

/-- Theorem `thm:slow-kernel-neighborhood` (manuscript lines 4661--4667): at a slow
cylindrical terminal kernel of a finite first singular time, the rescaled curvature is bounded
in a full regular-and-terminal neighbourhood. -/
def ThmSlowKernelNeighborhoodStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
    T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    HasCylindricalTangent F K z → IsSlowBranch (F := F) (K := K) z →
    IsTypeINeighborhood F K z

/-- Lemma `lem:slow-good-slice` (manuscript lines 4672--4693): the quadratic metric expansion
on late slow slices, with its `C^20` remainder bound, `C^16` convergence and Gaussian
convergence of the lifted kernel measures of `z`, carrying the quotient kind `quot` of the
cylindrical tangent flow at `z`. -/
def LemSlowGoodSliceStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
    (quot : CylinderQuotient),
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
    T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    HasCylindricalTangentOfKind F K z quot → IsSlowBranch (F := F) (K := K) z →
    Nonempty (SlowGoodSliceFamily F K z quot)

/-- Lemma `lem:slow-reference` (`paper/generic-type-i.tex`, lines 5185--5197): curvature,
dual-gradient `|dx|² ≤ 1` (and `1 ≤ V = g_*(∂_x, ∂_x)`), Hessian `|∇² x|`, and higher-order
covariant curvature and Ricci-flow-error bounds for the comparison metric `g_*` on the manuscript's
domain `0 < λ = 1 - t ≤ 1` (`t ∈ [0, 1)`), with universal constants `C` and `C_m` independent of
the initial slice `(a, gstar)`.  (This replaces an earlier buggy draft that quantified `t : ℝ`
globally, inverted `|dx|² ≤ 1` to `g_{xx} ≤ 1`, and used unnormalized chart norms; those were Lean
translation defects, not manuscript errors.) -/
def LemSlowReferenceStatement : Prop :=
  (∃ C : ℝ, 0 < C ∧
    ∀ (a : ℝ), 0 < a → a ≤ 1 / 10 →
      ∀ gstar : ℝ → SmoothRiemannianMetric CylModel Cyl,
        (∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ (p : Cyl) (v w : TangentSpace CylModel p),
          (gstar t).inner p v w = slowReferenceCoeff a (1 - t) p v w) →
        (∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ p : Cyl,
          2 * lambdaMaxRmInv (I := CylModel) (gstar t) p ≤ (1 + C * a) / (1 - t)) ∧
        (∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ p : Cyl,
          1 ≤ (gstar t).inner p (0, 1) (0, 1)) ∧
        (∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ p : Cyl,
          normSq0S (I := CylModel) (gstar t) p 1
            (duSec slowHeightFun contMDiff_slowHeightFun p) ≤ 1) ∧
        (∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ p : Cyl,
          hessianNorm (gstar t) (fun q : Cyl => q.2) p ≤
            C * Real.sqrt (a / slowReferenceU a (1 - t) p.2))) ∧
  (∀ (a : ℝ), 0 < a → a ≤ 1 / 10 →
    ∀ gstar : ℝ → SmoothRiemannianMetric CylModel Cyl,
      (∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ (p : Cyl) (v w : TangentSpace CylModel p),
        (gstar t).inner p v w = slowReferenceCoeff a (1 - t) p v w) →
      ∀ t : ℝ, t ∈ Set.Ico 0 1 →
        ∃ E_t : Tensor0SField (𝕜 := ℝ) (I := CylModel) (M := Cyl) (n := (∞ : WithTop ℕ∞)) 2,
          ∀ (p : Cyl) (v w : TangentSpace CylModel p),
            E_t p ![v, w] = ricciFlowErrorWithinCoeff gstar t p v w) ∧
  (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧
    ∀ (a : ℝ), 0 < a → a ≤ 1 / 10 →
      ∀ gstar : ℝ → SmoothRiemannianMetric CylModel Cyl,
        (∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ (p : Cyl) (v w : TangentSpace CylModel p),
          (gstar t).inner p v w = slowReferenceCoeff a (1 - t) p v w) →
        (∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ p : Cyl,
          (slowReferenceU a (1 - t) p.2) ^ (1 + (m : ℝ) / 2) *
            curvatureDerivativeNorm (I := CylModel) (gstar t) m p ≤ Cm) ∧
        (∀ t : ℝ, t ∈ Set.Ico 0 1 →
          ∀ E_t : Tensor0SField (𝕜 := ℝ) (I := CylModel) (M := Cyl) (n := (∞ : WithTop ℕ∞)) 2,
            (∀ (p : Cyl) (v w : TangentSpace CylModel p),
              E_t p ![v, w] = ricciFlowErrorWithinCoeff gstar t p v w) →
            ∀ p : Cyl,
              (slowReferenceU a (1 - t) p.2) ^ (1 + (m : ℝ) / 2) *
                Real.sqrt (normSq0S (I := CylModel) (gstar t) p (2 + m)
                  (CheegerGromovCompactness.iterCov (I := CylModel) (gstar t) 2 E_t m p)) ≤
                Cm * a ^ 2 * (1 + |Real.log (1 - t)|)))

/-- Lemma `lem:canonical-jet-bounds` (manuscript lines 5273--5284): uniform bounds on
`∂_t R` and on `|∇^j Rm|` above a scalar-curvature threshold, for a compact family of initial
metrics. -/
def LemCanonicalJetBoundsStatement : Prop :=
  ∀ (Kset : Set (Met (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M)),
    IsCompact Kset → ∀ H : ℝ,
      ∀ k : ℕ, ∃ Qstar C : ℝ, 0 ≤ Qstar ∧ 0 < C ∧
        ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M),
          (⟨g0⟩ : Met (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) ∈ Kset →
          ∀ (t : ℝ) (p : M), 0 ≤ t → t ≤ H → t < (maximalTime g0).toReal →
            Qstar ≤ maxFlowScalar g0 t p →
              |deriv (fun s : ℝ => maxFlowScalar g0 s p) t| ≤
                  C * (maxFlowScalar g0 t p) ^ 2 ∧
                ∀ j : ℕ, j ≤ k →
                  rmJetNorm (M := M)
                    (maximalFlowMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 t)
                    p j ≤
                    ENNReal.ofReal (C * (maxFlowScalar g0 t p) ^ (1 + (j : ℝ) / 2))


/-- Local harmonic map heat flow condition for a family of quotient-aware comparison charts
`Φ : ℝ → CylQuotientChart M quot` on a time interval `It` and coordinate set `K ⊆ Cyl`:
around every `(t₀, z₀) ∈ It × K`, the local smooth inverse `ψ(s, y)` of `Φ s` satisfies
`∂_s ψ = Δ_{g₁(s), g₂(s)} ψ` at `(t₀, Φ t₀ z₀)`.  This applies uniformly to both product
(1-sheeted) and degree-two (`untwisted`, `reflected`) quotient charts. -/
def IsQuotientHarmonicMapHeatFlowOn
    {quot : CylinderQuotient}
    (g₁ : ℝ → SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M)
    (g₂ : ℝ → SmoothRiemannianMetric CylModel Cyl)
    (Φ : ℝ → CylQuotientChart M quot) (It : Set ℝ) (K : Set Cyl) : Prop :=
  ∀ t₀ ∈ It, ∀ z₀ ∈ K,
    ∃ (U : Set (ℝ × M)) (ψ : ℝ → M → Cyl),
      IsOpen U ∧ (t₀, Φ t₀ z₀) ∈ U ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) CylModel ∞
        (fun q : ℝ × M => ψ q.1 q.2) U ∧
      (∀ q ∈ U, q.1 ∈ It → ψ q.1 q.2 ∈ (Φ q.1).source ∧ Φ q.1 (ψ q.1 q.2) = q.2) ∧
      ψ t₀ (Φ t₀ z₀) = z₀ ∧
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) CylModel (fun s : ℝ => ψ s (Φ t₀ z₀)) It t₀
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (tensionVecGen (g₁ t₀) (g₂ t₀) (ψ t₀) (Φ t₀ z₀)))

/-- The Section 9 geometric block schedule (`paper/generic-type-i.tex`, lines 5375--5382):
`L² = 8 log(1/ε)`, `q^{nbl} = ε` with `q ∈ [qm, qp] ⊂ (0, 1)`, `λ_j = q^j`, `t_j = 1 - λ_j`,
`l_j = B₀ + L √λ_j`, `R_j = B₀ + (L - d) √λ_j`.  The last two fields record the positivity
`R_j > 0` of the comparison tube and its strict containment `R_j < l_j` in the starting tube;
these are the tube inequalities used at each block restart in the manuscript (the construction
takes `B₀` large and `d` a fixed collar-width margin, so both hold for every block).  No lower
bound `3/4 ≤ q` is imposed: the manuscript only takes `q` close to one, and the value `3/4`
belongs to a particular barrier proof, not to the schedule. -/
def IsSlowBlockSchedule (a ε qm qp q B₀ d : ℝ) (nbl : ℕ) (lam l R t : ℕ → ℝ) : Prop :=
  0 < a ∧ a ≤ 1 / 10 ∧ 0 < ε ∧ ε < 1 ∧ 0 < qm ∧ qm ≤ q ∧ q ≤ qp ∧ qp < 1 ∧
    0 ≤ B₀ ∧ 0 < d ∧ q ^ nbl = ε ∧
    (∀ j : ℕ, lam j = q ^ j) ∧
    (∀ j : ℕ, t j = 1 - lam j) ∧
    (∀ j : ℕ, l j = B₀ + Real.sqrt (8 * Real.log (1 / ε)) * Real.sqrt (lam j)) ∧
    (∀ j : ℕ, R j = B₀ + (Real.sqrt (8 * Real.log (1 / ε)) - d) * Real.sqrt (lam j)) ∧
    (∀ j : ℕ, 0 < R j) ∧
    (∀ j : ℕ, R j < l j)

/-- The standing initial-slice hypothesis of Lemmas `lem:slow-reference`--`lem:slow-restart`
(`paper/generic-type-i.tex`, lines 5351--5372): using `τ₀ = T - t₀` as the unit of squared
length (so `sliceRescaledMetric F t0 s = τ₀⁻¹ g(t₀ + τ₀ s)` starts at `s = 0`), with
`|a / ε - 1 / 4| ≤ δratio` (encoding `a / ε → 1 / 4`), the initial metric has the quadratic
expansion `dx² + (1 + a(x² - 2)) g_S + ζ` on `|x| ≤ l₀ + 1` in a quotient-aware chart `Φ₀`,
with `|ζ| ≤ Czeta ε^{3/2} e^{x²/8}` and `‖ζ‖_{C^20} ≤ C20`. -/
def HasStandingSlowInitialSlice
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    {quot : CylinderQuotient}
    (F : FlowTo g0 T) (t0 a ε Czeta C20 B₀ δratio : ℝ)
    (Φ₀ : CylQuotientChart M quot) : Prop :=
  t0 ∈ Set.Ico 0 T ∧ 0 < a ∧ a ≤ 1 / 10 ∧ 0 < ε ∧ ε < 1 ∧ 0 < Czeta ∧ 0 < C20 ∧
    0 ≤ B₀ ∧ 0 < δratio ∧ |a / ε - 1 / 4| ≤ δratio ∧
    let l0 : ℝ := B₀ + Real.sqrt (8 * Real.log (1 / ε))
    ∃ hrad : 0 < l0 + 1,
      {w : Cyl | |w.2| ≤ l0 + 1} ⊆ Φ₀.source ∧
      ∃ ζ : (z : Cyl) → TangentSpace CylModel z →L[ℝ] TangentSpace CylModel z →L[ℝ] ℝ,
        (∀ w : Cyl, |w.2| ≤ l0 + 1 → ∀ v₁ v₂ : TangentSpace CylModel w,
          pullbackCoeff (g := sliceRescaledMetric F t0 0) (Φ₀ : Cyl → M) w v₁ v₂ =
            slowModelCoeff a (l0 + 1) hrad w v₁ v₂ + ζ w v₁ v₂) ∧
        (∀ w : Cyl, |w.2| ≤ l0 + 1 →
          ‖ζ w‖ ≤ Czeta * ε ^ ((3 : ℝ) / 2) * Real.exp (w.2 ^ 2 / 8)) ∧
        coeffCkNorm 20 ζ {w : Cyl | |w.2| ≤ l0 + 1} ≤ ENNReal.ofReal C20

/-- Lemma `lem:slow-one-block` (manuscript lines 5385--5392, standing setup lines 5351--5382):
for any requested relative target accuracy `η > 0` (and standing constants), there exist an
initial block-unit `C^16` threshold `η₀ > 0`, smallness thresholds `ε₀ > 0`, `δratio > 0`, and a
late-time threshold `tstar < T` such that for any fixed-slice rescaled flow
`sliceRescaledMetric F t0` (`t0 ∈ [tstar, T)`), any non-vacuous `[0, 1)` reference family `gstar`
(`0 < a ≤ 1/10`, `|a / ε - 1/4| ≤ δratio`), any quotient `quot`, and any starting quotient chart
`Φ₀` meeting `InitialC16Threshold` in units `r = √(lam j)`, there exists a quotient comparison
family `Φ` on `[0, (1-q)λ_j]` whose pulled-back metric differs from `g_*(t_j + s)` by at most `η`
in its pointwise relative `C⁰` norm (`MetricRelC0CloseToReference`) on `|x| < R_j`, solving local
harmonic map heat flow, starting at `Φ₀`, and respecting `quot`. -/
def LemSlowOneBlockStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (_K : M → ℝ → M → ℝ → ℝ)
    (B₀ d qm qp η : ℝ),
    0 ≤ B₀ → 0 < d → 0 < qm → qm ≤ qp → qp < 1 → 0 < η →
    ∃ (η0 ε0 δratio tstar : ℝ), 0 < η0 ∧ 0 < ε0 ∧ 0 < δratio ∧ tstar < T ∧
      ∀ (t0 a ε q : ℝ) (nbl j : ℕ) (lam l R t : ℕ → ℝ)
        (gstar : ℝ → SmoothRiemannianMetric CylModel Cyl)
        (quot : CylinderQuotient) (Φ₀ : CylQuotientChart M quot),
        t0 ∈ Set.Ico 0 T → tstar ≤ t0 → 0 < ε → ε < ε0 → |a / ε - 1 / 4| ≤ δratio →
        IsSlowBlockSchedule a ε qm qp q B₀ d nbl lam l R t →
        j < nbl → 0 < R j → R j < l j →
        (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ (p : Cyl) (v w : TangentSpace CylModel p),
          (gstar s).inner p v w = slowReferenceCoeff a (1 - s) p v w) →
        InitialC16Threshold (sliceRescaledMetric F t0 (t j)) Φ₀ (gstar (t j))
          (lam j) (l j) η0 →
        ∃ Φ : ℝ → CylQuotientChart M quot,
          (∀ s : ℝ, s ∈ Set.Icc 0 ((1 - q) * lam j) →
            MetricRelC0CloseToReference
              (sliceRescaledMetric F t0 (t j + s))
              (Φ s) (gstar (t j + s))
              {w : Cyl | |w.2| < R j} η) ∧
          IsQuotientHarmonicMapHeatFlowOn
            (fun s : ℝ => sliceRescaledMetric F t0 (t j + s))
            (fun s : ℝ => gstar (t j + s))
            Φ (Set.Icc 0 ((1 - q) * lam j)) {w : Cyl | |w.2| < R j} ∧
          (∀ z : Cyl, |z.2| < R j → Φ 0 z = Φ₀ z)

/-- The prefix-quantified accumulated error estimate (`paper/generic-type-i.tex`, lines
5507--5516) with fixed exponent `σ > 0` and constants `(C, η, ε0, δratio, tstar)`:
for ANY stopping block `k` with `1 ≤ k ≤ nbl`, assuming only that successive one-block
comparisons `Φ 1, …, Φ k` have been constructed through `t k` (glued on `1 ≤ j < k`, solving
local harmonic map heat flow and meeting the one-block relative `C⁰` threshold `η` on
`1 ≤ j ≤ k`), the accumulated relative `C⁰` error on block `k` over
`|x| ≤ l k + C₁ √(lam (k - 1))` is at most `C * ε ^ (σ / p)`.
Quantifying `k` before `Φ` makes this directly usable at the first restart `k = 1 < nbl`
without assuming later blocks already exist, and sharing this predicate ties the restart
exponent `σ` in `LemSlowRestartStatement` directly to `LemSlowAccumulatedStatement`. -/
def HasSlowAccumulatedEstimate
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    (F : FlowTo g0 T) (Czeta C20 B₀ d qm qp p C₁ σ C η ε0 δratio tstar : ℝ) : Prop :=
  0 < σ ∧ σ / p < 1 ∧ 0 < C ∧ 0 < η ∧ 0 < ε0 ∧ 0 < δratio ∧ tstar < T ∧
    ∀ (t0 a ε q : ℝ) (nbl : ℕ) (lam l R t : ℕ → ℝ)
      (gstar : ℝ → SmoothRiemannianMetric CylModel Cyl)
      (quot : CylinderQuotient)
      (Φ₀ : CylQuotientChart M quot),
      tstar ≤ t0 → 0 < ε → ε < ε0 →
      HasStandingSlowInitialSlice F t0 a ε Czeta C20 B₀ δratio Φ₀ →
      IsSlowBlockSchedule a ε qm qp q B₀ d nbl lam l R t →
      (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ (p_cyl : Cyl) (v w : TangentSpace CylModel p_cyl),
        (gstar s).inner p_cyl v w = slowReferenceCoeff a (1 - s) p_cyl v w) →
      ∀ (k : ℕ), 1 ≤ k → k ≤ nbl →
        ∀ (Φ : ℕ → ℝ → CylQuotientChart M quot),
          (∀ z : Cyl, |z.2| < R 0 → Φ 1 (t 0) z = Φ₀ z) →
          (∀ j : ℕ, 1 ≤ j → j < k → ∀ z : Cyl, |z.2| < R j →
            Φ (j + 1) (t j) z = Φ j (t j) z) →
          (∀ j : ℕ, 1 ≤ j → j ≤ k →
            IsQuotientHarmonicMapHeatFlowOn
              (fun s : ℝ => sliceRescaledMetric F t0 s) gstar
              (Φ j) (Set.Icc (t (j - 1)) (t j)) {w : Cyl | |w.2| < R (j - 1)}) →
          (∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ t' : ℝ, t' ∈ Set.Icc (t (j - 1)) (t j) →
            MetricRelC0CloseToReference (sliceRescaledMetric F t0 t')
              (Φ j t') (gstar t')
              {w : Cyl | |w.2| < R (j - 1)} η) →
          ∀ t' : ℝ, t' ∈ Set.Icc (t (k - 1)) (t k) →
            MetricRelC0CloseToReference
              (sliceRescaledMetric F t0 t')
              (Φ k t') (gstar t')
              {w : Cyl | |w.2| ≤ l k + C₁ * Real.sqrt (lam (k - 1))}
              (C * ε ^ (σ / p))

/-- Lemma `lem:slow-accumulated` (manuscript lines 5507--5515, standing slice & block setup at
lines 5351--5382): existence of `σ > 0`, `C > 0`, and standing thresholds `(η, ε0, δratio, tstar)`
satisfying `HasSlowAccumulatedEstimate`. -/
def LemSlowAccumulatedStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (_K : M → ℝ → M → ℝ → ℝ)
    (Czeta C20 B₀ d qm qp p C₁ : ℝ),
    0 < Czeta → 0 < C20 → 0 ≤ B₀ → 0 < d → 0 < qm → qm ≤ qp → qp < 1 → 0 < p →
    ∃ (σ C η ε0 δratio tstar : ℝ),
      HasSlowAccumulatedEstimate F Czeta C20 B₀ d qm qp p C₁ σ C η ε0 δratio tstar

/-- The stand-alone theorem of lines 5660--5691 (full inductive geometric Riemannian form used at
line 5703): interior bounds from a finite sequence of energy inequalities on a parabolic time
block `[0, h]` of length `h ∈ [h0, h1]` and nested precompact open regions
`Ω 1 ⊇ Ω 2 ⊇ ... ⊇ Ω n` in a smooth 3-manifold `N` with time-dependent Riemannian metric `g(t)`.
At step `i`, the PDE and gradient constants `C i M` are permitted to depend on the preceding
energy bounds `M 1, ..., M (i - 1)` and are required only on delayed spacetime regions
`[a, h] × U` where those preceding bounds hold.  The final bound `Cfin` depends only on
`(h0, h1, n, c, C, Ccut, B)`. -/
def Sec09FiniteEnergyInteriorBoundsStatement : Prop :=
  ∀ (h0 h1 : ℝ), 0 < h0 → h0 ≤ h1 →
    ∀ (n : ℕ) (c : ℝ) (C : ℕ → (ℕ → ℝ) → ℝ) (Ccut : ℕ → ℝ) (B : ℝ),
      0 < c →
      (∀ i M, 1 ≤ i → i ≤ n → (∀ k, 1 ≤ k → k < i → 0 ≤ M k) → 0 ≤ C i M) →
      (∀ i, 1 ≤ i → i < n → 0 ≤ Ccut i) →
      ∃ Cfin : ℝ, 0 < Cfin ∧
        ∀ (N : Type u) [TopologicalSpace N]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
          [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ N] [T2Space N]
          (g : ℝ → SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) N)
          (h : ℝ), h0 ≤ h → h ≤ h1 →
          ∀ (E : ℕ → ℝ → N → ℝ) (Ω : ℕ → Set N),
            (∀ i, 1 ≤ i → i ≤ n → IsOpen (Ω i) ∧ IsCompact (closure (Ω i))) →
            (∀ i, 1 ≤ i → i < n → Ω (i + 1) ⊆ Ω i) →
            (∀ i t x, 1 ≤ i → i ≤ n + 1 → 0 ≤ E i t x) →
            (∀ i, 1 ≤ i → i ≤ n →
              ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) 𝓘(ℝ, ℝ) ∞
                (fun p : ℝ × N => E i p.1 p.2)) →
            (∀ t x, t ∈ Set.Icc 0 h → x ∈ Ω 1 → E 1 t x ≤ B) →
            (∀ (i : ℕ) (a : ℝ) (U : Set N) (M : ℕ → ℝ),
              1 ≤ i → i ≤ n → 0 ≤ a → a ≤ h → U ⊆ Ω 1 →
              (∀ k, 1 ≤ k → k < i → 0 ≤ M k) →
              (∀ k, 1 ≤ k → k < i → ∀ t x, t ∈ Set.Icc a h → x ∈ U → E k t x ≤ M k) →
              ∀ t x, t ∈ Set.Icc a h → x ∈ U →
                deriv (fun s : ℝ => E i s x) t -
                  Operator.laplacian (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                    (Connection.leviCivitaConnection
                      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g t)) (g t) (E i t) x ≤
                  -c * E (i + 1) t x + C i M * (1 + E i t x)) →
            (∀ (i : ℕ) (a : ℝ) (U : Set N) (M : ℕ → ℝ),
              1 ≤ i → i ≤ n → 0 ≤ a → a ≤ h → U ⊆ Ω 1 →
              (∀ k, 1 ≤ k → k < i → 0 ≤ M k) →
              (∀ k, 1 ≤ k → k < i → ∀ t x, t ∈ Set.Icc a h → x ∈ U → E k t x ≤ M k) →
              ∀ t x, t ∈ Set.Icc a h → x ∈ U →
                Real.sqrt ((g t).inner x
                  (Operator.gradientFun (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g t) (E i t) x)
                  (Operator.gradientFun (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g t) (E i t) x)) ≤
                  C i M * Real.sqrt (E i t x * E (i + 1) t x)) →
            (∀ i : ℕ, 1 ≤ i → i < n →
              ∃ ψ : ℝ → N → ℝ,
                ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) 𝓘(ℝ, ℝ) ∞
                  (fun p : ℝ × N => ψ p.1 p.2) ∧
                (∀ t x, t ∈ Set.Icc 0 h → 0 ≤ ψ t x ∧ ψ t x ≤ 1) ∧
                (∀ t x, t ∈ Set.Icc 0 h → x ∈ Ω (i + 1) → ψ t x = 1) ∧
                (∀ t x, t ∈ Set.Icc 0 h → x ∉ Ω i → ψ t x = 0) ∧
                (∀ t x, t ∈ Set.Icc 0 h →
                  (g t).inner x
                    (Operator.gradientFun (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g t) (ψ t) x)
                    (Operator.gradientFun (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g t) (ψ t) x) ≤
                    Ccut i * ψ t x) ∧
                (∀ t x, t ∈ Set.Icc 0 h →
                  |deriv (fun s : ℝ => ψ s x) t -
                    Operator.laplacian (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                      (Connection.leviCivitaConnection
                        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g t)) (g t) (ψ t) x| ≤
                    Ccut i)) →
            ∀ i : ℕ, 1 ≤ i → i ≤ n →
              ∀ t x, t ∈ Set.Icc (h / 2) h → x ∈ Ω n → E i t x ≤ Cfin

/-- Fixed-constant geometric special case of `Sec09FiniteEnergyInteriorBoundsStatement` on a
smooth 3-manifold `(N, g(t))`. -/
def Sec09FiniteEnergyInteriorBoundsFixedCStatement : Prop :=
  ∀ (h0 h1 : ℝ), 0 < h0 → h0 ≤ h1 →
    ∀ (n : ℕ) (c : ℝ) (C : ℕ → ℝ) (B : ℝ),
      0 < c → (∀ i, 1 ≤ i → i ≤ n → 0 ≤ C i) →
      ∃ Cfin : ℝ, 0 < Cfin ∧
        ∀ (N : Type u) [TopologicalSpace N]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
          [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ N] [T2Space N]
          (g : ℝ → SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) N)
          (h : ℝ), h0 ≤ h → h ≤ h1 →
          ∀ (E : ℕ → ℝ → N → ℝ) (Ω : ℕ → Set N),
            (∀ i, 1 ≤ i → i ≤ n → IsOpen (Ω i) ∧ IsCompact (closure (Ω i))) →
            (∀ i, 1 ≤ i → i < n → Ω (i + 1) ⊆ Ω i) →
            (∀ i t x, 1 ≤ i → i ≤ n + 1 → 0 ≤ E i t x) →
            (∀ i, 1 ≤ i → i ≤ n →
              ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) 𝓘(ℝ, ℝ) ∞
                (fun p : ℝ × N => E i p.1 p.2)) →
            (∀ t x, t ∈ Set.Icc 0 h → x ∈ Ω 1 → E 1 t x ≤ B) →
            (∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ t x, t ∈ Set.Icc 0 h →
              x ∈ Ω (max 1 (i - 1)) →
              deriv (fun s : ℝ => E i s x) t -
                Operator.laplacian (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                  (Connection.leviCivitaConnection
                    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g t)) (g t) (E i t) x ≤
                -c * E (i + 1) t x + C i * (1 + E i t x)) →
            (∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ t x, t ∈ Set.Icc 0 h → x ∈ Ω (max 1 (i - 1)) →
              Real.sqrt ((g t).inner x
                (Operator.gradientFun (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g t) (E i t) x)
                (Operator.gradientFun (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g t) (E i t) x)) ≤
                C i * Real.sqrt (E i t x * E (i + 1) t x)) →
            (∀ i : ℕ, 1 ≤ i → i < n →
              ∃ ψ : ℝ → N → ℝ,
                ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) 𝓘(ℝ, ℝ) ∞
                  (fun p : ℝ × N => ψ p.1 p.2) ∧
                (∀ t x, t ∈ Set.Icc 0 h → 0 ≤ ψ t x ∧ ψ t x ≤ 1) ∧
                (∀ t x, t ∈ Set.Icc 0 h → x ∈ Ω (i + 1) → ψ t x = 1) ∧
                (∀ t x, t ∈ Set.Icc 0 h → x ∉ Ω i → ψ t x = 0) ∧
                (∀ t x, t ∈ Set.Icc 0 h →
                  (g t).inner x
                    (Operator.gradientFun (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g t) (ψ t) x)
                    (Operator.gradientFun (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g t) (ψ t) x) ≤
                    C i * ψ t x) ∧
                (∀ t x, t ∈ Set.Icc 0 h →
                  |deriv (fun s : ℝ => ψ s x) t -
                    Operator.laplacian (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                      (Connection.leviCivitaConnection
                        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g t)) (g t) (ψ t) x| ≤ C i)) →
            ∀ i : ℕ, 1 ≤ i → i ≤ n →
              ∀ t x, t ∈ Set.Icc (h / 2) h → x ∈ Ω n → E i t x ≤ Cfin

/-- Euclidean special case of `Sec09FiniteEnergyInteriorBoundsStatement` on `ℝ³` with the flat
Laplacian. -/
def Sec09FiniteEnergyInteriorBoundsEuclideanStatement : Prop :=
  ∀ (h0 h1 : ℝ), 0 < h0 → h0 ≤ h1 →
    ∀ (n : ℕ) (c : ℝ) (C : ℕ → ℝ) (B : ℝ),
      0 < c → (∀ i, 1 ≤ i → i ≤ n → 0 ≤ C i) →
      ∃ Cfin : ℝ, 0 < Cfin ∧
        ∀ (h : ℝ), h0 ≤ h → h ≤ h1 →
          ∀ (E : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
            (Ω : ℕ → Set (EuclideanSpace ℝ (Fin 3))),
            (∀ i, 1 ≤ i → i ≤ n → IsOpen (Ω i) ∧ Bornology.IsBounded (Ω i)) →
            (∀ i, 1 ≤ i → i < n → Ω (i + 1) ⊆ Ω i) →
            (∀ i t x, 1 ≤ i → i ≤ n + 1 → 0 ≤ E i t x) →
            (∀ i t x, 1 ≤ i → i ≤ n → ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
              E i p.1 p.2) (t, x)) →
            (∀ t x, t ∈ Set.Icc 0 h → x ∈ Ω 1 → E 1 t x ≤ B) →
            (∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ t x, t ∈ Set.Icc 0 h →
              x ∈ Ω (max 1 (i - 1)) →
              deriv (fun s : ℝ => E i s x) t -
                (∑ j : Fin 3, iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) =>
                  E i t y) x ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]) ≤
                -c * E (i + 1) t x + C i * (1 + E i t x)) →
            (∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ t x, t ∈ Set.Icc 0 h → x ∈ Ω (max 1 (i - 1)) →
              ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => E i t y) x‖ ≤
                C i * Real.sqrt (E i t x * E (i + 1) t x)) →
            (∀ i : ℕ, 1 ≤ i → i < n →
              ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
                ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ψ p.1 p.2) ∧
                (∀ t x, t ∈ Set.Icc 0 h → 0 ≤ ψ t x ∧ ψ t x ≤ 1) ∧
                (∀ t x, t ∈ Set.Icc 0 h → x ∈ Ω (i + 1) → ψ t x = 1) ∧
                (∀ t x, t ∈ Set.Icc 0 h → x ∉ Ω i → ψ t x = 0) ∧
                (∀ t x, t ∈ Set.Icc 0 h →
                  ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => ψ t y) x‖ ^ 2 ≤
                    C i * ψ t x) ∧
                (∀ t x, t ∈ Set.Icc 0 h →
                  |deriv (fun s : ℝ => ψ s x) t -
                    (∑ j : Fin 3,
                      iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) => ψ t y) x
                        ![EuclideanSpace.single j 1, EuclideanSpace.single j 1])| ≤ C i)) →
            ∀ i : ℕ, 1 ≤ i → i ≤ n →
              ∀ t x, t ∈ Set.Icc (h / 2) h → x ∈ Ω n → E i t x ≤ Cfin

/-- Lemma `lem:slow-restart` (manuscript lines 5693--5698, standing slice & block setup at lines
5351--5382): for any exponent `σ > 0` supplied by `HasSlowAccumulatedEstimate` (from
`lem:slow-accumulated`, NOT an arbitrary `σ > 0`) with `σ / p < 1`, and for every `m : ℕ`, there
exist fixed constants `Cm > 0` and standing thresholds `(εm, δm, tstar)` (independent of `ε`,
`nbl`, and `j`) such that for every standing initial slice of `sliceRescaledMetric F t0` with
`tstar ≤ t0 < T`, `0 < ε < εm`, `|a/ε - 1/4| ≤ δm`, and every `[0, 1)` reference family `gstar`,
all `nbl` successive quotient comparison maps `Φ 1, …, Φ nbl` exist (glued via
`Φ 1 (t 0) = Φ₀` and `Φ (j + 1) (t j) = Φ j (t j)` on `{|w.2| < l j}`, solving local harmonic
map heat flow on each block), and at every restart time `t j` (`1 ≤ j ≤ nbl`), the comparison has
relative `C^m` error at most `Cm * ε ^ (σ / p)` on `{|w.2| ≤ l j}` in the next block's units
`r = √(lam j)` (`MetricBlockCkCloseToReference`). -/
def LemSlowRestartStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (_z : TerminalKernel F.S K)
    (Czeta C20 B₀ d qm qp p C₁ η0 : ℝ)
    (σ C_acc η_acc ε0_acc δ_acc tstar_acc : ℝ),
    0 < Czeta → 0 < C20 → 0 ≤ B₀ → 0 < d → 0 < qm → qm ≤ qp → qp < 1 →
    0 < p → 0 < C₁ → 0 < η0 → σ / p < 1 →
    HasSlowAccumulatedEstimate F Czeta C20 B₀ d qm qp p C₁
      σ C_acc η_acc ε0_acc δ_acc tstar_acc →
    ∀ m : ℕ, ∃ (Cm εm δm tstar : ℝ), 0 < Cm ∧ 0 < εm ∧ 0 < δm ∧ tstar < T ∧
      ∀ (t0 ε a q : ℝ) (nbl : ℕ) (lam l R t : ℕ → ℝ)
        (gstar : ℝ → SmoothRiemannianMetric CylModel Cyl)
        (quot : CylinderQuotient)
        (Φ₀ : CylQuotientChart M quot),
        tstar ≤ t0 → 0 < ε → ε < εm →
        HasStandingSlowInitialSlice F t0 a ε Czeta C20 B₀ δm Φ₀ →
        IsSlowBlockSchedule a ε qm qp q B₀ d nbl lam l R t →
        (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ (p_cyl : Cyl) (v w : TangentSpace CylModel p_cyl),
          (gstar s).inner p_cyl v w = slowReferenceCoeff a (1 - s) p_cyl v w) →
        InitialC16Threshold (sliceRescaledMetric F t0 (t 0)) Φ₀ (gstar (t 0))
          (lam 0) (l 0) η0 →
        ∃ Φ : ℕ → ℝ → CylQuotientChart M quot,
          (∀ z : Cyl, |z.2| < R 0 → Φ 1 (t 0) z = Φ₀ z) ∧
          (∀ j : ℕ, 1 ≤ j → j < nbl → ∀ z : Cyl, |z.2| < R j →
            Φ (j + 1) (t j) z = Φ j (t j) z) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ nbl →
            IsQuotientHarmonicMapHeatFlowOn
              (fun s : ℝ => sliceRescaledMetric F t0 s) gstar
              (Φ j) (Set.Icc (t (j - 1)) (t j)) {w : Cyl | |w.2| < R (j - 1)}) ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ nbl →
            MetricBlockCkCloseToReference
              (sliceRescaledMetric F t0 (t j))
              (Φ j (t j)) (gstar (t j)) (Real.sqrt (lam j)) m
              {w : Cyl | |w.2| ≤ l j} (Cm * ε ^ (σ / p))

/-- Lemma `lem:slow-cover-canonical` (`paper/generic-type-i.tex`, lines 5904--5917): canonical
neighborhoods or a domain with vanishing second homology in any connected orientable covering
`U → V` of a connected open subset `V ⊆ M` (allowing proper open subsets `V ⊊ M`, coverings of
any degree including infinite-sheeted, and immortal flows via `ℝ≥0∞` regular-time comparison).
The constants `δ0`, `Qδ`, `Aδ`, `Cδ` are chosen uniformly BEFORE the covering `(U, covMap, V, gU)`,
and in alternative (2) the zero-second-homology domain `W` itself is relatively compact inside
`B_U(p, Cδ / √Q)`. -/
def LemSlowCoverCanonicalStatement : Prop :=
  ∀ (𝒦 : Set (Met (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M)),
    IsCompact 𝒦 →
    ∀ a H : ℝ, 0 < a → a < H →
      ∃ δ0 : ℝ, 0 < δ0 ∧
        ∀ δ : ℝ, 0 < δ → δ < δ0 →
          ∃ Qδ Aδ Cδ : ℝ, 0 ≤ Qδ ∧ Cδ + 1 ≤ Aδ ∧
            ∀ (U : Type u) [TopologicalSpace U]
              [ChartedSpace (EuclideanSpace ℝ (Fin 3)) U]
              [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ U]
              [ConnectedSpace U] [T2Space U] [T3Space U] [SigmaCompactSpace U]
              (_horientU : Nonempty
                (DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection U))
              (V : Set M) (_hVopen : IsOpen V) (_hVconn : IsConnected V)
              (covMap : U → M) (_hcovMap : IsCoveringMapOn covMap V)
              (_hcovMapc : Continuous covMap)
              (_hVrange : Set.range covMap = V)
              (gU : Met (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M → ℝ →
                SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) U),
              (∀ (g0 : Met (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M), g0 ∈ 𝒦 →
                ∀ (t : ℝ) (p : U) (v w : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p),
                  (gU g0 t).inner p v w =
                    (maximalFlowMetric g0.toMetric t).inner (covMap p)
                      (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                        (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) covMap p v)
                      (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                        (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) covMap p w)) →
              ∀ (g0 : Met (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M), g0 ∈ 𝒦 →
                ∀ (p : U) (t : ℝ), t ∈ Set.Icc a H →
                  ENNReal.ofReal t < maximalTime g0.toMetric →
                    letI : MetricSpace U := inducedMetricSpace (gU g0 t)
                    let Q : ℝ := metricScalarAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                      (M := U) (gU g0 t) p
                    Qδ ≤ Q →
                    ENNReal.ofReal (Aδ / Real.sqrt Q) <
                      properEscapeDistance (gU g0 t) p →
                    (∃ D : Set U, IsOpen D ∧ IsCompact (closure D) ∧
                      D ⊆ Metric.ball p (Cδ / Real.sqrt Q) ∧
                      Metric.ball p (50 / Real.sqrt Q) ⊆ D ∧
                      IsSpatialDeltaNeckMetric (gU g0 t) p δ (1 / Real.sqrt Q)) ∨
                    (∃ W : Set U, IsOpen W ∧ IsCompact (closure W) ∧
                      W ⊆ Metric.ball p (Cδ / Real.sqrt Q) ∧
                      Metric.ball p (50 / Real.sqrt Q) ⊆ W ∧
                      ZeroSecondHomology W)

/-- The stand-alone homology test of `paper/generic-type-i.tex`, lines 6013--6028, with constants
`Qstar`, `Lstar` chosen uniformly BEFORE the connected orientable covering `U → V` (allowing
proper open subsets `V ⊊ M`, arbitrary/infinite-sheeted coverings, and immortal flows via `ℝ≥0∞`
regular-time comparison). -/
def Sec09HomologyCylindricalLimitStatement : Prop :=
  ∀ (𝒦 : Set (Met (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M)),
    IsCompact 𝒦 →
    ∀ a H : ℝ, 0 < a → a < H →
      ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ < δ0 →
        ∀ ξ : ℝ, 0 < ξ → ξ < 1 →
          ∀ A : ℝ, Real.pi * Real.sqrt 2 + 2 < A →
            ∃ Qstar Lstar : ℝ, 0 ≤ Qstar ∧ 0 ≤ Lstar ∧
              ∀ (U : Type u) [TopologicalSpace U]
                [ChartedSpace (EuclideanSpace ℝ (Fin 3)) U]
                [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ U]
                [ConnectedSpace U] [T2Space U] [T3Space U] [SigmaCompactSpace U]
                (_horientU : Nonempty
                  (DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection U))
                (V : Set M) (_hVopen : IsOpen V) (_hVconn : IsConnected V)
                (covMap : U → M) (_hcovMap : IsCoveringMapOn covMap V)
                (_hcovMapc : Continuous covMap)
                (_hVrange : Set.range covMap = V)
                (gU : Met (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M → ℝ →
                  SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) U),
                (∀ (g0 : Met (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M), g0 ∈ 𝒦 →
                  ∀ (t : ℝ) (p : U) (v w : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p),
                    (gU g0 t).inner p v w =
                      (maximalFlowMetric g0.toMetric t).inner (covMap p)
                        (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                          (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) covMap p v)
                        (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                          (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) covMap p w)) →
                ∀ (g0 : Met (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M), g0 ∈ 𝒦 →
                  ∀ (C : Set (ℝ × U)), IsConnected C →
                    (∀ q ∈ C, q.1 ∈ Set.Icc a H ∧
                      ENNReal.ofReal q.1 < maximalTime g0.toMetric ∧
                      Qstar < metricScalarAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                        (M := U) (gU g0 q.1) q.2 ∧
                      ENNReal.ofReal Lstar <
                        ENNReal.ofReal (Real.sqrt
                          (metricScalarAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                            (M := U) (gU g0 q.1) q.2)) *
                          properEscapeDistance (gU g0 q.1) q.2) →
                    (∀ q ∈ C,
                      ENNReal.ofReal A <
                        ENNReal.ofReal (Real.sqrt
                          (metricScalarAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                            (M := U) (gU g0 q.1) q.2)) *
                          secondHomologyRadius (gU g0 q.1) q.2) ∨
                    (∀ q ∈ C,
                      IsSpatialDeltaNeckMetric (gU g0 q.1)
                        q.2 δ (1 / Real.sqrt (metricScalarAt
                          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                          (M := U) (gU g0 q.1) q.2)) ∧
                      secondHomologyRadius (gU g0 q.1) q.2 ≠ ⊤ ∧
                      |Real.sqrt (metricScalarAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                          (M := U) (gU g0 q.1) q.2) *
                        (secondHomologyRadius (gU g0 q.1) q.2).toReal -
                          Real.pi * Real.sqrt 2| < ξ)

/-- Lemma `lem:slow-neck-region` (manuscript lines 6135--6140): the material region between
the two collars, with the neck property and the worldline curvature bound, in the fixed
terminal comparison chart. -/
def LemSlowNeckRegionStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
    (B δ t_end a R : ℝ) (hR : 0 < R)
    (C : CylindricalChart (M := M) (normalizedMetricAt F t_end) a R hR)
    (N : Set Cyl) (N_M : Set M),
    0 < B → 0 < δ → 0 ≤ t_end → t_end < T → 8 * B ≤ R →
    HasCylindricalTangentOfKind F K z C.quotient →
    N = {p : Cyl | |p.2| ≤ 4 * B} →
    N_M = C.chart '' N →
    {p : Cyl | |p.2| < 8 * B} ⊆ C.chart.source →
    (∀ p : Cyl, |p.2| ≤ 4 * B →
      C.chart (C.quotient.act p) = C.chart p) →
    ∃ Cbound : ℝ, ∀ p : Cyl, p ∈ N →
      ∀ t : ℝ, t ∈ Set.Icc t_end T → t < T →
        IsSpatialDeltaNeck F t (C.chart p) δ (Real.sqrt (T - t)) ∧
          (T - t) * flowCurvatureNorm F t (C.chart p) ≤ Cbound

/-- Lemma `lem:slow-localize` (manuscript lines 6310--6320): the projection of a material
collar region contains every regular point of a neighbourhood of the terminal kernel, and
every regular pole outside the projection is uniformly separated in `W_1` on every earlier
slice. -/
def LemSlowLocalizeStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
    (hK : IsClosedRicciFlowHeatKernel (S := F.S) (K := K)) →
    ∀ (t_end : ℝ) (D : SlowCollarData F K z t_end), t_end < T →
      (∃ O : Set (SpacetimeWithTerminalKernels F.S K), IsOpen O ∧ Sum.inr z ∈ O ∧
        ∀ (p : M) (t : ℝ) (_ht_end : t_end < t) (ht : t ∈ Set.Ico 0 T),
          Sum.inl (p, ⟨t, ht⟩) ∈ O → p ∈ D.N_M) ∧
      ∃ c : ℝ, 0 < c ∧
        ∀ (p : M) (t : ℝ) (ht_end : t_end < t) (htT : t < T) (ht0 : 0 ≤ t),
          p ∉ D.N_M →
          ∀ (v : ℝ) (hv0 : 0 ≤ v) (hvt : v < t),
            letI : MetricSpace M := inducedMetricSpace
              (normalizedMetric F v (by linarith))
            ENNReal.ofReal (c * D.B) ≤
              wassersteinOne
                (regularKernelProb (F := F) (K := K) hK p t v
                  ⟨le_of_lt (lt_of_le_of_lt hv0 hvt), by linarith⟩
                  ⟨hv0, by linarith⟩ (le_of_lt hvt))
                (z.measureVal v)

/-- Corollary `cor:slow-sharp-limsup` (manuscript lines 6466--6473): the sharp limits superior
`(T-t)R → 1` and `(T-t)|Rm| → 1` through regular points. -/
def CorSlowSharpLimsupStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
    T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    HasCylindricalTangent F K z → IsSlowBranch (F := F) (K := K) z →
    Filter.limsup (terminalScalarProduct F K) (𝓝[≠] (Sum.inr z)) = 1 ∧
      Filter.limsup (terminalCurvatureProduct F K) (𝓝[≠] (Sum.inr z)) = 1

/-- Proposition `prop:one-slice-type-i` (manuscript lines 6538--6556): the Type I neighbourhood
from individual time slices, the rapid-decay alternative, and the entropy-drop version. -/
def PropOneSliceTypeIStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
    T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    HasCylindricalTangent F K z →
    ((∃ δ : ℝ, 0 < δ ∧ ∀ S : ℝ, ∃ s : ℝ, S ≤ s ∧ 0 < s ∧
        solitonDefect (S := F.S) (K := K) z s ≤
          (entropyDeficit (S := F.S) (K := K) z s) ^ (1 + δ)) →
      IsTypeINeighborhood F K z ∧
        (¬ IsTypeINeighborhood F K z → RapidEntropyDecay (F := F) (K := K) z)) ∧
    ((∃ δ : ℝ, 0 < δ ∧ ∀ S : ℝ, ∃ s : ℝ, S ≤ s ∧ 0 < s ∧
        entropyDeficit (S := F.S) (K := K) z (s - 2 * Real.log 2) -
          entropyDeficit (S := F.S) (K := K) z (s + 2 * Real.log 2) ≤
            (entropyDeficit (S := F.S) (K := K) z s) ^ (1 + δ)) →
      IsTypeINeighborhood F K z)

/-- Lemma `lem:kernel-pointwise-defect` (manuscript lines 6772--6788): the pointwise estimate
for the soliton defect above scalar curvature `1/2` and below `2`. -/
def LemKernelPointwiseDefectStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
    T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    HasCylindricalTangent F K z →
    ∀ (j : ℕ) (β η : ℝ), 0 < β → β < 1 / 2 → 0 < η →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop, ∀ p : M,
        1 / 2 ≤ Real.exp (-s) * flowScalar F (T - Real.exp (-s)) p →
        Real.exp (-s) * flowScalar F (T - Real.exp (-s)) p ≤ 2 →
          phiJetNorm z s p j ≤
            ENNReal.ofReal (C * (solitonDefect (S := F.S) (K := K) z s) ^ β *
              Real.exp ((1 / 2 + η) *
                terminalKernelPotential (S := F.S) (K := K) z (T - Real.exp (-s)) p))


/-- Lemma `lem:survivor-interval-chart` (manuscript lines 6865--6887): a chart near the end of
an interval of small total dissipation, carrying the quotient kind `quot` of `z`. -/
def LemSurvivorIntervalChartStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
    (quot : CylinderQuotient),
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
    T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    HasCylindricalTangentOfKind F K z quot →
    ∃ Cstar : ℝ, 0 < Cstar ∧
      ∀ (d : ℝ) (k : ℕ) (A : ℝ), 0 < d → d ≤ 1 / 10 → ∀ (hA : 0 < A),
        ∀ (Y v : ℕ → ℝ), Tendsto Y atTop atTop →
          Tendsto (fun i : ℕ => v i - Cstar * Real.log (2 + Y i)) atTop atTop →
          (∀ᶠ i : ℕ in atTop,
            ∫ s in (v i - Cstar * Real.log (2 + Y i))..(v i),
              solitonDefect (S := F.S) (K := K) z s ≤ Real.exp (-(1 + d) * Y i)) →
          ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
            ∃ si : ℝ, si ∈ Set.Icc (v i - 1) (v i) ∧
              solitonDefect (S := F.S) (K := K) z si ≤ Real.exp (-(1 + d) * Y i) ∧
              ∃ (chart : CylQuotientChart M quot),
                (∀ p : Cyl, p.2 ^ 2 ≤ (Real.sqrt ((4 + 2 * d) * Y i) + A) ^ 2 →
                  p ∈ chart.source) ∧
                (∀ p : Cyl, p.2 ^ 2 ≤ (Real.sqrt ((4 + 2 * d) * Y i) + A) ^ 2 →
                  chart (quot.act p) = chart p) ∧
                coeffCkNorm k
                  (fun w : Cyl => pullbackCoeff
                    (g := normalizedMetric F (T - Real.exp (-si))
                      (by linarith [Real.exp_pos (-si)])) (chart : Cyl → M) w -
                    slowModelCoeff 0 (Real.sqrt ((4 + 2 * d) * Y i) + A)
                      (by linarith [Real.sqrt_nonneg ((4 + 2 * d) * Y i), hA]) w)
                  {w : Cyl |
                    w.2 ^ 2 ≤ (Real.sqrt ((4 + 2 * d) * Y i) + A) ^ 2} ≤
                  ENNReal.ofReal (Real.exp (-c * Y i)) ∧
                ckNormOnChart k
                  (fun u : CylinderModelSpace =>
                    terminalKernelPotential (S := F.S) (K := K) z
                      (T - Real.exp (-si)) (chart ((extChartAt CylModel
                        (Classical.arbitrary Cyl)).symm u)) -
                      (((extChartAt CylModel (Classical.arbitrary Cyl)).symm u).2) ^ 2 / 4)
                  {u : CylinderModelSpace |
                    u.2 ^ 2 ≤ (Real.sqrt ((4 + 2 * d) * Y i) + A) ^ 2} ≤
                  ENNReal.ofReal (Real.exp (-c * Y i))

/-- Theorem of lines 7237--7259: persistence of the material collars under perturbation. -/
def Sec09CollarPersistenceStatement : Prop :=
  ∀ (g : Met (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g.toMetric T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g.toMetric < ⊤ →
    T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g.toMetric).toReal →
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    Nonempty (SlowCollarFamily F K z) →
    ∀ η : ℝ, 0 < η → η < 1 / 4 →
      ∀ ε : ℝ, 0 < ε →
        ∃ u : ℝ, 0 < u ∧ T - ε < u ∧ u < T ∧
          ∃ D : SlowCollarData F K z u,
            ∃ O : Set (Met (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M),
              IsOpen O ∧ g ∈ O ∧
              (∫ x, D.xi x ∂(z.measureVal u : Measure M)) > 7 / 8 ∧
              ∀ (gtilde : Met (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M), gtilde ∈ O →
                ∀ (Ttilde : ℝ) (Ftilde : FlowTo gtilde.toMetric Ttilde)
                  (Ktilde : M → ℝ → M → ℝ → ℝ),
                  maximalTime gtilde.toMetric < ⊤ →
                  Ttilde = (maximalTime gtilde.toMetric).toReal →
                  IsClosedRicciFlowHeatKernel (S := Ftilde.S) (K := Ktilde) →
                    u < Ttilde ∧ Ttilde ≤ u + (1 + η) * (T - u) ∧
                    (∀ p : M, p ∈ D.N_M →
                      ∀ t : ℝ, t ∈ Set.Icc u Ttilde → t < Ttilde →
                        (Ttilde - t) * flowCurvatureNorm Ftilde t p ≤ (1 + η) / (1 - η)) ∧
                    (∀ (p : M) (t : ℝ), u < t → t < Ttilde →
                      (∫ x, D.xi x ∂conjHeatKernelMeasure
                        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) Ftilde.S Ktilde p t u) > 1 / 2 →
                      p ∈ D.N_M) ∧
              ContinuousAt
                (fun h : Met (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M =>
                  (maximalTime h.toMetric).toReal) g

/-- Lemma `polynomial-material-comparison` (manuscript lines 7753--7761): material comparison
over a fixed logarithmic duration. -/
def Sec09MaterialComparisonLogDurationStatement : Prop :=
  ∀ H₀ : ℝ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (r ξ : ℝ), 0 < ξ → 0 < r →
      ∀ g : ℝ → SmoothRiemannianMetric CylModel Cyl,
        IsRicciFlowFamily g →
        coeffCkNorm 6
          (fun w : Cyl => (g 0).toSymmTensor02Field.toBilinear w -
            slowReferenceCoeff 0 1 w)
          {w : Cyl | |w.2| ≤ r} ≤
          ENNReal.ofReal ξ →
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 - Real.exp (-H₀) →
          coeffCkNorm 2
            (fun w : Cyl => (g t).toSymmTensor02Field.toBilinear w -
              slowReferenceCoeff 0 (1 - t) w)
            {w : Cyl | |w.2| ≤ r / 2} ≤
            ENNReal.ofReal (C * (ξ + Real.exp (-c * r ^ 2)))

/-- Lemma `heat-jets-without-potential` (`paper/generic-type-i.tex`, lines 7795--7805): relative
derivatives of a locally smooth variable-metric conjugate heat density `K` on a buffered material
coordinate box `(τ0 / 2, τ1 + r²) × U` with uniformly elliptic metric `g(τ)` and bounded metric
derivatives (`MaterialBoxMetricBounds`), satisfying local logarithmic-gradient and constant-path
Harnack bounds (`LogGradientHarnackBoundOn`, `ConstantPathHarnackBoundOn`), with uniform constant
`C_{a,b}` independent of `(Kset, U, g, K, A)`. -/
def Sec09RelativeHeatDensityDerivsStatement : Prop :=
  ∀ (a b : ℕ) (τ0 τ1 r Cg Ch lam_g M_g : ℝ),
    0 < τ0 → τ0 < τ1 → 0 < r → 0 < Cg → 0 < Ch → 0 < lam_g → lam_g ≤ M_g →
    ∃ C : ℝ, 0 < C ∧
      ∀ (Kset U : Set (EuclideanSpace ℝ (Fin 3))),
        IsCompact Kset → IsOpen U → Kset.Nonempty → Kset ⊆ U →
        (∀ x, x ∈ Kset → Metric.ball x r ⊆ U) →
        ∀ (g : ℝ → SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
            (EuclideanSpace ℝ (Fin 3)))
          (K : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (A : ℝ),
          0 < A →
          MaterialBoxMetricBounds g (τ0 / 2) (τ1 + r ^ 2) U (2 * a + b + 4) lam_g M_g →
          (∀ τ ∈ Set.Ioo (τ0 / 2) (τ1 + r ^ 2), ∀ x ∈ U, 0 < K τ x ∧ K τ x ≤ A) →
          IsLocalConjugateHeatDensityOn g (τ0 / 2) (τ1 + r ^ 2) U K →
          LogGradientHarnackBoundOn K A Cg (τ0 / 2) (τ1 + r ^ 2) U →
          ConstantPathHarnackBoundOn K Ch (τ0 / 2) (τ1 + r ^ 2) U →
          ∀ (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), τ ∈ Set.Icc τ0 τ1 → x ∈ Kset →
            mixedHeatJet K a b τ x / K τ x ≤
              C * (1 + (1 - Real.log (K τ x / A))) ^ (2 * a + b)

/-- Flat Euclidean specialization of `Sec09RelativeHeatDensityDerivsStatement` for globally smooth
solutions of the Euclidean heat equation. -/
def Sec09RelativeHeatDensityDerivsFlatStatement : Prop :=
  ∀ (a b : ℕ) (τ0 τ1 r Cg Ch : ℝ),
    0 < τ0 → τ0 < τ1 → 0 < r → 0 < Cg → 0 < Ch →
    ∃ C : ℝ, 0 < C ∧
      ∀ (Kset U : Set (EuclideanSpace ℝ (Fin 3))),
        IsCompact Kset → IsOpen U → Kset.Nonempty → Kset ⊆ U →
        (∀ x, x ∈ Kset → Metric.ball x r ⊆ U) →
        ∀ (K : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (A : ℝ),
          0 < A →
          (∀ τ x, 0 < τ → 0 < K τ x ∧ K τ x ≤ A) →
          LogGradientHarnackBound K A Cg →
          ConstantPathHarnackBound K Ch →
          ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => K p.1 p.2) →
          IsEuclideanConjugateHeatDensity K →
          ∀ (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), τ ∈ Set.Icc τ0 τ1 → x ∈ Kset →
            mixedHeatJet K a b τ x / K τ x ≤
              C * (1 + (1 - Real.log (K τ x / A))) ^ (2 * a + b)

/-- Lemma `fixed-tube-scalar-barriers` (manuscript lines 7822--7833): weighted comparison on a
compact product tube `[0, h] × {|x| ≤ R} ⊆ [0, h] × (S² × ℝ)` for a general linear scalar
parabolic operator `L_op` acting on smooth spacetime functions (`ContMDiffOn ... (I ×ˢ Set.univ)`
for an open time interval `I`), satisfying:
1. linearity under subtraction on smooth functions;
2. time-damping law `L_op (e^{-γ s} F) = e^{-γ u} (L_op F - γ F)` on smooth functions;
3. the interior parabolic maximum principle on `[0, u₁] × {|x| ≤ R}` for smooth functions;
4. on smooth axial functions `(u, p) ↦ φ u p.2`, `L_op` equals
   `∂_u - α(u, p) ∂_{xx} - b(u, p) ∂_x - c(u, p)` with `0 < α ≤ αstar < P`, `|b| ≤ B`, `c ≤ C0`. -/
def Sec09WeightedComparisonFixedTubeStatement : Prop :=
  ∀ (R h αstar P B C0 A M D0 : ℝ),
    0 < R → 0 < h → 0 < αstar → αstar < P → 0 ≤ B → 0 < D0 → 0 < A → 0 ≤ M →
    let Cbar : ℝ := max 0 (C0 + B ^ 2 / (4 * (P - αstar)))
    ∀ (α b c : ℝ → Cyl → ℝ) (L_op : (ℝ → Cyl → ℝ) → ℝ → Cyl → ℝ),
      (∀ u p, 0 ≤ u → u ≤ h → |p.2| ≤ R →
        0 < α u p ∧ α u p ≤ αstar ∧ |b u p| ≤ B ∧ c u p ≤ C0) →
      (∀ (I : Set ℝ) (F G : ℝ → Cyl → ℝ),
        IsOpen I →
        ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × Cyl => F q.1 q.2) (I ×ˢ Set.univ) →
        ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × Cyl => G q.1 q.2) (I ×ˢ Set.univ) →
        ∀ u p, u ∈ I → 0 ≤ u → u ≤ h → |p.2| ≤ R →
          L_op (fun s q => F s q - G s q) u p = L_op F u p - L_op G u p) →
      (∀ (I : Set ℝ) (γ : ℝ) (F : ℝ → Cyl → ℝ),
        IsOpen I →
        ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × Cyl => F q.1 q.2) (I ×ˢ Set.univ) →
        ∀ u p, u ∈ I → 0 ≤ u → u ≤ h → |p.2| ≤ R →
          L_op (fun s q => Real.exp (-γ * s) * F s q) u p =
            Real.exp (-γ * u) * (L_op F u p - γ * F u p)) →
      (∀ (I : Set ℝ) (F : ℝ → Cyl → ℝ) (u₁ u₀ : ℝ) (p₀ : Cyl),
        IsOpen I → Set.Icc 0 u₁ ⊆ I → u₁ ≤ h →
        ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × Cyl => F q.1 q.2) (I ×ˢ Set.univ) →
        0 < u₀ → u₀ ≤ u₁ → |p₀.2| < R →
        IsMaxOn (fun q : ℝ × Cyl => F q.1 q.2)
          (Set.Icc 0 u₁ ×ˢ {p : Cyl | |p.2| ≤ R}) (u₀, p₀) →
        0 ≤ L_op F u₀ p₀ + c u₀ p₀ * F u₀ p₀) →
      (∀ (I : Set ℝ) (φ : ℝ → ℝ → ℝ),
        IsOpen I →
        ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => φ q.1 q.2) (I ×ˢ Set.univ) →
        ∀ u p, u ∈ I → 0 ≤ u → u ≤ h → |p.2| ≤ R →
          L_op (fun s q => φ s q.2) u p =
            deriv (fun s : ℝ => φ s p.2) u -
              α u p * deriv (fun y : ℝ => deriv (fun z : ℝ => φ u z) y) p.2 -
              b u p * deriv (fun y : ℝ => φ u y) p.2 -
              c u p * φ u p.2) →
      ∀ H : ℝ → Cyl → ℝ,
        ContMDiff (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × Cyl => H q.1 q.2) →
        (∀ u p, 0 ≤ u → u ≤ h → |p.2| ≤ R → L_op H u p ≤ 0) →
        (∀ p : Cyl, |p.2| ≤ R → H 0 p ≤ A * Real.exp (p.2 ^ 2 / D0)) →
        (∀ u p, 0 ≤ u → u ≤ h → |p.2| = R → H u p ≤ M) →
        ∀ u p, 0 < u → u ≤ h → |p.2| ≤ R →
          0 < D0 - 4 * P * u →
            H u p ≤ A * Real.exp (Cbar * u) * Real.sqrt (D0 / (D0 - 4 * P * u)) *
                Real.exp (p.2 ^ 2 / (D0 - 4 * P * u)) +
              M * Real.exp (Cbar * u) *
                (Real.exp (-((R - p.2) ^ 2) / (4 * P * u)) +
                  Real.exp (-((R + p.2) ^ 2) / (4 * P * u)))

/-- One-dimensional constant-coefficient special case of
`Sec09WeightedComparisonFixedTubeStatement`. -/
def Sec09WeightedComparisonFixedTube1DStatement : Prop :=
  ∀ (R h α αstar P b c A M D0 B : ℝ),
    0 < R → 0 < h → 0 < α → α ≤ αstar → αstar < P → 0 < D0 → 0 < A → 0 ≤ M →
    |b| ≤ B →
    let Cbar : ℝ := max 0 (c + B ^ 2 / (4 * (P - αstar)))
    ∀ H : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => H p.1 p.2) →
      (∀ u x, 0 ≤ u → u ≤ h → |x| ≤ R →
        deriv (fun s : ℝ => H s x) u -
          α * deriv (fun y : ℝ => deriv (fun z : ℝ => H u z) y) x -
          b * deriv (fun y : ℝ => H u y) x - c * H u x ≤ 0) →
      (∀ x, |x| ≤ R → H 0 x ≤ A * Real.exp (x ^ 2 / D0)) →
      (∀ u, 0 ≤ u → u ≤ h → H u (-R) ≤ M ∧ H u R ≤ M) →
      ∀ u x, 0 < u → u ≤ h → |x| ≤ R →
        0 < D0 - 4 * P * u →
          H u x ≤ A * Real.exp (Cbar * u) * Real.sqrt (D0 / (D0 - 4 * P * u)) *
              Real.exp (x ^ 2 / (D0 - 4 * P * u)) +
            M * Real.exp (Cbar * u) *
              (Real.exp (-((R - x) ^ 2) / (4 * P * u)) +
                Real.exp (-((R + x) ^ 2) / (4 * P * u)))

/-- Proposition `prop:transport-good-slice` (manuscript lines 8207--8228): carrying the quotient
kind `quot` of the cylindrical tangent flow at `z`. -/
def PropTransportGoodSliceStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
    (quot : CylinderQuotient),
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
    T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    HasCylindricalTangentOfKind F K z quot →
    ∀ η : ℝ, 0 < η → η < 1 / 400 →
      (∃ C : ℝ, ∀ᶠ s : ℝ in atTop,
        |entropyDeficit (S := F.S) (K := K) z s - 1 / (6 * s ^ 3)| ≤
          C * s ^ (-4 + η)) →
      Nonempty (TransportGoodSliceFamily F K z quot η)

/-- Theorem `thm:slow-fixed-test` (manuscript lines 8573--8591): the fixed-slice heat test
which excludes Type II poles, together with its two-sided-entropy form. -/
def ThmSlowFixedTestStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
    T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    HasCylindricalTangent F K z →
      (IsSlowBranch (F := F) (K := K) z → HasFixedSliceTypeITest F K z) ∧
      (HasTwoSidedCubicEntropy (F := F) (K := K) z → HasFixedSliceTypeITest F K z)

/-- Corollary `cor:nonrapid-fixed-test` (manuscript lines 8928--8936): a fixed-slice Type I
neighbourhood whenever rapid entropy decay fails. -/
def CorNonrapidFixedTestStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
    T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    HasCylindricalTangent F K z →
    FailsRapidEntropyDecay (F := F) (K := K) z →
      HasFixedSliceTypeITest F K z ∧
      (∀ (p : ℕ → M) (t : ℕ → ℝ) (ht : ∀ i, t i ∈ Set.Ico 0 T),
        Tendsto t atTop (𝓝 T) →
        (∀ C : ℝ, ∀ᶠ i : ℕ in atTop,
          C < (T - t i) * flowCurvatureNorm F (t i) (p i)) →
        Tendsto (fun i : ℕ => Sum.inl (p i, (⟨t i, ht i⟩ : Set.Ico 0 T))) atTop (𝓝 (Sum.inr z)) →
        RapidEntropyDecay (F := F) (K := K) z)


end GenericTypeI
