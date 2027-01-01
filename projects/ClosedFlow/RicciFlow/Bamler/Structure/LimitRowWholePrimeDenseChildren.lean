/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeWholeSequencePrimePoint

/-! # The two row-side estimates of the dense determination

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430) and Definition 6.10 (journal); Bamler I (heat kernel bounds and `H_n`-concentration)
for backward kernels over short times.

`LimitRowWholePrimeDenseStatement E` (`LimitRowSpacetimeWholeSequencePrimePoint.lean`) is proved
in `LimitRowWholePrimeDenseProof.lean` from the two row-side estimates stated here. Both concern
glued maps `D` (`LimitRowSpacetimeMapsAlong'` along the whole sequence) and one point
`x ∈ ℛ*`, and both are statements about the rows only, in the slab pair of `Z (φ k)`:

* `LimitRowWholePrimeDenseSpatialStatement E` (**spatial closeness**): for `q` near `x` in the
  natural topology, the backward kernels of `ψ_k q` and `ψ_k x` from the common slab time
  `lrwspTime t(q) k` (`= t(q)` eventually) are eventually `W₁`-close;
* `LimitRowWholePrimeDenseTimeStatement E` (**kernel time variation**): the backward kernel of
  `(ψ_k x, t₂)` at a slightly earlier time `t₁` is eventually `W₁`-close to the point mass at
  `ψ_k x`, uniformly for `t₁ ≤ t₂` within `δ` of `t(x)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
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
/-- **Child (spatial closeness of the images).** In the situation of the dense statement, for
glued maps `D` along the whole sequence, `x ∈ ℛ*` and `ε > 0`, there is a neighbourhood `V` of
`x` in the natural topology such that for every `q ∈ V ∩ ℛ*`, eventually, the backward kernels
of the slab points `(ψ_k q, τ)` and `(ψ_k x, τ)` of `Z (φ k)`, `τ = lrwspTime t(q) k`, are within
`ε` in `W₁` at every earlier slab time.

*Why true.* Backward kernels are `1`-Lipschitz in `W₁`
(`wassersteinOnePrimal_kernel_mono_of_terminal_times` with `kernelProbability_self`), so the
distance is at most the slab slice distance `d(ψ_k q, ψ_k x)` at `τ`, which is small: `ℛ*` lies
in the regular part (`D.star_subset_regular`), and a regular chart `c` around `x` is an open
embedding into the natural topology (`RegularChart.isOpenEmbedding`).
Take `V` the image of `B × (t(x) - η, t(x) + η)` with `B` a small closed `g^∞`-ball in a chart
`c'` of `c`, and `η` small, so that the closure `K` of `V` is a compact subset of `ℛ*`. For
`q = c(y, t(q)) ∈ V` let `x' = c(y_x, t(q))`. Eventually `lrwspTime t(q) k = t(q)`, and the
slab slice distance at `t(q)` is the `g_k(T_k + t(q))`-distance. By `joint_metric` on `K`,
`ψ_k^* g_k(T_k + t(q)) → g^∞_{t(q)}` uniformly on `B`, so `d(ψ_k q, ψ_k x')` is at most
`(1 + o(1))` times the `g^∞` length of the chart segment from `y` to `y_x`, small for `B`
small. By `time_vector` on `K`, the spatial velocity `∂_σ ψ_k(c(y_x, σ))` tends to `0`
uniformly, and the metrics `g_k(T_k + σ)` are uniformly equivalent on the image for
`|σ - t(x)| ≤ η` (curvature bounded by `radius_lower`), so `d(ψ_k x', ψ_k x) → 0`. -/
def LimitRowWholePrimeDenseSpatialStatement : Prop :=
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
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id),
        ∀ x ∈ limitRowStar Z φ R C M a hI hIn hcompat, ∀ ε : ℝ≥0∞, 0 < ε →
          ∃ V ∈ 𝓝 x, ∀ q ∈ V, q ∈ limitRowStar Z φ R C M a hI hIn hcompat →
            ∀ᶠ k in atTop, ∀ y z : (Z (φ k)).slabPair.flow.SpaceTime,
              (y.time : ℝ) = lrwspTime Z φ q.time k → y.time = z.time →
              Subtype.val y.point = D.map k q → Subtype.val z.point = D.map k x →
              ∀ (b : (Z (φ k)).slabPair.times) (hb : b ≤ y.time) (hb' : b ≤ z.time),
                wassersteinOnePrimal
                  ((Z (φ k)).slabPair.flow.kernelProbability b y.time hb y.point)
                  ((Z (φ k)).slabPair.flow.kernelProbability b z.time hb' z.point) ≤ ε

variable (E) in
/-- **Child (kernel time variation at the image of a point).** In the situation of the dense
statement, for glued maps `D` along the whole sequence, `x ∈ ℛ*` and `ε > 0`, there is `δ > 0`
such that, eventually, for any two slab space-time points `y₁ = (ψ_k x, t₁)` and
`y₂ = (ψ_k x, t₂)` of `Z (φ k)` with `t₁ ≤ t₂` and `|tᵢ - t(x)| < δ`, the backward kernel of
`y₂` at the time `t₁` is within `ε` in `W₁` of the point mass at `ψ_k x`.

*Why true.* Choose `δ < |t(x)|` and a compact neighbourhood `K ⊆ ℛ*` of the chart segment
`{c(y_x, σ) : |σ - t(x)| ≤ δ}`. By `radius_lower` on `K` the curvature radius of the rows at
`(ψ_k x', T_k + σ)` is eventually `≥ r > 0` for `x' ∈ K`, and by `time_vector` the points
`ψ_k c(y_x, σ)` stay within `o(1)` of `ψ_k x`; so `|Rm| ≤ C r⁻²` on a parabolic neighbourhood
`B(ψ_k x, r/2) × [T_k + t(x) - δ, T_k + t(x) + δ]` (shrinking `δ ≤ r²/C`). On a closed Ricci flow
with this local bound, the backward kernel `ν_{(y, t₂); t₁}` with `t₂ - t₁ ≤ 2δ` satisfies
`d_{W₁}(ν, δ_y) ≤ C' √(t₂ - t₁)` (local Gaussian concentration from Shi-type interior bounds on
`P(y; r/2)` plus `H_n`-concentration, Bamler I, for the mass outside `B(y, r/2)`), small for `δ`
small; `ε` fixes `δ`. -/
def LimitRowWholePrimeDenseTimeStatement : Prop :=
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
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id),
        ∀ x ∈ limitRowStar Z φ R C M a hI hIn hcompat, ∀ ε : ℝ≥0∞, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ y₁ y₂ : (Z (φ k)).slabPair.flow.SpaceTime,
            Subtype.val y₁.point = D.map k x → Subtype.val y₂.point = D.map k x →
            |(y₁.time : ℝ) - x.time| < δ → |(y₂.time : ℝ) - x.time| < δ →
            ∀ h : y₁.time ≤ y₂.time,
              wassersteinOnePrimal
                ((Z (φ k)).slabPair.flow.kernelProbability y₁.time y₂.time h y₂.point)
                (Measure.dirac y₁.point).toProbabilityMeasure ≤ ε

end RicciFlow.Bamler.Structure
