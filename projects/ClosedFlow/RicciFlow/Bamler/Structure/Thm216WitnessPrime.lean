import RicciFlow.Bamler.Structure.NoncollapsedRFLimit

/-! # The identification of Theorem 2.16 with Claim 22.9(a) in the corrected (22.5′) form

Add-only companion of `Thm216Witness` (`NoncollapsedRFLimit.lean`). The field `claim_22_9a` of
`Thm216Witness` states the printed Claim 22.9(a), `|B(x(s), r) ∩ ℛ_X| ≥ c e^𝒩 rⁿ`, which is false
for `T_∞ = ∞` even for static limits (Lane A, 2026-11-29: static flat rows converging to
`ℝ³ × S¹_ρ`, where `𝒩_x(τ) = -½ log τ + O(1)`). `Thm216Witness'` has the same fields, except that
`claim_22_9a` has the (22.5′) bound `c e^𝒩 (t - s)^{n/2}`. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal
universe u

namespace RicciFlow.Bamler.Structure

/-- **The identification of Theorem 2.16, corrected** (as `Thm216Witness`, with Claim 22.9(a) in
the (22.5′) form). -/
structure Thm216Witness' {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) where
  /-- The space `X`. -/
  X : Type
  /-- Its distance `d`. -/
  [metric : MetricSpace X]
  /-- Its Borel σ-algebra. -/
  [measurable : MeasurableSpace X]
  /-- It is Borel. -/
  [borel : BorelSpace X]
  /-- (a) and the static model: `φ_t = Sm.slice t : (𝒳_t, d_t) ≃ᵢ (X, d)`. -/
  Sm : StaticModel L.flow X
  /-- The static model is unique for this identification (l.719–721), at the time differences
  `τ ≥ 0` that `StaticModel.map_kernel` constrains. REVISED 2026-11-29 (setting refuter): the
  first freeze quantified over all `τ ∈ I - I`; at `τ < 0` the pinned measures are
  unconstrained, so that field forced `X` to be a point and made `Thm216Witness` empty. -/
  model_unique : ∀ S' : StaticModel L.flow X, (∀ t, S'.slice t = Sm.slice t) →
    ∀ τ hτ, 0 ≤ τ → S'.measure τ hτ = Sm.measure τ hτ
  /-- `(X, d)` is a singular space of dimension `n` with regular part `(R_X, g_X)`. -/
  reg : SingularSpaceData n X
  /-- (b) `ℛ = ℛ_X × (-T_∞, 0)`. -/
  regular_iff : ∀ (t : L.limit.times) (y : L.flow.Slice t),
    (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.slice t y ∈ range reg.ι
  /-- (b) `∂_𝔱` is the standard vector field: the curves of constant `X`-coordinate in `ℛ` are
  integral curves of `∂_𝔱`. -/
  worldline : ∀ (γ : ℝ → L.flow.regularPart) (x : X), x ∈ range reg.ι →
    (∀ (s : ℝ) (hs : s ∈ L.limit.times),
      (γ s : L.flow.SpaceTime) = ⟨⟨s, hs⟩, (Sm.slice ⟨s, hs⟩).symm x⟩) →
    L.regSpacetime.IsWorldlineOn γ L.limit.times
  /-- (c) `(ℛ_t, g_t) = (ℛ_X, g_X)`: in every chart of `ℛ`, at every time `s`, the slice map to
  `R_X` is a local isometry from `g'_s` to `g_X`. -/
  regular_metric : ∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
    (∀ y, reg.ι (ψ y) = Sm.slice (φ (y, s)).val.time (φ (y, s)).val.point) ∧
    ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf (φ.metric s) a b = riemannianEDistOf reg.g (ψ a) (ψ b)
  /-- (d) `dim_𝓜 𝒮_X ≤ n - 4`. -/
  minkowski : HasMinkowskiDimLE (range reg.ι)ᶜ ((n : ℝ) - 4)
  /-- Thm 2.46: for `n = 4`, `(X, d)` is the length space of a smooth 4-orbifold with isolated
  singularities (outside input, a field). -/
  orbifold : n = 4 → IsIsolatedOrbifold4 X (range reg.ι)
  /-- Claim 22.9(a) corrected to the (22.5′) form (l.7575–7586; Lane A source note
  `the project notes`): for `ε > 0` there are `c(ε), C(ε)` with
  `d_{W_1}(δ_{x(s)}, ν_{x;s}) ≤ C (1 - 𝒩_x(t - s))^{1/2} √(t - s) =: r` and
  `|B(x(s), r) ∩ ℛ_X| ≥ c exp(𝒩_x(t - s)) (t - s)^{n/2}` when `T_∞ + s ≥ ε`. The printed
  `c exp(𝒩) rⁿ` is false for `T_∞ = ∞` (static flat `ℝ³ × S¹` rows: `𝒩 → -∞`). -/
  claim_22_9a : ∀ ε > (0 : ℝ), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (s t : L.limit.times) (hst : s < t), ENNReal.ofReal (ε - s) ≤ Tinf →
      ∀ x : L.flow.Slice t,
        ProbabilityMeasure.wassersteinOne
            (⟨Measure.dirac ((Sm.slice s).symm (Sm.slice t x)), inferInstance⟩ :
              ProbabilityMeasure (L.flow.Slice s))
            (L.flow.kernelProbability s t hst.le x) ≤
          ENNReal.ofReal (C * Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) *
            Real.sqrt ((t : ℝ) - s)) ∧
        ENNReal.ofReal (c * Real.exp (L.nash t x ((t : ℝ) - s)) *
            ((t : ℝ) - s) ^ ((n : ℝ) / 2)) ≤
          riemannianVolumeMeasure (𝓡 n) reg.R reg.g (reg.ι ⁻¹' ball (Sm.slice t x)
            (C * Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) * Real.sqrt ((t : ℝ) - s)))

attribute [instance] Thm216Witness'.metric Thm216Witness'.measurable Thm216Witness'.borel

end RicciFlow.Bamler.Structure
