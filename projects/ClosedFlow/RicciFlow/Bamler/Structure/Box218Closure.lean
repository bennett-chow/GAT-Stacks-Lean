/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Checks.ClaudeC.NoncollapsedRFLimitStatements001
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowBridge

/-! # ConeALE box #5: Theorem 2.18 (constant Nash entropy gives a metric soliton), with 2.46

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18
(`Thm_metric_soliton_limit_main`, l.746–772), Theorem 2.46 (`Thm_dim4_intro`, l.1144–1150), the
proof of 2.18 (l.7649–7664), which refers to the proof of 2.16 (l.7535–7648). The target is
`BamStructBoxes.bamStruct_thm_2_18_Statement` (frozen by Lane C in
`Checks/ClaudeC/NoncollapsedRFLimitStatements001.lean`), whose conclusion is
`Nonempty (Thm218Witness L W)`.

## Route

1. **The soliton** (l.7651, Theorem 15.69). For `T_∞ = ∞`: the row bridge
   `NoncollapsedRFLimitRowBridgeStatement`, then `thm1569_of_rowBridge` (Thm 15.69 at `Δ = 4`,
   Assumption 15.6 at `Δ = 4` = Cor 17.2, transport children (c1), (c3)) give
   `IsMetricSoliton L.flow μ_∞` (`box218_isMetricSoliton_top`, proved). For `T_∞ < ∞` the
   bridge to 15.69 is not frozen (`LimitRow` cannot express finite windows); this case is the
   child `Box218SolitonFiniteStatement`.
2. **One soliton model** `Sm` is obtained once and every other field is produced from it. The
   remaining children are quantified over *every* soliton model of `(L.flow, μ_∞)`, so no
   reselection occurs.
3. **Model uniqueness** (l.760–761) is proved: the kernel equation at one pair `s ≤ t` with
   `log(s/t) = σ` determines `ν'_{·;σ}` from the slice maps (`box218_model_unique`).
4. **`μ(𝒮_X) = 0`** (l.766) is proved from (b) and box #8 (`bamStruct_thm_2_4b_Statement`,
   Thm 2.4(b)): `μ = (φ_t)_* μ_{∞,t}` and `μ_{∞,t}(𝒮_t) = 0`.
5. Children: (b)+(c) with the singular space structure, `dim_𝓜 𝒮_X ≤ n - 4`, tangent cones,
   the cone/`R > 0` dichotomy, Theorem 2.46.

## Lemma 22.2 and (22.5′)

The proof of 2.18 applies Lemma 22.2 "to trajectories of `∂_𝔱 - ∇f`" (l.7660) to get
Claim 22.9 with `f(x) ≤ ε⁻¹`. In this file Lemma 22.2 enters only inside the child
`Box218RegularStructureStatement` (clause 4 of the singular space structure, the lower volume
bound, from Claim 22.9(b)). Two findings:

* **Curve class.** The frozen `Lem222Statement` (and box #11) is stated for `∂_𝔱`-worldlines
  (`IsWorldlineOn`), with `𝓛 = ∫ √τ R`. The trajectories of `∂_𝔱 - ∇f` have spatial velocity
  `-∇f`, so `𝓛 = ∫ √τ (R + |∇f|²)`. The frozen lemma does **not** apply to them; a sibling
  over general `C¹` curves of `ℛ` (with the full `𝓛`-length) is needed.
* **Radicand.** Along such a trajectory from `x ∈ ℛ_t`, the second soliton identity
  `τ(R + |∇f|²) = f - W` and self-similarity (`f` constant along the trajectory, `= f'(x)`)
  give `𝓛/(2√(t-s)) = (f' - W) (2√(t-s))⁻¹ ∫₀^{t-s} √σ (|t| + σ)⁻¹ dσ ≤ f'(x) - W`. With
  `f ≤ ε⁻¹` and `𝒩 ≥ W ≥ -Y` the radicand lies in `[1, 1 + ε⁻¹ + Y]`, so `r ≍ √(t-s)` and the
  corrected `(22.5′)` (`c e^{𝒩} (t-s)^{n/2}`) implies the printed `(22.5)` with adjusted `c`
  (as in `lem222_printed_volume_of_radicand_le`). So (22.5′) is **not too weak** for #5, once
  the curve-class sibling exists.

## `T_∞`

`T_∞ = ∞` is reduced to frozen inputs; `T_∞ < ∞` is the single child
`Box218SolitonFiniteStatement` (its soliton part only). All structure children are stated for
every `T_∞`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Children -/

/-- **Child (soliton, finite `T_∞`).** Theorem 2.18, first assertion (l.748), for `T_∞ < ∞`:
if `𝒩_{x_∞}(τ) = W` for `τ ∈ (0, T_∞)`, then `(𝒳_{<0}, (μ_{∞,t}))` is a metric soliton.
*Source:* proof of 2.18 (l.7651), Theorem 15.69 in its second case
`I_∞ = (-T_∞, 0]`, `𝒩_{x_∞}` constant on `(0, T_∞)` (l.5580, proof l.5607 ff.).
*Why true:* Theorem 15.69 is stated by Bamler for `I_∞ = (-T_∞, 0]`; the in-house
`Thm1569Statement` and the row bridge are frozen for `(-∞, 0]` only. The finite bridge
`NoncollapsedRFLimitRowBridgeFiniteStatement` gives limits over `(-S, 0]`, `S < T_∞`; the
sibling of 15.69 over `IsLimitRowSlabLimitOn` gives a soliton model on `(-S, 0)` for each `S`,
and these models agree on overlaps after composing with one isometry of `𝒳_{-1}` (the slice
maps are determined by the flow up to an isometry of `X`, l.760–762), so they glue over
`S ↗ T_∞`. -/
def Box218SolitonFiniteStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ), Tinf ≠ ⊤ →
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    IsMetricSoliton L.flow L.limit.conjugate

/-- **Child ((b), (c) and the singular space).** For every soliton model `Sm` of
`(L.flow, μ_∞)` (under the hypothesis of 2.18) there is a singular space structure of dimension
`n` on `X` (Def 2.15) whose regular part is `φ_t(ℛ_t)` for every `t` (2.18(b)) and on which
`g_t = |t| g_X` through `φ_t` in every chart (2.18(c)).
*Source:* l.752–757; proof l.7651–7653 (Theorem 15.69 gives (a)–(d) with a dense open
`ℛ*_X ⊆ ℛ_X`), and the proof of 2.16 as modified at l.7655–7663: Claim 22.9 (via Lemma 22.2
along trajectories of `∂_𝔱 - ∇f`, under `f ≤ ε⁻¹`) gives the volume bounds and the comparison
of parabolic neighbourhoods; Theorem 15.28 gives `dim_𝓜 𝒮*_X ≤ n - 4`; Claim 22.11 gives
`ℛ*_X = ℛ_X`.
*Why true for every model:* `R_X` is forced to be `φ_t(ℛ_t)`, which is independent of `t` and of
the model: for any model, `φ_{λ²t}⁻¹ ∘ φ_t` is a flow isometry of the parabolic rescaling by `λ`
(journal Prop 3.43), and flow isometries preserve the regular part. `g_X` is then determined by
`d` on `R_X` (clause 3, Myers–Steenrod), and (c) holds since `φ_t` is `|t|^{1/2}`-homothetic and
`d_t` agrees locally with the length metric of `g_t` on `ℛ_t`. -/
def Box218RegularStructureStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X),
    ∃ reg : SingularSpaceData n X,
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) ∧
      ∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)

/-- **Child (`dim_𝓜 𝒮_X ≤ n - 4`).** For every soliton model and every singular space structure
on `X` whose regular part is `φ_t(ℛ_t)` for all `t`: `dim_𝓜 (X ∖ R_X) ≤ n - 4`.
*Source:* l.769 (Assertion (d) of 2.16 for `X`); proof of 2.16, (22.12) at l.7609–7613
(Claim 22.9(c) and Theorem 15.28) and Claim 22.11, as modified at l.7655–7663.
*Why true:* `X ∖ R_X = φ_t(𝒮_t)` for each `t`; Theorem 15.28 bounds the Minkowski dimension of
`𝒮` in `P*`-neighbourhoods by `n - 2` in spacetime (`Δ = 4`), and Claim 22.9(c) compares
`P*`-neighbourhoods with products `B × [t - T⁻, t + T⁺]`, which costs the two time dimensions.
The condition depends only on `range reg.ι`, which the hypothesis fixes. -/
def Box218MinkowskiStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      HasMinkowskiDimLE (range reg.ι)ᶜ ((n : ℝ) - 4)

/-- **Child (tangent cones of `X`).** For every soliton model `Sm` of `(L.flow, μ_∞)`, every
complete proper tangent cone `(X', d', x')` of `(X, d, x)` is a metric cone with vertex `x'`.
*Source:* l.769 (2.16(e), first clause, for `X`) and l.7663–7664.
*Why true:* the scalar curvature is locally bounded on `ℛ_X` (from `τ(R + |∇f|²) = f - W`,
`R ≥ 0` and the bound on `f` on bounded sets, l.7656–7658), so parabolic blow-ups of `𝒳` at
`x` have `R = 0` on the regular part, hence `Ric = 0` (evolution of `R`); they are static cone
flows (Theorems 2.6, 2.16), and Claim 22.10 upgrades Gromov–`W₁` to Gromov–Hausdorff
convergence of the slices. Since `X ≅ (𝒳_{-1}, d_{-1})` for every model, the condition is
model-independent. -/
def Box218TangentConeStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (_Sm : SolitonModel hI L.flow L.limit.conjugate X),
    ∀ (x : X) (lam : ℕ → ℝ≥0) [∀ j, NeZero (lam j)],
      Tendsto (fun j => (lam j : ℝ)) atTop atTop →
      ∀ (X' : Type) [MetricSpace X'] [CompleteSpace X'] [ProperSpace X'] (x' : X'),
        ConeALE.PointedGHConverges (X := fun j => ScaledMetric (lam j) X)
          (fun _ => ScaledMetric.mk x) x' → IsMetricCone x'

/-- **Child (cone or `R > 0`).** For every soliton model and every singular space structure on
`X` satisfying 2.18(b), (c): `(X, d)` is a metric cone, or `R > 0` on `ℛ_X`.
*Source:* l.770.
*Why true:* `R ≥ 0` on `ℛ` (self-similarity and the lower bound on `R`, l.7655). If `R`
vanishes at a point of `ℛ_X`, the strong maximum principle for `□R = 2|Ric|²` on the connected
`ℛ_X` (codimension `4` singular set) gives `Ric ≡ 0`, so `∇²f = g/(2τ)` and `X` is a metric cone
over the level set of `f'` at its minimum. Through (c), `scalarCurv reg.g = |t| R` on `ℛ_t`. -/
def Box218ConeOrPositiveStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      (∃ x : X, IsMetricCone x) ∨ ∀ a : reg.R, 0 < scalarCurv reg.g a

/-- **Child (Theorem 2.46 for 2.18).** For `n = 4`, every soliton model and every singular space
structure on `X` satisfying 2.18(b), (c): `(X, d)` is the length space of a smooth orbifold with
isolated singularities, and `R > 0` on `ℛ_X` or `X ≅ ℝ⁴/Γ`.
*Source:* Theorem 2.46 (l.1144–1150), second sentence for Theorem 2.18.
*Why true:* Theorem 2.46 (outside input, as in `Thm216Witness.orbifold`): codimension-4
singularities of a 4-dimensional singular space with these tangent cones are isolated orbifold
points (the tangent cones are flat cones `ℝ⁴/Γ`); with the dichotomy of the previous child, a
Ricci-flat shrinker cone is flat, giving `ℝ⁴/Γ`. -/
def Box218OrbifoldStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      n = 4 → IsIsolatedOrbifold4 X (range reg.ι) ∧
        ((∀ a : reg.R, 0 < scalarCurv reg.g a) ∨ IsFlatQuotient4 X)

/-! ## Proved steps -/

/-- **Model uniqueness** (l.760–761): two soliton models with the same slice maps have the same
model measures. The kernel equation at any `s ≤ t` with `log(s/t) = σ` determines `ν'_{·;σ}`. -/
theorem box218_model_unique {I : Set ℝ} {hI : IsSolitonTimes I} {F : MetricFlow.{0} I}
    {μ : F.ConjugateHeatFlow} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (Sm S' : SolitonModel hI F μ X) (h : ∀ t, S'.slice t = Sm.slice t) (σ : ℝ)
    (hσ : 0 ≤ σ) : S'.measure σ hσ = Sm.measure σ hσ := by
  funext y
  have hmem : σ ∈ {σ | ∃ s ∈ I, ∃ t ∈ I, s ≤ t ∧ Real.log (s / t) = σ} := by
    rw [hI.setOf_log_div_eq_Ici]
    exact hσ
  obtain ⟨s, hs, t, ht, hst, hlog⟩ := hmem
  subst hlog
  have hphi : ∀ r, S'.phi r = Sm.phi r := fun r => funext fun x => by
    change (S'.slice r x).val = (Sm.slice r x).val
    rw [h r]
  have h1 := S'.map_phi_kernel ⟨s, hs⟩ ⟨t, ht⟩ hst (Sm.phiInv ⟨t, ht⟩ y)
  rw [hphi, hphi, Sm.map_phi_kernel, Sm.phi_phiInv] at h1
  exact ProbabilityMeasure.toMeasure_injective h1.symm

/-- **`μ(𝒮_X) = 0`** (l.766) from (b) and box #8 (Theorem 2.4(b)). -/
theorem box218_potential_singular (h24b : BamStructBoxes.bamStruct_thm_2_4b_Statement)
    {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hI : IsSolitonTimes L.limit.times) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
    (reg : SingularSpaceData n X)
    (hreg : ∀ (t : L.limit.times) (y : L.flow.Slice t),
      (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) :
    (Sm.potential : Measure X) (range reg.ι)ᶜ = 0 := by
  obtain ⟨t, ht⟩ := hI.nonempty
  have ht0 := hI.neg ht
  have hs : t / 2 ∈ L.limit.times := hI.Ico_subset ht ⟨by linarith, by linarith⟩
  have hlt : (⟨t, ht⟩ : L.limit.times) < ⟨t / 2, hs⟩ := by
    change t < t / 2
    linarith
  have hnull := (L.limit.conjugate.measure_eq_zero_iff_isMeasureZeroSubset hlt _).2
    (h24b L ⟨t, ht⟩)
  have hmeas : MeasurableSet (range reg.ι)ᶜ :=
    reg.singular.isOpenEmbedding.isOpen_range.measurableSet.compl
  have hpre : Sm.phi ⟨t, ht⟩ ⁻¹' (range reg.ι)ᶜ =
      {x | (⟨⟨t, ht⟩, x⟩ : L.flow.SpaceTime) ∈ L.flow.singularPart} := by
    ext y
    simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, MetricFlow.singularPart, hreg]
  rw [← Sm.map_phi_probability ⟨t, ht⟩, Measure.map_apply (Sm.measurable_phi _) hmeas, hpre]
  exact hnull

/-- **Soliton for `T_∞ = ∞`** (l.7651) from the frozen row bridge and Theorem 15.69 at `Δ = 4`:
the bridge gives rows `Z` with tolerances `→ 0`, a limit-row slab limit `(φ, R, C)` with the
window settings and an identification of `R_{<0}` with `L.limit`; `thm1569_of_rowBridge` (with
Assumption 15.6 at `Δ = 4` and the transport children (c1), (c3)) gives the metric soliton on
`(L.flow, μ_∞)`, at the point `x₀` of the singleton slice of `R` at time `0`. -/
theorem box218_isMetricSoliton_top {n : ℕ} [NeZero n]
    (hbridge : NoncollapsedRFLimitRowBridgeStatement n)
    (h1569 : Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcsr : CanonicalSplittingRegularity.{0} n 4) (hN : RowBridgeNashTransportStatement n)
    (hSol : RowBridgeSolitonTransportStatement n) {Y₀ τ₀ : ℝ}
    (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤) (W : ℝ)
    (hW : ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < ⊤ → L.limitNash τ = W) :
    IsMetricSoliton L.flow L.limit.conjugate := by
  obtain ⟨t', x', -, Y, σ, ε, hε, hwin, hent, -, hεt, φ, R, C, hZ, hWS, ⟨ι⟩⟩ :=
    hbridge Y₀ τ₀ L
  obtain ⟨h0, -⟩ := hZ.2.2.2.2.1
  exact (thm1569_of_rowBridge h1569 hcsr hN hSol L (L.bridgeRows Y σ t' x' ε hε hwin hent) hεt
    φ R C hZ hWS ι ⟨⟨0, h0⟩, Classical.choice (R.nonempty_slice ⟨0, h0⟩)⟩ rfl W
    (fun τ hτ => hW τ hτ ENNReal.ofReal_lt_top)).2 le_rfl

/-- **The witness from one soliton model.** Given `IsMetricSoliton L.flow μ_∞`, the model `Sm`
is obtained once; (b), (c) and the singular space come from `Box218RegularStructureStatement`,
uniqueness and `μ(𝒮_X) = 0` are proved, the rest are children applied to the same `Sm`, `reg`. -/
theorem box218_of_isMetricSoliton (h24b : BamStructBoxes.bamStruct_thm_2_4b_Statement)
    (hstruct : Box218RegularStructureStatement) (hmink : Box218MinkowskiStatement)
    (htan : Box218TangentConeStatement) (hcone : Box218ConeOrPositiveStatement)
    (horb : Box218OrbifoldStatement) {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ)
    (hW : ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W)
    (hsol : IsMetricSoliton L.flow L.limit.conjugate) : Nonempty (Thm218Witness L W) := by
  obtain ⟨hI, X, _, _, _, ⟨Sm⟩⟩ := hsol
  obtain ⟨reg, hiff, hmet⟩ := hstruct L W hW hI X Sm
  exact ⟨{ hI := hI, X := X, Sm := Sm
           model_unique := fun S' hS' σ hσ => box218_model_unique Sm S' hS' σ hσ
           reg := reg, regular_iff := hiff, regular_metric := hmet
           potential_singular := box218_potential_singular h24b L hI Sm reg hiff
           minkowski := hmink L W hW hI X Sm reg hiff
           tangent_cone := htan L W hW hI X Sm
           cone_or_positive := hcone L W hW hI X Sm reg hiff hmet
           orbifold := horb L W hW hI X Sm reg hiff hmet }⟩

/-- **ConeALE box #5, `bamStruct_thm_2_18`, over named children.** Frozen inputs: the row bridge
(`T_∞ = ∞`), Theorem 15.69 and Assumption 15.6 at `Δ = 4`, the transport children (c1), (c3),
and box #8 (Theorem 2.4(b)). New children: `Box218SolitonFiniteStatement` (`T_∞ < ∞`),
`Box218RegularStructureStatement`, `Box218MinkowskiStatement`, `Box218TangentConeStatement`,
`Box218ConeOrPositiveStatement`, `Box218OrbifoldStatement`. -/
theorem bamStruct_thm_2_18_of_children
    (hbridge : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRowBridgeStatement n)
    (h1569 : ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 4)
    (hN : ∀ (n : ℕ) [NeZero n], RowBridgeNashTransportStatement n)
    (hSol : ∀ (n : ℕ) [NeZero n], RowBridgeSolitonTransportStatement n)
    (hfin : Box218SolitonFiniteStatement) (h24b : BamStructBoxes.bamStruct_thm_2_4b_Statement)
    (hstruct : Box218RegularStructureStatement) (hmink : Box218MinkowskiStatement)
    (htan : Box218TangentConeStatement) (hcone : Box218ConeOrPositiveStatement)
    (horb : Box218OrbifoldStatement) : BamStructBoxes.bamStruct_thm_2_18_Statement := by
  intro n _ Y₀ τ₀ Tinf L W hW
  refine box218_of_isMetricSoliton h24b hstruct hmink htan hcone horb L W hW ?_
  by_cases hT : Tinf = ⊤
  · subst hT
    exact box218_isMetricSoliton_top (hbridge n) (h1569 n) (hcsr n) (hN n) (hSol n) L W hW
  · exact hfin L W hT hW

end RicciFlow.Bamler.Structure
