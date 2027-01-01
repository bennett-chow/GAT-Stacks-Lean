/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Checks.ClaudeC.NoncollapsedRFLimitStatements001
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowBridge
import RicciFlow.Bamler.MetricFlow.NaturalTopology
import RicciFlow.Analysis.Parabolic.OnePointComparison

/-! # ConeALE box #1 (`bamStruct_thm_2_16`) over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.16 (`Thm_static_limit_main`,
l.711–735), Theorem 2.46 (`Thm_dim4_intro`, l.1144–1150) and the proof of Theorem 2.16
(l.7535–7648), with Claim 22.9 (`Cl_HK_no_drift`, l.7575 ff.) and Claim 22.10
(`Cl_RRXRRXstar`, l.7609 ff.).

## The proof, step by step

1. **The Claim at l.7536–7560** (hypothesis (B) of Thm 15.60) and **Thm 15.60**
   (`Thm_limit_from_static`). For `T_∞ = ∞` this is the frozen row bridge
   (`noncollapsedRFLimitRowBridge_of_children`), (c4) `RowBridgeRicciEnergyStatement`, and
   `thm1560_of_rowBridge` with `Δ = 4` over `thm1560_of_children` and Assumption 15.6 at
   `Δ = 4` (`Cor_working_ass_holds`, l.5997). This gives, on every window `(a, 0)`, `Ric = 0`,
   `eq_K_dt_invariant`, a static Ricci-flat chart and the completion property for the limit `R`.
2. **The static identification with `ℛ*_X`** (l.7562–7566): `X`, a static model `Sm`, an open
   dense `ℛ*_X ⊆ X` carrying `g_X`, with `d|ℛ*_X = d_{g_X}`, and (b), (c) for `ℛ*_X`. This is
   the structure `Box216Star L`. For `T_∞ = ∞` it comes from step 1 through the child
   `Box216BridgeStarStatement` (gluing the windows, the static model, and the transport through
   the bridge isometry); for `T_∞ < ∞` through `Box216FiniteStarStatement` over the frozen
   finite bridge `NoncollapsedRFLimitRowBridgeFiniteStatement`.
3. **Uniqueness of the model measures** (l.719–721): for the witness field `model_unique` it is
   PROVED here outright (`staticModel_measure_eq_of_slice_eq`): at `τ ≥ 0` the measures are the
   transported kernels. (The source's stronger statement, that `(X, d, ℛ*_X)` alone determines
   the kernels, Thm 15.29, is not what the field asks.)
4. **Claim 22.9** (a) from Lemma 22.2 (box #11, corrected (22.5′)); (b) with the upper bound
   `κ₂` of l.7567; (d) the natural topology is the product topology. (c) is used only inside
   the Minkowski child and is not frozen separately.
5. **`eq_dim_SS_star`** (l.7604): `dim_𝓜 (X ∖ ℛ*_X) ≤ n - 4`.
6. **Claim 22.10** (`ℛ*_X = ℛ_X`), over the removable-singularity child for bounded heat
   solutions (smoothness of weak solutions).
7. `(X, d)` is a singular space: completeness is PROVED (slices of metric flows are complete),
   the length-space property is a child, the volume bounds are step 4(b), maximality is step 6.
8. (d) is step 5 with `ℛ*_X = ℛ_X`; Theorem 2.46 is a cited outside input.

`thm216Witness_of_star` assembles the witness; `box216Star_of_children` does the case split on
`T_∞`; `bamStruct_thm_2_16_of_children` is the closure of the box.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal Pointwise

namespace RicciFlow.Bamler.Structure

/-! ## Uniqueness of the model measures (proved) -/

/-- **Model measures are determined by the slice maps at `τ ≥ 0`.** Two static models of one
flow with the same slice isometries have the same measures at every nonnegative time difference:
both are the flow kernels transported by the slice maps. -/
theorem staticModel_measure_eq_of_slice_eq {I : Set ℝ} {F : MetricFlow.{0} I} {X : Type}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (Sm S' : StaticModel F X)
    (h : ∀ t, S'.slice t = Sm.slice t) (τ : ℝ) (hτ : τ ∈ I - I) (h0 : 0 ≤ τ) :
    S'.measure τ hτ = Sm.measure τ hτ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hτ
  have hba : (⟨b, hb⟩ : I) ≤ ⟨a, ha⟩ := Subtype.mk_le_mk.mpr (sub_nonneg.mp h0)
  funext y
  apply ProbabilityMeasure.toMeasure_injective
  have h1 := S'.measure_sub_apply ⟨b, hb⟩ ⟨a, ha⟩ hba y
  have h2 := Sm.measure_sub_apply ⟨b, hb⟩ ⟨a, ha⟩ hba y
  rw [h, h] at h1
  exact h1.trans h2.symm

/-! ## The static identification with `ℛ*_X` -/

/-- **The static identification of l.7562–7566, with `ℛ*_X`** (ours): a space `(X, d)`, a static
model `Sm` of `𝒳_{<0}` with slice isometries `φ_t = Sm.slice t`, and an open dense subset
`ℛ*_X = ι(R)` carrying a Riemannian metric `g_X`, such that `d|ℛ*_X` is the length metric of
`g_X`, and (b), (c) of Theorem 2.16 hold with `ℛ*_X` in place of `ℛ_X` (the same field shapes as
in `Thm216Witness`). -/
structure Box216Star {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) where
  /-- The space `X`. -/
  X : Type
  /-- Its distance `d`. -/
  [metric : MetricSpace X]
  /-- Its Borel σ-algebra. -/
  [measurable : MeasurableSpace X]
  /-- It is Borel. -/
  [borel : BorelSpace X]
  /-- The static model; `φ_t = Sm.slice t`. -/
  Sm : StaticModel L.flow X
  /-- The manifold `ℛ*_X`. -/
  R : Type
  /-- Its topology. -/
  [topology : TopologicalSpace R]
  /-- Its charts, modelled on `ℝⁿ`. -/
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin n)) R]
  /-- It is a smooth manifold. -/
  [smooth : IsManifold (𝓡 n) ∞ R]
  /-- It is Hausdorff. -/
  [t2 : T2Space R]
  /-- It is σ-compact. -/
  [sigmaCompact : SigmaCompactSpace R]
  /-- The metric `g_X` on `ℛ*_X`. -/
  g : SmoothRiemannianMetric (𝓡 n) R
  /-- The embedding `ℛ*_X → X`. -/
  ι : R → X
  /-- `ℛ*_X` is open, with its manifold topology the subspace topology. -/
  isOpenEmbedding : IsOpenEmbedding ι
  /-- `ℛ*_X` is dense (l.7565). -/
  denseRange : DenseRange ι
  /-- `d|ℛ*_X` is the length metric of `g_X` (l.7565). -/
  edist_eq : ∀ a b : R, edist (ι a) (ι b) = riemannianEDistOf g a b
  /-- (b) with `ℛ*_X`: `ℛ = ℛ*_X × (-T_∞, 0)`. -/
  regular_iff : ∀ (t : L.limit.times) (y : L.flow.Slice t),
    (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.slice t y ∈ range ι
  /-- (b) with `ℛ*_X`: curves of constant `X`-coordinate in `ℛ` are integral curves of `∂_𝔱`. -/
  worldline : ∀ (γ : ℝ → L.flow.regularPart) (x : X), x ∈ range ι →
    (∀ (s : ℝ) (hs : s ∈ L.limit.times),
      (γ s : L.flow.SpaceTime) = ⟨⟨s, hs⟩, (Sm.slice ⟨s, hs⟩).symm x⟩) →
    L.regSpacetime.IsWorldlineOn γ L.limit.times
  /-- (c) with `ℛ*_X`: chart slice maps lift to `ℛ*_X` as local isometries `g'_s → g_X`. -/
  regular_metric : ∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → R,
    (∀ y, ι (ψ y) = Sm.slice (φ (y, s)).val.time (φ (y, s)).val.point) ∧
    ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf (φ.metric s) a b = riemannianEDistOf g (ψ a) (ψ b)

attribute [instance] Box216Star.metric Box216Star.measurable Box216Star.borel
  Box216Star.topology Box216Star.charted Box216Star.smooth Box216Star.t2 Box216Star.sigmaCompact

/-- **Claim 22.9(d) for an identification**: the map `(x, t) ↦ φ_t⁻¹(x)` is a homeomorphism
from `X × (-T_∞, 0)` (product topology) onto `𝒳_{<0}` with its natural topology. -/
def Box216ProductTopology {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    {L : NoncollapsedRFLimit n Y₀ τ₀ Tinf} (S : Box216Star L) : Prop :=
  ∃ h : S.X × L.limit.times ≃ₜ L.flow.SpaceTime,
    ∀ p : S.X × L.limit.times, h p = ⟨p.2, (S.Sm.slice p.2).symm p.1⟩

/-! ## Children -/

/-- **Child: the static identification for `T_∞ = ∞`, from Thm 15.60 on every window, glued and
transported through the bridge.** Source: l.7562–7566 ("We may now apply Theorem 15.60 and
obtain that `𝒳_{<0}` is static … an open subset `ℛ*_X` …"). *Content:* for `L` with `T_∞ = ∞`,
any limit-row slab limit `R` of rows with tolerances `→ 0`, identified with `L` by `ι`, with
`Ric = 0` on `ℛ` of `L`, whose regular part satisfies the four conclusions of Thm 15.60 at
`Δ = 4` on every window `(a, 0)` (as `thm1560_of_rowBridge` delivers), gives `Box216Star L`.
*Why true:* (i) the static charts `c_a` of the windows `(a, 0)` are fields of `∂_𝔱`-worldlines;
worldlines through `ℛ_{-1}` are unique, so for `a < a' < -1` the chart `c_{a'}` is the
restriction of `c_a` after the identification of the time-`(-1)` slices; their union is one
static Ricci-flat chart `ℛ_{<0} = M_∞ × (-∞, 0)`, `g_t = g_∞`. (ii) By the completion property
each slice `𝒳_t`, `t < 0`, is the completion of `(M_∞, d_{g_∞})` through `c_t`; set
`X := 𝒳_{-1}` and `φ_t :=` the isometric extension of `c_{-1} ∘ c_t⁻¹`. (iii) Time invariance of
the kernels: by `eq_K_dt_invariant` in the static chart, `K(c(p, t₁); c(q, t₀))` depends only on
`t₁ - t₀`; `ν_{x;s}(𝒮_s) = 0` (Thm 15.28(b), `Δ ≥ 3`) and the density of `ℛ_t` extend this to
`(φ_s)_* ν_{x;s} = ν'_{φ_t x; t - s}`, which defines the static model. (iv) `ℛ*_X := φ_{-1}(ℛ_{-1})`
with `g_X := g_∞`: open and dense (Thm 15.28(b) and full support), `d|ℛ*_X = d_{g_X}` (Thm
15.28(c), `Δ ≥ 4`, i.e. the completion property), (b) and (c) by construction. (v) The flow
isometry `ι.iso` of `R` restricted to `(-T_∞, 0) = (-∞, 0)` onto `L.flow` carries kernels,
regular charts (`RegularChart.mapFlowIsometry`) and their metrics, so composing `φ_t` with
`(ι.iso.slice t)⁻¹` gives the same structure for `L`. -/
def Box216BridgeStarStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤) {Y : ℝ}
    (Z : ℕ → LimitRow.{0} (EuclideanSpace ℝ (Fin n)) Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → RowBridgeIdentification L R →
      L.regSpacetime.IsRicciFlat →
      (∀ a : ℝ, a < 0 → Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) ∧
        Thm1560KernelIdentity R.flow a ∧
        ∃ c : R.flow.RegularChart, Thm1560StaticChart R.flow a c ∧ Thm1560Completion R.flow c) →
      Nonempty (Box216Star L)

/-- **Child: the static identification for `T_∞ < ∞`, over the frozen finite bridge.** Source:
the same l.7535–7566, for finite `T_∞` (Thm 2.16 is stated for `T_∞ ∈ (0, ∞]`). *Content:*
given the finite bridge `NoncollapsedRFLimitRowBridgeFiniteStatement n`, every `L` with
`T_∞ < ∞` and `Ric = 0` on `ℛ` has a `Box216Star L`. *Why true:* for `1 < S < T_∞` the finite
bridge gives rows with windows of length `S' ∈ (S, T_∞)` and a limit over `(-S, 0]`
(`IsLimitRowSlabLimitOn`) identified with `L` on `(-S, 0)`. The Claim at l.7536–7560 holds on
compact subintervals of `(-S, 0)` (its proof uses only `Prop_improved_L2` on
`[T₁', T₂'] ⊂ (-T_∞, 0)`), so the proof of Thm 15.60 (a sibling over `IsLimitRowSlabLimitOn`,
not frozen in the repository) gives static charts on the windows `(a, 0)`, `a > -S`. The
identifications for different `S` agree on common times (uniqueness of worldlines, as in
`Box216BridgeStarStatement`), so letting `S ↗ T_∞` and arguing as there gives the structure on
`(-T_∞, 0)`. For `T_∞ ≤ 1` the bridge is vacuous; apply the argument to the parabolic rescaling
of `L` by `λ⁻² > T_∞⁻¹` (the hypothesis `Ric = 0` and the conclusion are scale invariant, with
`X` rescaled by `λ`). -/
def Box216FiniteStarStatement : Prop :=
  ∀ {n : ℕ} [NeZero n], NoncollapsedRFLimitRowBridgeFiniteStatement n →
    ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf), Tinf ≠ ⊤ →
      L.regSpacetime.IsRicciFlat → Nonempty (Box216Star L)

/-- **Child: Claim 22.9(a), from Lemma 22.2 (box #11).** Source: l.7575–7586 and its proof
l.7597 ("applying Lemma 22.2 to spacetime curves of the form `t ↦ x(t)`, which have zero
`𝓛`-length … The second part follows from the first part via a limit argument"). *Content:*
the field `claim_22_9a` of `Thm216Witness` for the identification `S`, with `ℛ*_X` (as in the
source). *Why true:* for `x ∈ ℛ_t` the curve `γ(σ) = φ_σ⁻¹ φ_t x` lies in `ℛ` (`regular_iff`)
and is a worldline (`worldline`); `Ric = 0` gives `R = 0`, so `𝓛 = Λ = 0` and the radicand
`1 - 𝒩_x(t - s) ≥ 1` (`𝒩 ≤ 0`). Box #11 at `ε/2` (`T_∞ + s ≥ ε` gives `ε/2 - s < T_∞`) gives
(22.4) as stated and (22.5′) `|B(x(s), r) ∩ ℛ_s| ≥ c e^{𝒩} rⁿ`; `φ_s` maps `B(x(s), r)` onto
`B(φ_t x, r)` and `ℛ_s` onto `ℛ*_X` isometrically for `g_s`, `g_X` (`regular_metric`), so the
volumes agree. For `x ∈ 𝒳_t ∖ ℛ_t`, approximate by `x_k ∈ ℛ_t` (dense): `d_{W_1}(ν_{x_k;s},
ν_{x;s}) ≤ d_t(x_k, x)`, `𝒩_{x_k}(t - s) → 𝒩_x(t - s)` (Bamler I, Thm 5.9 passed to the limit),
and the volume of `B(φ_t x, r)` is at least that of `B(φ_t x_k, r - d(x_k, x))`. -/
def Box216Claim229aStatement : Prop :=
  BamStructBoxes.bamStruct_lemma_22_2_worldline_Statement →
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    L.regSpacetime.IsRicciFlat → ∀ S : Box216Star L,
    ∀ ε > (0 : ℝ), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (s t : L.limit.times) (hst : s < t), ENNReal.ofReal (ε - s) ≤ Tinf →
      ∀ x : L.flow.Slice t,
        ProbabilityMeasure.wassersteinOne
            (⟨Measure.dirac ((S.Sm.slice s).symm (S.Sm.slice t x)), inferInstance⟩ :
              ProbabilityMeasure (L.flow.Slice s))
            (L.flow.kernelProbability s t hst.le x) ≤
          ENNReal.ofReal (C * Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) *
            Real.sqrt ((t : ℝ) - s)) ∧
        ENNReal.ofReal (c * Real.exp (L.nash t x ((t : ℝ) - s)) *
            (C * Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) * Real.sqrt ((t : ℝ) - s)) ^ n) ≤
          riemannianVolumeMeasure (𝓡 n) S.R S.g (S.ι ⁻¹' ball (S.Sm.slice t x)
            (C * Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) * Real.sqrt ((t : ℝ) - s)))

/-- **Child: Claim 22.9(b) with the upper bound of l.7567.** Source: l.7567–7570 (Bamler I,
`HKThmUpperVolBound`: `|B(x, r) ∩ ℛ*_X| < κ₂ rⁿ`) and Claim 22.9(b), l.7587–7588
(`|B(x, r) ∩ ℛ*_X| > κ₁ rⁿ`). *Content:* clause 4 of Definition 2.15 for `ℛ*_X`. *Why true:*
the upper bound passes the heat-kernel upper volume bound of the rows (uniform on compact sets
by the noncollapsing (2.13)) to the limit through the smooth convergence on `ℛ`, `ℛ_t ≅ ℛ*_X`;
the lower bound follows from Claim 22.9(a) with `t - s = r²` (small `r` suffice, then a compact
covering argument), since `𝒩_x(r²) ≥ -Y'` on compact sets. Decreasing `κ₁` gives `κ₁ < κ₂`. -/
def Box216VolumeBoundsStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    L.regSpacetime.IsRicciFlat → ∀ S : Box216Star L,
    ∀ K : Set S.X, IsCompact K → ∀ D : ℝ, ∃ κ₁ κ₂ : ℝ, 0 < κ₁ ∧ κ₁ < κ₂ ∧
      ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < D →
        ENNReal.ofReal (κ₁ * r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) <
            riemannianVolumeMeasure (𝓡 n) S.R S.g (S.ι ⁻¹' ball x r) ∧
          riemannianVolumeMeasure (𝓡 n) S.R S.g (S.ι ⁻¹' ball x r) <
            ENNReal.ofReal (κ₂ * r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))

/-- **Child: Claim 22.9(d).** Source: l.7593–7594 and l.7601 ("a direct consequence of
Assertion (c)"). *Content:* the natural topology on `𝒳_{<0}` is the product topology of
`X × (-T_∞, 0)` (`Box216ProductTopology`). *Why true:* by Claim 22.9(c) the `P*`-parabolic
neighbourhoods are sandwiched between products `B(x, r ∓ C√(T⁻ + T⁺)) × [t - T⁻, t + T⁺]`,
so the two neighbourhood bases are mutually cofinal; (c) itself follows from (a) and the lower
entropy bound on `P*`-neighbourhoods (`Prop_NN_variation_bound`, `Lem_conv_P_star`). -/
def Box216ProductTopologyStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    L.regSpacetime.IsRicciFlat → ∀ S : Box216Star L, Box216ProductTopology S

/-- **Child: `eq_dim_SS_star`, `dim_𝓜 (X ∖ ℛ*_X) ≤ n - 4`.** Source: l.7603–7606 ("Claim
22.9(c) and Theorem 15.28 imply …"). *Why true:* by Thm 15.28(a) (`Thm1528CoverStatement`,
`Δ = 4`, Assumption 15.6 by `Cor_working_ass_holds`) `𝒮* ∩ P*(x_∞; A, -T)` is covered by
`N ≤ C r^{-n-2+4-ε}` parabolic balls `P*(x'_i; r)`; by Claim 22.9(c) each is contained in
`B(x'_i, C r) × [t_i - r², t_i + r²]`, and a time slice of such a cover gives a cover of
`(X ∖ ℛ*_X) ∩ K` by `≲ N r²` balls of radius `C r` (a time interval of length `≳ 1` is covered by
`r^{-2}` intervals of length `r²`, and `𝒮* = (X ∖ ℛ*_X) × (-T_∞, 0)` by (b)); thus
`N(r) ≤ C r^{-(n - 4) - ε}`. For `n < 4` the bound says `X ∖ ℛ*_X` is locally empty. -/
def Box216MinkowskiStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    L.regSpacetime.IsRicciFlat → ∀ S : Box216Star L,
    HasMinkowskiDimLE (range S.ι)ᶜ ((n : ℝ) - 4)

/-- **Child: smoothness of weak solutions (removable singularities for bounded heat
solutions).** Source: l.7621–7622 ("Due to (`eq_dim_SS_star`) such solutions are local weak
solutions to the corresponding equation, so therefore they are smooth"). *Content:* on an open
`U ⊆ ℝⁿ` with a smooth (time-independent) metric `g`, a bounded function `u` that is smooth and
solves `∂_t u = Δ_g u` on `(a, b) × (U ∖ S)`, where `S` is closed with `dim_𝓜 S ≤ n - 4`,
agrees there with a smooth solution on `(a, b) × U`. *Why true:* with cutoffs `η_r` equal to
`1` off the `2r`-neighbourhood of `S`, `0` on the `r`-neighbourhood, `|∇η_r| ≤ C/r`,
`|∇²η_r| ≤ C/r²`, the error terms in `∫∫ u (∂_t + Δ_g)(η_r ψ)` are `≤ C r^{-2} |B_{2r}(S) ∩ K|
≤ C r^{-2} r^{4 - ε} → 0`; so `u` is a bounded distributional solution on `(a, b) × U`, hence
smooth by parabolic hypoellipticity, and it solves the equation on `U` by continuity and the
density of `U ∖ S` (`S` has empty interior). For `n < 4`, `S` is locally empty. The conjugate
heat equation on a Ricci-flat static flow is the backward heat equation (`R = 0`), covered by
`t ↦ -t`. -/
def Box216RemovableHeatStatement (n : ℕ) : Prop :=
  ∀ (g : SmoothRiemannianMetric (𝓡 n) (EuclideanSpace ℝ (Fin n)))
    (U S : Set (EuclideanSpace ℝ (Fin n))) (a b : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U → IsClosed S → HasMinkowskiDimLE S ((n : ℝ) - 4) →
    (∃ M : ℝ, ∀ t ∈ Ioo a b, ∀ x ∈ U \ S, |u t x| ≤ M) →
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2) (Ioo a b ×ˢ (U \ S)) →
    (∀ t ∈ Ioo a b, ∀ x ∈ U \ S,
      DifferentialGeometry.Analysis.Parabolic.heatOperator (fun _ => g) u t x = 0) →
    ∃ v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => v p.1 p.2) (Ioo a b ×ˢ U) ∧
      (∀ t ∈ Ioo a b, ∀ x ∈ U \ S, v t x = u t x) ∧
      ∀ t ∈ Ioo a b, ∀ x ∈ U,
        DifferentialGeometry.Analysis.Parabolic.heatOperator (fun _ => g) v t x = 0

/-- **Child: Claim 22.10, `ℛ*_X = ℛ_X`.** Source: l.7609–7623. *Content:* every regular point of
`(X, d)` (Definition 2.15: in the image of an open local isometry from a Riemannian
`n`-manifold) lies in `ℛ*_X`, given removability, Claim 22.9(d) and `eq_dim_SS_star`. *Why
true:* by Claim 22.9(d) the Ricci flow spacetime structure of `ℛ = ℛ*_X × (-T_∞, 0)` extends,
static, to `ℛ' = ℛ_X × (-T_∞, 0)`, open in `𝒳_{<0}` (`g_X` extends smoothly to `ℛ_X` by
Myers–Steenrod for the local isometries of Definition 2.15). `ℛ'` is a regular part of `𝒳`
(so `ℛ' = ℛ` by maximality) once bounded heat flows and conjugate heat kernels of `𝒳` are smooth
on `ℛ'`. On `ℛ` they are smooth and bounded (`Lem_limit_HK_bound`(a)); in charts of `ℛ_X` the
set `ℛ_X ∖ ℛ*_X` is closed with `dim_𝓜 ≤ n - 4`, so the removability child extends them
smoothly. -/
def Box216RegularExtensionStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    L.regSpacetime.IsRicciFlat → ∀ S : Box216Star L,
    Box216RemovableHeatStatement n → Box216ProductTopology S →
    HasMinkowskiDimLE (range S.ι)ᶜ ((n : ℝ) - 4) →
    ∀ x : S.X, IsRegularPoint (EuclideanSpace ℝ (Fin n)) x → x ∈ range S.ι

/-- **Child: a complete space with a dense open Riemannian part whose length metric is the
restriction of `d` is a length space** (clause 1 of Definition 2.15 for `X`). Source: implicit in
l.7606 ("thus `(X, d)` is a singular space"). *Why true:* for `a, b ∈ R` and `δ > 0` a curve in
`R` of `g`-length `< d_g(a, b) + δ` maps under `ι` to a path of `d`-length at most its `g`-length
(partition sums of `d ∘ ι = d_g` are bounded by the `g`-lengths of the pieces). For `x, y ∈ X`
choose `a_k → x`, `b_k → y` in `ι(R)` with `d(a_k, a_{k+1}) < 2^{-k} δ`, concatenate the
corresponding near-minimal paths and close them up at `x` and `y` by completeness; the length is
`< d(x, y) + 4δ`. -/
def Box216LengthSpaceStatement : Prop :=
  ∀ (n : ℕ) (X : Type) [MetricSpace X] [CompleteSpace X] (R : Type) [TopologicalSpace R]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) R] [IsManifold (𝓡 n) ∞ R] [T2Space R]
    (g : SmoothRiemannianMetric (𝓡 n) R) (ι : R → X),
    IsOpenEmbedding ι → DenseRange ι → (∀ a b, edist (ι a) (ι b) = riemannianEDistOf g a b) →
    IsLengthSpace X

/-- **Child: Theorem 2.46 (`Thm_dim4_intro`, l.1144–1146), a cited outside input.** *Content:*
for `n = 4`, the singular space `(X, d)` of Theorem 2.16 is the length space of a smooth
4-orbifold with isolated singularities whose regular part is `ℛ_X`, in the chart form
`IsIsolatedOrbifold4`. *Why true:* Bamler III, Thm 2.46, proved in the paper from
`dim_𝓜 𝒮_X ≤ 0`, tangent cones `ℝ⁴/Γ` (Thm 2.16(e), Cheeger–Naber type ε-regularity in
codimension 4) and the removability of isolated orbifold points for Ricci-flat metrics. The
hypothesis `hss` makes `ℛ*_X` the full regular part. -/
def Box216Thm246Statement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    L.regSpacetime.IsRicciFlat → ∀ S : Box216Star L,
    SingularSpaceStructure (EuclideanSpace ℝ (Fin n)) S.X S.R S.g S.ι →
    n = 4 → IsIsolatedOrbifold4 S.X (range S.ι)

/-! ## Glue -/

/-- `X` is complete: it is isometric to a slice of a metric flow. -/
theorem Box216Star.completeSpace {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    {L : NoncollapsedRFLimit n Y₀ τ₀ Tinf} (S : Box216Star L) : CompleteSpace S.X := by
  obtain ⟨t, ht, -⟩ := L.nontrivial
  exact (S.Sm.slice ⟨t, ht⟩).symm.completeSpace

/-- **The singular space structure on `(X, d)` with regular part `ℛ*_X`**, from the children. -/
theorem Box216Star.singularSpaceStructure {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    {L : NoncollapsedRFLimit n Y₀ τ₀ Tinf} (hRic : L.regSpacetime.IsRicciFlat)
    (S : Box216Star L) (h229b : Box216VolumeBoundsStatement)
    (h229d : Box216ProductTopologyStatement) (hMink : Box216MinkowskiStatement)
    (hRem : Box216RemovableHeatStatement n) (hExt : Box216RegularExtensionStatement)
    (hLen : Box216LengthSpaceStatement) :
    SingularSpaceStructure (EuclideanSpace ℝ (Fin n)) S.X S.R S.g S.ι := by
  have hc : CompleteSpace S.X := S.completeSpace
  exact
    { complete := hc
      isLengthSpace := hLen n S.X S.R S.g S.ι S.isOpenEmbedding S.denseRange S.edist_eq
      isOpenEmbedding := S.isOpenEmbedding
      regular_subset_range := hExt L hRic S hRem (h229d L hRic S) (hMink L hRic S)
      denseRange := S.denseRange
      edist_eq := S.edist_eq
      volume_bounds := h229b L hRic S }

/-- **The witness of Theorem 2.16 from the static identification**, over the children. -/
theorem thm216Witness_of_star {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    {L : NoncollapsedRFLimit n Y₀ τ₀ Tinf} (hRic : L.regSpacetime.IsRicciFlat)
    (S : Box216Star L)
    (h222 : BamStructBoxes.bamStruct_lemma_22_2_worldline_Statement)
    (h229a : Box216Claim229aStatement) (h229b : Box216VolumeBoundsStatement)
    (h229d : Box216ProductTopologyStatement) (hMink : Box216MinkowskiStatement)
    (hRem : Box216RemovableHeatStatement n) (hExt : Box216RegularExtensionStatement)
    (hLen : Box216LengthSpaceStatement) (h246 : Box216Thm246Statement) :
    Nonempty (Thm216Witness L) := by
  have hss := S.singularSpaceStructure hRic h229b h229d hMink hRem hExt hLen
  exact ⟨
    { X := S.X
      Sm := S.Sm
      model_unique := fun S' hS' τ hτ h0 => staticModel_measure_eq_of_slice_eq S.Sm S' hS' τ hτ h0
      reg := ⟨S.R, S.g, S.ι, hss⟩
      regular_iff := S.regular_iff
      worldline := S.worldline
      regular_metric := S.regular_metric
      minkowski := hMink L hRic S
      orbifold := h246 L hRic S hss
      claim_22_9a := h229a h222 L hRic S }⟩

/-- **The static identification for every `T_∞`**, over the bridge, Thm 15.60 and the two
static-identification children. For `T_∞ = ∞`: the bridge (Lem 19.1), Thm 15.60 at `Δ = 4` on
every window through `thm1560_of_rowBridge`, then `Box216BridgeStarStatement`. For `T_∞ < ∞`:
`Box216FiniteStarStatement` over the finite bridge. -/
theorem box216Star_of_children
    (hTS : ∀ (n : ℕ) [NeZero n], RowBridgeTimeShiftStatement n)
    (hEnt : ∀ (n : ℕ) [NeZero n], RowBridgeEntropyStatement n)
    (hLim : ∀ (n : ℕ) [NeZero n], RowBridgeLimitStatement n)
    (hEnergy : ∀ (n : ℕ) [NeZero n], RowBridgeRicciEnergyStatement n)
    (hFinBridge : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRowBridgeFiniteStatement n)
    (h1560Ric : ∀ n : ℕ, Thm1560RicciFlatStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1560K : ∀ n : ℕ, Thm1560KernelIdentityStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1527 : ∀ (n : ℕ) [NeZero n], Lem1527Statement.{0, 0} n 4)
    (h1560W : ∀ n : ℕ, Thm1560WorldlineStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (h1560S : ∀ n : ℕ, Thm1560StaticChartStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1560X : ∀ n : ℕ, Thm1560CompletionStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 4)
    (hBridgeStar : Box216BridgeStarStatement) (hFinStar : Box216FiniteStarStatement)
    {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hRic : L.regSpacetime.IsRicciFlat) : Nonempty (Box216Star L) := by
  rcases eq_or_ne Tinf ⊤ with rfl | hT
  · obtain ⟨t', x', hconv, Y, σ, ε, hε, hwin, hent, hσ, hεt, φ, R, C, hZ, hW, ⟨ι⟩⟩ :=
      noncollapsedRFLimitRowBridge_of_children (hTS n) (hEnt n) (hLim n) Y₀ τ₀ L
    have h1560 : Thm1560Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
      thm1560_of_children (h1560Ric n) (h1560K n) (h1527 n) (h1560W n) (h1560S n) (h1560X n)
    refine hBridgeStar L (L.bridgeRows Y σ t' x' ε hε hwin hent) hεt φ R C hZ ι hRic ?_
    intro a ha
    obtain ⟨h1, h2, h3⟩ := thm1560_of_rowBridge h1560 (hcsr n) (hEnergy n) L t' x' hconv Y σ ε
      hε hwin hent hσ hεt φ R C hZ hW hRic a ha
    obtain ⟨c, hc, hcomp⟩ := h3 (by norm_num)
    exact ⟨h1, h2, c, hc, hcomp le_rfl⟩
  · exact hFinStar (hFinBridge n) L hT hRic

/-- **ConeALE box #1, `bamStruct_thm_2_16`, over named children** (Bamler III, Thm 2.16 with
Thm 2.46 and Claim 22.9(a)). -/
theorem bamStruct_thm_2_16_of_children
    (hTS : ∀ (n : ℕ) [NeZero n], RowBridgeTimeShiftStatement n)
    (hEnt : ∀ (n : ℕ) [NeZero n], RowBridgeEntropyStatement n)
    (hLim : ∀ (n : ℕ) [NeZero n], RowBridgeLimitStatement n)
    (hEnergy : ∀ (n : ℕ) [NeZero n], RowBridgeRicciEnergyStatement n)
    (hFinBridge : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRowBridgeFiniteStatement n)
    (h1560Ric : ∀ n : ℕ, Thm1560RicciFlatStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1560K : ∀ n : ℕ, Thm1560KernelIdentityStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1527 : ∀ (n : ℕ) [NeZero n], Lem1527Statement.{0, 0} n 4)
    (h1560W : ∀ n : ℕ, Thm1560WorldlineStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (h1560S : ∀ n : ℕ, Thm1560StaticChartStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1560X : ∀ n : ℕ, Thm1560CompletionStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 4)
    (hBridgeStar : Box216BridgeStarStatement) (hFinStar : Box216FiniteStarStatement)
    (h222 : BamStructBoxes.bamStruct_lemma_22_2_worldline_Statement)
    (h229a : Box216Claim229aStatement) (h229b : Box216VolumeBoundsStatement)
    (h229d : Box216ProductTopologyStatement) (hMink : Box216MinkowskiStatement)
    (hRem : ∀ (n : ℕ) [NeZero n], Box216RemovableHeatStatement n)
    (hExt : Box216RegularExtensionStatement)
    (hLen : Box216LengthSpaceStatement) (h246 : Box216Thm246Statement) :
    BamStructBoxes.bamStruct_thm_2_16_Statement := by
  intro n _ Y₀ τ₀ Tinf L hRic
  obtain ⟨S⟩ := box216Star_of_children hTS hEnt hLim hEnergy hFinBridge h1560Ric h1560K h1527
    h1560W h1560S h1560X hcsr hBridgeStar hFinStar L hRic
  obtain ⟨W⟩ := thm216Witness_of_star hRic S h222 h229a h229b h229d hMink (hRem n) hExt hLen h246
  exact ⟨W.Sm.isStatic, ⟨W⟩⟩

end RicciFlow.Bamler.Structure
