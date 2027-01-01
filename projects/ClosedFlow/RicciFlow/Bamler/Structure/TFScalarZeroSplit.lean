/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216eTFRicciFlatProof
import RicciFlow.Checks.ClaudeC.NoncollapsedRFLimitStatements001

/-! # The tangent-flow scalar-zero step of Theorems 2.16(e) and 2.18(e), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the claim in the proof of Theorem 2.16
(l.7537–7563; only `R = 0` on `ℛ` is used), assertion (e) of Theorem 2.16 (l.7644–7646) and the
end of the proof of Theorem 2.18 (l.7654–7661: "the scalar curvature on `ℛ_X` is locally
bounded; so blowups of `𝒳` have `R = 0` on the regular part").

Both frozen targets

* `Box216eTFScalarZeroStatement` (`Box216eTFRicciFlatProof.lean`), and
* `Box218TFScalarZeroStatement` (`Box218TFRicciFlatProof.lean`)

conclude `R ≡ 0` on every chart of the regular part of a tangent flow `Q|_{t<0}` of `𝒳` at
`y ∈ 𝒳_t`. Their common hypothesis is `NoncollapsedRFLimit.ScalarTightAt`: near the time of `y`,
`|R| ≤ C_ε` on the regular part outside a set of `ν_{y;s}`-mass `≤ ε`. Under `R ≡ 0` on `ℛ` it
holds with `C = 0` (proved here); under constant Nash entropy it is child (C4).

Children (open, each checked on paper below):

* (C1) `TFFDistZeroScalarFlatTransferStatement`: `𝔽`-distance `0` on every compact window
  transfers `R ≡ 0` from the regular part of a noncollapsed limit `L'` (over `(-∞, 0)`) to the
  regular part of `Q|_{t<0}` (the step J38 flagged as uncited).
* (C2) `TFDiagonalRowsScalarL1Statement`: the Addendum 2.7 diagonal of rescaled rows, with
  `∫∫ |R| dν → 0` on compact windows (the scale-invariant `L²` bound, Prop. `Prop_improved_L2`).
* (C3) `RowScalarL1ScalarFlatStatement`: Fatou and the positive density of `ν` on `ℛ`, through
  the smooth convergence of Theorem 2.5: rows with `∫∫ |R| dν → 0` have a scalar-flat `ℛ`.
* (C4) `Box218ScalarTightStatement`: constant Nash entropy gives `ScalarTightAt` everywhere
  (only for 2.18(e)).

Proved here: `isScalarFlatSpacetime_scalar_eq_zero`, `scalarTightAt_of_isScalarFlat`,
`tfScalarFlatAt_of_children` (the shared core), `box216eTFScalarZero_of_children`,
`box218TFScalarZero_of_children`. Theorem 2.5 (`bamStruct_thm_2_5_Statement`) is a binder.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open BamStructBoxes
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Vocabulary -/

/-- **`R ≡ 0` on a Ricci flow spacetime**: the scalar curvature of every chart metric vanishes
at every chart point (charts of dimension `0` are excluded, as in `IsRicciFlat`). -/
def IsScalarFlatSpacetime {I : Set ℝ} {𝓜 : Type*} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜) : Prop :=
  ∀ φ ∈ 𝓢.atlas, ∀ (hφ : φ.dim ≠ 0) (p : φ.Carrier × φ.times),
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) := ⟨by simpa using hφ⟩
    scalarCurv (I := 𝓡 φ.dim) (φ.metric p.2) p.1 = 0

/-- On a scalar-flat spacetime the pointwise scalar curvature `𝓢.scalar x` vanishes. -/
theorem isScalarFlatSpacetime_scalar_eq_zero {I : Set ℝ} {𝓜 : Type*} [TopologicalSpace 𝓜]
    {𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜} (h : IsScalarFlatSpacetime 𝓢) (x : 𝓜) :
    𝓢.scalar x = 0 := by
  unfold RicciFlow.Geometry.RicciFlowSpacetime.scalar
  split_ifs with hd
  · exact h _ (𝓢.chartAt_mem_atlas x) hd _
  · rfl

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

open scoped Classical in
/-- **`∫_a^b ∫_{M_i} |R_{g_{i,s}}| dμ_{i,s} ds`** for the `i`-th row (in `[0, ∞]`; the inner
integral is `0` at times `s ∉ (-T_i, 0)`). Since `T_i → T_∞`, for a window `[a, b] ⊂ (-T_∞, 0)`
the junk branch is eventually unused. -/
def NoncollapsedRFLimit.rowScalarL1 (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (a b : ℝ)
    (i : ℕ) : ℝ≥0∞ :=
  ∫⁻ s in Icc a b,
    if h : s ∈ limitTimes (L.toSmoothSeq.T i) then
      ∫⁻ x : (L.toSmoothSeq.rowFlow i).Slice ⟨s, h⟩,
        have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by
          simpa using NeZero.ne n⟩
        ENNReal.ofReal |scalarCurv (I := 𝓡 n) (L.g i s) (show L.toSmoothSeq.M i from x)|
        ∂((L.toSmoothSeq.μ i).probability ⟨s, h⟩ : Measure _)
    else 0

/-- **Rows with `∫∫ |R| dμ → 0`**: on every compact window `[a, b] ⊂ (-T_∞, 0)` the row
integrals `∫_a^b ∫_{M_i} |R| dμ_{i,s} ds` tend to `0`. -/
def NoncollapsedRFLimit.RowScalarL1Null (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) : Prop :=
  ∀ a b : ℝ, a < b → ENNReal.ofReal (-a) < Tinf → b < 0 →
    Tendsto (L.rowScalarL1 a b) atTop (𝓝 0)

/-- **`R` is tightly bounded on `ℛ` near `y ∈ 𝒳_t`**: there is `δ > 0` such that for every
`ε > 0` there is `C` with `ν_{y;s}({z ∈ ℛ_s : |R(z)| > C}) ≤ ε` for all `s ∈ (t - δ, t]`. -/
def NoncollapsedRFLimit.ScalarTightAt (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t : L.limit.times) (y : L.flow.Slice t) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
    ∀ (s : L.limit.times) (hst : s ≤ t), (t : ℝ) - δ < s →
      L.flow.kernel s t hst y
          {z | ∃ hz : (⟨s, z⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart,
            C < |L.regSpacetime.scalar ⟨⟨s, z⟩, hz⟩|} ≤ ENNReal.ofReal ε

/-- **`R ≡ 0` on the regular part of every tangent flow of `𝒳` at `y ∈ 𝒳_t`** (fully defined,
future continuous, `H_n`-concentrated, along scales `λ_k → ∞`): the common conclusion of
`Box216eTFScalarZeroStatement` and `Box218TFScalarZeroStatement`. -/
def NoncollapsedRFLimit.TFScalarFlatAt (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t : L.limit.times) (y : L.flow.Slice t) : Prop :=
  ∀ (lam : ℕ → ℝ≥0) [hlam : ∀ j, NeZero (lam j)],
    Tendsto (fun j => (lam j : ℝ)) atTop atTop →
    ∀ Q : MetricFlowPair.{0} (Iic (0 : ℝ)), @IsTangentFlowAlong _ L.flow t y Q lam hlam →
      Q.IsFullyDefinedOn (Iic 0) → Q.flow.IsFutureContinuous →
      Q.flow.IsHConcentrated (bamlerHn n) →
      ∀ (hconc : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow.IsHConcentrated
          (bamlerHn n))
        (hI : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times.OrdConnected)
        (hIn : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times.Nontrivial),
        IsScalarFlatSpacetime (hconc.regularPartSpacetime hI hIn)

/-! ## The children -/

/-- **(C1) `𝔽`-distance `0` transfers `R ≡ 0` to the regular part of `Q|_{t<0}`.** Let `L'` be
a noncollapsed `𝔽`-limit over `(-∞, 0)` and `Q` a fully defined, future continuous,
`H_n`-concentrated pair over `(-∞, 0]` with `d_𝔽(L'|_{[a,b]}, Q|_{[a,b]}) = 0` for all
`a < b < 0`. If `R ≡ 0` on the regular part of `L'`, then `R ≡ 0` on the regular part of
`Q|_{t<0}`.
*Bamler II facts needed* (library `synthflow31-arxiv-2.tex`, line numbers checked there):
(a) `𝔽^J_I` is a metric space (Theorem `Thm_IF_metric_space`, l.3006; classes as at l.2883),
so `d_𝔽 = 0` on `[a, b]` gives an almost always isometry of the pairs over `[a, b]` (definition
at l.2875: a flow isometry off a null set of times carrying `μ¹_t` to `μ²_t`);
(b) Theorem `Thm_extend_isometry` (l.2470): a flow isometry between `H`-concentrated flows over
`I'` extends uniquely to the times of `cl(I')^-` at which both flows are future continuous with
`supp 𝒳^j_t = 𝒳^j_t` — here every time of `[a, b]` (both pairs are future continuous and of full
support), so the windows give a flow isometry `Q_{<0} ≅ 𝒳'_{<0}`;
(c) NOT YET LOCATED as a numbered statement: a flow isometry maps regular points
(Definition `Def_regular_pt`, l.4951, whose conditions (1)–(4) are intrinsic to the flow) to
regular points and is an isometry of the Ricci flow spacetime structures on `ℛ`
(subsection `subsec_reg_part`, l.4947; the structure is canonical, l.149). Then `R ≡ 0`
transfers chart by chart.
*Why true:* (a)+(b)+(c); this is the step J38 marked uncited. -/
def TFFDistZeroScalarFlatTransferStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀' τ₀' : ℝ} (L' : NoncollapsedRFLimit n Y₀' τ₀' ⊤)
    (Q : MetricFlowPair.{0} (Iic (0 : ℝ))),
    Q.IsFullyDefinedOn (Iic 0) → Q.flow.IsFutureContinuous →
    Q.flow.IsHConcentrated (bamlerHn n) →
    (∀ a b : ℝ, a < b → ∀ hb : b < 0,
      MetricFlowPair.fDistance
        (L'.limit.restrict (Icc_subset_limitTimes_top (a := a) hb))
        (Q.restrict (Icc_subset_Iic_zero (a := a) hb)) ∅ = 0) →
    IsScalarFlatSpacetime L'.regSpacetime →
    ∀ (hconc : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow.IsHConcentrated
        (bamlerHn n))
      (hI : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times.OrdConnected)
      (hIn : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times.Nontrivial),
      IsScalarFlatSpacetime (hconc.regularPartSpacetime hI hIn)

/-- **(C2) The Addendum 2.7 diagonal with `∫∫ |R| dν → 0`.** Assume Theorem 2.5. If `R` is
tightly bounded on `ℛ` near `y ∈ 𝒳_t` (`ScalarTightAt`) and `Q` is a fully defined, future
continuous, `H_n`-concentrated tangent flow of `𝒳` at `y` along `λ_k → ∞`, there is a
noncollapsed `𝔽`-limit `L'` over `(-∞, 0)` at `𝔽`-distance `0` from `Q` on every window
`[a, b] ⊂ (-∞, 0)` whose rows satisfy `∫_a^b ∫ |R| dμ → 0` (`RowScalarL1Null`).
*Source:* the construction in the proof of Addendum 2.7 (rows `(M_{i_k}, λ_k² g_{i_k}(t +
λ_k^{-2} ·))` based at `y_{i_k} → y`); the estimate is the claim of the proof of Theorem 2.16,
l.7537–7552, with `R = 0` on `ℛ` replaced by `|R| ≤ C_ε` off mass `ε`.
*Why true:* for fixed `k`, `ν_{y;s}(𝒮_s) = 0` and inner regularity give a compact `K ⊂ ℛ` over
the window `t + λ_k^{-2}[T'_1, T'_2]` with `|R| ≤ C_{ε_k}` on `K` and complementary mass
`≤ 2ε_k`; by Theorem 2.5, for `i ≥ i_k` the rows have `|R| ≤ C_{ε_k} + 1` on the image of `K`,
of mass `≥ 1 - 3ε_k`. After rescaling `|R| ≤ (C_{ε_k} + 1) λ_k^{-2}` there; choosing
`ε_k → 0` with `C_{ε_k} ≤ λ_k`, Cauchy–Schwarz against the scale-invariant bound
`∫∫ R² dν ≤ C` (`Prop_improved_L2`) gives `∫∫ |R| dν → 0`. -/
def TFDiagonalRowsScalarL1Statement : Prop :=
  bamStruct_thm_2_5_Statement →
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (t : L.limit.times) (y : L.flow.Slice t),
    L.ScalarTightAt t y →
    ∀ (lam : ℕ → ℝ≥0) [hlam : ∀ j, NeZero (lam j)],
      Tendsto (fun j => (lam j : ℝ)) atTop atTop →
      ∀ Q : MetricFlowPair.{0} (Iic (0 : ℝ)), @IsTangentFlowAlong _ L.flow t y Q lam hlam →
        Q.IsFullyDefinedOn (Iic 0) → Q.flow.IsFutureContinuous →
        Q.flow.IsHConcentrated (bamlerHn n) →
        ∃ (Y₀' τ₀' : ℝ) (L' : NoncollapsedRFLimit n Y₀' τ₀' ⊤),
          (∀ a b : ℝ, a < b → ∀ hb : b < 0,
            MetricFlowPair.fDistance
              (L'.limit.restrict (Icc_subset_limitTimes_top (a := a) hb))
              (Q.restrict (Icc_subset_Iic_zero (a := a) hb)) ∅ = 0) ∧
          L'.RowScalarL1Null

/-- **(C3) Fatou on `ℛ`: rows with `∫∫ |R| dμ → 0` have a scalar-flat regular part.** Assume
Theorem 2.5. For a noncollapsed `𝔽`-limit whose rows satisfy `RowScalarL1Null`, `R ≡ 0` on every
chart of `ℛ`.
*Source:* l.7548–7563 and Theorem 2.5 (smooth convergence on `ℛ`).
*Why true:* near a chart point of `ℛ`, Theorem 2.5 gives diffeomorphisms onto open subsets of
the rows pulling `g_i` back to metrics converging smoothly to `g`, and the densities of `μ_i`
converging locally smoothly to the density of `μ_∞`, which is positive and continuous on `ℛ`.
Fatou gives `∫∫_{U × J} |R| dμ_∞ ≤ liminf ∫∫ |R_i| dμ_i = 0`, so `R = 0` on `U × J`; every
chart point lies in such a set, and `R` is continuous in the chart's smooth Ricci flow. -/
def RowScalarL1ScalarFlatStatement : Prop :=
  bamStruct_thm_2_5_Statement →
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    L.RowScalarL1Null → IsScalarFlatSpacetime L.regSpacetime

/-- **(C4, Theorem 2.18 only) Constant Nash entropy gives `ScalarTightAt` at every point.** If
`𝒩_{x_∞}(τ) = W` on `(0, T_∞)`, then `R` is tightly bounded on `ℛ` near every `y ∈ 𝒳_t`.
*Source:* proof of Theorem 2.18, l.7654–7660: by self-similarity and `R ≥ -C`, `R ≥ 0` on `ℛ`;
the soliton identities (2.19) give `τ|∇f|² ≤ f - W`, so `f`, `|∇f|` and `R` are bounded on
bounded subsets of time-slices, uniformly for times in compact subintervals.
*Why true:* in the identification `𝒳_{<0} = X × (-T_∞, 0)` of Theorem 2.18, `0 ≤ R ≤ C(D)`
on `ℛ ∩ B(x_0, D)` for `s ∈ [t - δ, t]`; `H_n`-concentration bounds `Var(ν_{y;s}) ≤ H_n (t - s)`
and the `H_n`-centres of `y` stay in a bounded set, so `ν_{y;s}(X ∖ B(x_0, D)) ≤ ε` for `D`
large, uniformly in `s ∈ (t - δ, t]`. -/
def Box218ScalarTightStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (t : L.limit.times) (y : L.flow.Slice t), L.ScalarTightAt t y

/-! ## Proved glue -/

/-- **`R ≡ 0` on `ℛ` gives `ScalarTightAt` with `C = 0`**: the exceptional set is empty. -/
theorem scalarTightAt_of_isScalarFlat (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (h : IsScalarFlatSpacetime L.regSpacetime) (t : L.limit.times) (y : L.flow.Slice t) :
    L.ScalarTightAt t y := by
  refine ⟨1, one_pos, fun ε _ => ⟨0, fun s hst _ => ?_⟩⟩
  have hempty : {z : L.flow.Slice s | ∃ hz : (⟨s, z⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart,
      (0 : ℝ) < |L.regSpacetime.scalar ⟨⟨s, z⟩, hz⟩|} = ∅ := by
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
    intro hz
    rw [isScalarFlatSpacetime_scalar_eq_zero h, abs_zero]
    exact lt_irrefl 0
  rw [hempty, measure_empty]
  exact bot_le

/-- **The shared core over (C1)–(C3).** If `R` is tightly bounded on `ℛ` near `y ∈ 𝒳_t`, then
`R ≡ 0` on the regular part of every fully defined, future continuous, `H_n`-concentrated
tangent flow at `y`: (C2) gives the diagonal limit `L'` with `∫∫ |R| dν → 0`, (C3) makes `ℛ(L')`
scalar flat, and (C1) transfers this to `Q|_{t<0}`. -/
theorem tfScalarFlatAt_of_children (h25 : bamStruct_thm_2_5_Statement)
    (hT : TFFDistZeroScalarFlatTransferStatement) (hD : TFDiagonalRowsScalarL1Statement)
    (hF : RowScalarL1ScalarFlatStatement) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t : L.limit.times) (y : L.flow.Slice t) (hB : L.ScalarTightAt t y) :
    L.TFScalarFlatAt t y := by
  intro lam hlam hlim Q hQ hfd hfc hconcQ hconc hI hIn
  obtain ⟨Y₀', τ₀', L', hdist, hL1⟩ := hD h25 L t y hB lam hlim Q hQ hfd hfc hconcQ
  exact hT L' Q hfd hfc hconcQ hdist (hF h25 L' hL1) hconc hI hIn

/-- **`Box216eTFScalarZeroStatement` over (C1)–(C3) and Theorem 2.5.** `R ≡ 0` on `ℛ` gives
`ScalarTightAt` with `C = 0`; then the shared core. -/
theorem box216eTFScalarZero_of_children (h25 : bamStruct_thm_2_5_Statement)
    (hT : TFFDistZeroScalarFlatTransferStatement) (hD : TFDiagonalRowsScalarL1Statement)
    (hF : RowScalarL1ScalarFlatStatement) : Box216eTFScalarZeroStatement := by
  intro n _ Y₀ τ₀ Tinf L hR t y lam hlam hlim Q hQ hfd hfc hconcQ hconc hI hIn
  exact tfScalarFlatAt_of_children h25 hT hD hF L t y (scalarTightAt_of_isScalarFlat L hR t y)
    lam hlim Q hQ hfd hfc hconcQ hconc hI hIn

/-- **`Box218TFScalarZeroStatement` over (C1)–(C4) and Theorem 2.5.** Constant Nash entropy
gives `ScalarTightAt` (C4); then the shared core. -/
theorem box218TFScalarZero_of_children (h25 : bamStruct_thm_2_5_Statement)
    (hT : TFFDistZeroScalarFlatTransferStatement) (hD : TFDiagonalRowsScalarL1Statement)
    (hF : RowScalarL1ScalarFlatStatement) (hS : Box218ScalarTightStatement) :
    Box218TFScalarZeroStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW t y lam hlam hlim Q hQ hfd hfc hconcQ hconc hI hIn
  exact tfScalarFlatAt_of_children h25 hT hD hF L t y (hS L W hW t y)
    lam hlim Q hQ hfd hfc hconcQ hconc hI hIn

end RicciFlow.Bamler.Structure
