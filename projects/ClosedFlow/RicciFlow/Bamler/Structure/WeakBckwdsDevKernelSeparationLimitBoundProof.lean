/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeBaseKernelSeparationSlabProof
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.MeasureTheory.MetricVariance.Center
import RicciFlow.MeasureTheory.MetricVariance.FirstMoment

/-! # (KS-L2) over integrability, a centre bound and a centre-distance lower bound (job J618)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 and 7244–7277.

Target: (KS-L2) `WeakBckwdsDevKernelSeparationLimitBoundStatement`
(`WeakBckwdsDevStaticConeBaseKernelSeparationSlabProof.lean`).

**Truth check.** `WeakBckwdsDevLimitKernelSeparates` asks for `LipschitzWith 1 h` on the slice
type `Rl.flow.Slice s`, whose metric is the field `MetricFlow.metric`: the limit's own slice
metric `d_s`, not `d_g` on `ℛ`. Distance functions of `d_s` are therefore admissible with no
knowledge of `d_s|ℛ = d_g`; this file uses `h = d_s(z, ·)` for a point `z` of `𝒳_s`. By the
triangle inequality and the easy half of Kantorovich–Rubinstein, (KS-L2) holds with some `B`
iff `W₁^{𝒳_s}(ν_{q∞; s}, ν_s) ≥ m̄ - B'` for some `B'`, iff the centre-distance child (S-2)
below holds for some `C₂`: no strength is lost by the choice `h = d_s(z, ·)`. Models:
static `ℝⁿ` (flat tori of growing size) and the static cone `C(S¹_θ) × ℝⁿ⁻²` with Gaussian
`ν_s` at the vertex, where `d(o, ·)` is subharmonic, `|z - o| ≤ C₃ + C`,
`∫ d(z, ·) dν_{q; s} ≥ d(o, q) - C₃ - C` and `m̄ ≤ d(o, q) + √(4n)`: (S-2) holds with
`C₂ = C₃ + C(n)`, uniformly in `D'` and `|q∞|`.

**Split.**
* (S-1) `WeakBckwdsDevKernelSeparationLimitIntegrableStatement` (PROVED,
  `weakBckwdsDevKernelSeparationLimitIntegrable`): `d_s(z, ·)` is integrable for `ν_{q∞; s}` and
  `ν_s` (`H_n`-concentration and the singleton slice at time `0`).
* (S-3) `WeakBckwdsDevKernelSeparationLimitCentreStatement` (PROVED,
  `weakBckwdsDevKernelSeparationLimitCentre`): an `H_n`-centre `z` of `ν_s` has
  `∫ d_s(z, ·) dν_s ≤ C₃ = (132 H_n)^{1/2}`, independent of `D'` and of the limit.
* (S-2) `WeakBckwdsDevKernelSeparationLimitCentreLowerStatement`: the crux,
  `∫ d_s(z, ·) dν_{q∞; s} ≥ m̄ - C₂` for every `z` with `∫ d_s(z, ·) dν_s ≤ C₃`.
* (S-4) Glue (proved): `weakBckwdsDevKernelSeparationLimitBound_of_children`, with
  `B = C₂ + C₃ + 1`; closer `weakBckwdsDevKernelSeparationLimitBound_of_centreLower`:
  (KS-L2) ⇐ (S-2) alone.

No proof here uses `LemWeakBckwdsPseudoStatement`, (SC), (SC-a), (FX), (WC1), (WC2), (PW-*),
(K′), (D), (D-K), (K1)/(K1-a), CurvBall lemmas, `hstar`, `NashRowOriginalRadius*`, `hDevWA`,
hLim-Gen, CSR, Prop 17.1, Thm 2.5 or any spine box. No statement uses `d_s|ℛ = d_g`, a
single-circle link or time-shift invariance.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (S-1): first moments in the limit.** Data of (KS-L2) and a slab limit
`(κ₀, Rl, Cr)`. For every point `q∞` of the limit, every earlier time `s` and every
`z ∈ 𝒳_s`, the distance `d_s(z, ·)` is integrable for `ν_{q∞; s}` and for `ν_s`.

*Why true.* `Rl` is `H_n`-concentrated (`IsLimitRowSlabLimit`, `CompactnessBounds`), so
`Var(ν_{q∞; s}) ≤ H_n (t∞ - s) < ∞` (`IsHConcentrated` with `x = y`). The slice at time `0` is
a singleton (`HasSingletonSlice 0`), so `ν_0` is a Dirac mass with variance `0` and
`Var(ν_s) ≤ H_n |s|` (`MetricFlow.variance_le`). Finite self-variance gives finite first
moments about every point (`lintegral_edist_ne_top_of_metricVariance_self_ne_top`; slices are
separable, hence second countable) and `d_s(z, ·)` is continuous. *Size:* 40–80. -/
def WeakBckwdsDevKernelSeparationLimitIntegrableStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (qlim : Rl.flow.SpaceTime) (s : Rl.times) (hs : s ≤ qlim.time) (z : Rl.flow.Slice s),
    Integrable (fun w => dist z w) (Rl.flow.kernel s qlim.time hs qlim.point) ∧
      Integrable (fun w => dist z w) (Rl.conjugate.probability s : Measure (Rl.flow.Slice s))

variable (E) in
/-- **Child (S-3): an `H_n`-centre of `ν_s` at bounded mean distance.** Data of (KS-L2). There
is `C₃`, independent of the slab limit (hence of `D'`), such that along every slab limit
`(κ₀, Rl, Cr)` and at every time `s ∈ [-132, 0]` some `z ∈ 𝒳_s` has `∫ d_s(z, ·) dν_s ≤ C₃`.

*Why true.* `Var(ν_s) ≤ H_n |s| ≤ 132 H_n` as in (S-1); a centre `z` with
`Var(δ_z, ν_s) ≤ Var(ν_s)` exists (`exists_metricVariance_dirac_le`), and by Cauchy–Schwarz
`∫ d_s(z, ·) dν_s ≤ √(132 H_n)`. Take `C₃ = √(132 H_n)`. Generic, no Bamler III content
(the limit analogue of the J592 centre bounds). *Size:* 50–80. -/
def WeakBckwdsDevKernelSeparationLimitCentreStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ C₃ : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ s : Rl.times, -132 ≤ (s : ℝ) → ∃ z : Rl.flow.Slice s,
    ∫ w, dist z w ∂(Rl.conjugate.probability s : Measure (Rl.flow.Slice s)) ≤ C₃

variable (E) in
/-- **Child (S-2): the centre-distance lower bound, the crux of (KS-L2)** (Bamler III,
`Lem_weak_bckwds_pseudo`, lines 7186–7199 and 7262–7277; `Thm_limit_from_almost_cone`,
lines 5742–5770). Data and hypotheses of (KS-L2). For all `C_y, C₃` there are `C₂, A₀`,
independent of `D'` and of the limit, such that at every limit time `s ∈ [-132, t∞]` and for
every `z ∈ 𝒳_s` with `∫ d_s(z, ·) dν_s ≤ C₃`: `∫ d_s(z, ·) dν_{q∞; s} ≥ m̄ - C₂`.

*Why true.* Equivalent, up to constants, to (KS-L2) itself (see the module docstring): it is
the `W₁` lower bound `W₁^{𝒳_s}(ν_{q∞; s}, ν_s) ≥ m̄ - C₂ + C₃`. Source route (J604): (b-1′)
puts `q∞` in a developed flat sector of `ℛ` with cone radius `r(q∞) ≥ Λ`. Upper bound:
an `H_n`-centre of `ν_{xₖ; tₖ}` and row distances bounded by lengths of paths through the
smoothly converging region of `ℛ` give `m̄ ≤ r(q∞) + C_y + C(n, L)`. Lower bound: on `ℛ_s` the
static cone metric makes `d_g(o, ·)` subharmonic, and `d_s(z, ·)` is compared with `r` only
through `1`-Lipschitz functions and the `W₁` pivot (Thm 15.80 local isometry on the regular
ball around `z`, `ν_s(𝒮_s) = 0`), giving `∫ d_s(z, ·) dν_{q∞; s} ≥ r(q∞) - C₃ - C(n, L)`.
*Size:* 250–400; split (S-2u) `m̄ ≤ r(q∞) + C_y + C` (rows, `ℛ` paths) / (S-2l)
`∫ d_s(z, ·) dν_{q∞; s} ≥ r(q∞) - C₃ - C` (limit only), with `r(q∞)` the cone radius of the
(b-1′) sector chart fixed once and passed to both halves.

*Refute note.* Static `ℝⁿ`: `|z| ≤ C₃` by Jensen, `∫ |z - w| dν_{q; s} ≥ |q| - C₃`,
`m̄ ≤ |q| + √(4n)`, so `C₂ = C₃ + √(4n)`. -/
def WeakBckwdsDevKernelSeparationLimitCentreLowerStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy C₃ : ℝ, ∃ C₂ A₀ : ℝ, ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ (q : ∀ k, (X (L.subsequence (ξ (κ₀ (κ k))))).data.M) (qlim : Rl.flow.SpaceTime) (mlim : ℝ),
    (∀ k, A₀ ≤ weakBckwdsDevBaseMoment (X (L.subsequence (ξ (κ₀ (κ k)))))
      (t (L.subsequence (ξ (κ₀ (κ k))))) (q k)) →
    (∀ k, weakBckwdsDevBaseMoment (X (L.subsequence (ξ (κ₀ (κ k)))))
      (t (L.subsequence (ξ (κ₀ (κ k))))) (q k) ≤ D') →
    (∀ k j, |y (L.subsequence (ξ (κ₀ (κ k)))) j (t (L.subsequence (ξ (κ₀ (κ k))))) (q k)| ≤
      Cy) →
    (qlim.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
    Tendsto (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) -
      (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop (𝓝 (qlim.time : ℝ)) →
    CentredLimitPointsConverge Cr κ
      (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      q qlim →
    Tendsto (fun k => weakBckwdsDevBaseMoment (X (L.subsequence (ξ (κ₀ (κ k)))))
      (t (L.subsequence (ξ (κ₀ (κ k))))) (q k)) atTop (𝓝 mlim) →
    ∀ (s : Rl.times) (hs : s ≤ qlim.time), -132 ≤ (s : ℝ) →
    ∀ z : Rl.flow.Slice s,
      ∫ w, dist z w ∂(Rl.conjugate.probability s : Measure (Rl.flow.Slice s)) ≤ C₃ →
      mlim - C₂ ≤ ∫ w, dist z w ∂(Rl.flow.kernel s qlim.time hs qlim.point)

/-! ## Proof of (S-1) and (S-3): first moments from concentration -/

/-- Finite self-variance gives an integrable distance to every point. -/
theorem integrable_dist_of_metricVariance_self_ne_top {Z : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace.SeparableSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (hν : MeasureTheory.metricVariance ν ν ≠ (⊤ : ℝ≥0∞)) (z : Z) :
    Integrable (fun w => dist z w) ν := by
  refine ⟨(continuous_const.dist continuous_id).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => dist_nonneg)]
  have h := lintegral_edist_ne_top_of_metricVariance_self_ne_top ν hν z
  simp_rw [← edist_dist, edist_comm z]
  exact h.lt_top

/-- A probability measure on a subsingleton has self-variance `0`. -/
theorem metricVariance_self_eq_zero_of_subsingleton {Z : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [Subsingleton Z] (ν : Measure Z) :
    MeasureTheory.metricVariance ν ν = 0 := by
  have h0 : ∀ a b : Z, edist a b ^ 2 = 0 := fun a b => by
    rw [Subsingleton.elim a b, edist_self]; simp
  simp [MeasureTheory.metricVariance, h0]

/-- **Variance of the distinguished measure of a slab limit**: `Var(ν_s) ≤ H_n |s|`, from
`H_n`-concentration and the singleton slice at time `0`. -/
theorem limitRowSlabLimit_conjugate_variance_le [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit Z φ R C) (s : R.times) :
    MeasureTheory.metricVariance (R.conjugate.probability s : Measure (R.flow.Slice s))
        (R.conjugate.probability s : Measure (R.flow.Slice s)) ≤
      ENNReal.ofReal ((bamlerHn (Module.finrank ℝ E) : ℝ) * (0 - (s : ℝ))) := by
  obtain ⟨-, -, -, hcb, ⟨h0, hsub⟩, -⟩ := hlim
  have hF := (hcb ∅ (empty_subset _)).concentrated
  have hs0 : s ≤ (⟨0, h0⟩ : R.times) := by
    change (s : ℝ) ≤ 0
    exact R.subset s.2
  have hv := MetricFlow.variance_le R.flow hF R.conjugate R.conjugate s ⟨0, h0⟩ hs0
  rw [metricVariance_self_eq_zero_of_subsingleton (Z := R.flow.Slice ⟨0, h0⟩)
    (R.conjugate.probability ⟨0, h0⟩ : Measure (R.flow.Slice ⟨0, h0⟩)), zero_add] at hv
  exact hv

/-- **(S-1) proved.** -/
theorem weakBckwdsDevKernelSeparationLimitIntegrable :
    WeakBckwdsDevKernelSeparationLimitIntegrableStatement.{u} E := by
  intro _ n _ _ Y X D ε y U ψ h t _ L _ ξ hξ hD κ₀ Rl Cr hlim qlim s hs z
  refine ⟨?_, integrable_dist_of_metricVariance_self_ne_top _
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (limitRowSlabLimit_conjugate_variance_le hlim s)) z⟩
  obtain ⟨-, -, -, hcb, -⟩ := hlim
  have hk := (hcb ∅ (empty_subset _)).concentrated s qlim.time hs qlim.point qlim.point
  refine integrable_dist_of_metricVariance_self_ne_top _ (ne_top_of_le_ne_top ?_ hk) z
  exact ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.ofReal_ne_top⟩

/-- **(S-3) proved**, with `C₃ = (132 H_n)^{1/2}`. -/
theorem weakBckwdsDevKernelSeparationLimitCentre :
    WeakBckwdsDevKernelSeparationLimitCentreStatement.{u} E := by
  intro _ n _ _ Y X D ε y U ψ h t _ L _
  refine ⟨(132 * (bamlerHn (Module.finrank ℝ E) : ℝ)) ^ (1 / (2 : ℝ)),
    fun ξ hξ hD κ₀ Rl Cr hlim s hs => ?_⟩
  set H : ℝ := (bamlerHn (Module.finrank ℝ E) : ℝ)
  set ν : Measure (Rl.flow.Slice s) := (Rl.conjugate.probability s : Measure (Rl.flow.Slice s))
  have hH : 0 ≤ H := NNReal.coe_nonneg _
  have hs0 : (s : ℝ) ≤ 0 := Rl.subset s.2
  have hprod : 0 ≤ H * (0 - (s : ℝ)) := mul_nonneg hH (by linarith)
  have hV := limitRowSlabLimit_conjugate_variance_le hlim s
  obtain ⟨z, hz⟩ := exists_metricVariance_dirac_le ν
  refine ⟨z, ?_⟩
  have hint := integrable_dist_of_metricVariance_self_ne_top ν
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV) z
  have hmean : (∫⁻ w, ENNReal.ofReal (dist z w) ∂ν) ≤
      ENNReal.ofReal ((H * (0 - (s : ℝ))) ^ (1 / (2 : ℝ))) := by
    have h1 : (∫⁻ w, ENNReal.ofReal (dist z w) ∂ν) = metricMeanDistance (Measure.dirac z) ν := by
      simp [metricMeanDistance, edist_dist]
    rw [h1, ← ENNReal.ofReal_rpow_of_nonneg (x := H * (0 - (s : ℝ))) (p := 1 / (2 : ℝ)) hprod
      (by norm_num)]
    exact (metricMeanDistance_le_sqrt_metricVariance _ ν).trans
      (ENNReal.rpow_le_rpow (hz.trans hV) (by norm_num))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => dist_nonneg)
    hint.aestronglyMeasurable]
  refine (ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hprod _) hmean).trans ?_
  exact Real.rpow_le_rpow hprod (by nlinarith) (by norm_num)

/-! ## The glue -/

/-- **(KS-L2) over (S-1), (S-2) and (S-3).** Take `C₃` from (S-3), then `C₂, A₀` from (S-2)
at `C_y, C₃`, and `B = C₂ + C₃ + 1`. At a limit time `s ∈ [-132, t∞]` the centre `z` of (S-3)
gives the `1`-Lipschitz separator `h = d_s(z, ·)`, integrable by (S-1), with
`∫ h dν_{q∞; s} - ∫ h dν_s ≥ (m̄ - C₂) - C₃ > m̄ - B`. -/
theorem weakBckwdsDevKernelSeparationLimitBound_of_children
    (hI : WeakBckwdsDevKernelSeparationLimitIntegrableStatement.{u} E)
    (hC : WeakBckwdsDevKernelSeparationLimitCentreStatement.{u} E)
    (hL : WeakBckwdsDevKernelSeparationLimitCentreLowerStatement.{u} E) :
    WeakBckwdsDevKernelSeparationLimitBoundStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL' Cy
  obtain ⟨C₃, hC₃⟩ := hC n hdim h2n Y X D ε y U ψ hrows t ht L hL'
  obtain ⟨C₂, A₀, hC₂⟩ := hL n hdim h2n Y X D ε y U ψ hrows t ht L hL' Cy C₃
  refine ⟨C₂ + C₃ + 1, A₀, fun D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim hlo hup hy htime
    httend hconv hmt s hs h132 => ?_⟩
  obtain ⟨z, hz⟩ := hC₃ ξ hξ hD κ₀ Rl Cr hlim s h132
  have hlow := hC₂ D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim hlo hup hy htime httend hconv hmt
    s hs h132 z hz
  obtain ⟨hiq, hiν⟩ :=
    hI n hdim h2n Y X D ε y U ψ hrows t ht L hL' ξ hξ hD κ₀ Rl Cr hlim qlim s hs z
  refine ⟨fun w => dist z w, LipschitzWith.dist_right z, hiq, hiν, ?_⟩
  linarith

/-- **(KS-L2) over the crux (S-2) alone**: (S-1) and (S-3) are proved above. -/
theorem weakBckwdsDevKernelSeparationLimitBound_of_centreLower
    (hL : WeakBckwdsDevKernelSeparationLimitCentreLowerStatement.{u} E) :
    WeakBckwdsDevKernelSeparationLimitBoundStatement.{u} E :=
  weakBckwdsDevKernelSeparationLimitBound_of_children weakBckwdsDevKernelSeparationLimitIntegrable
    weakBckwdsDevKernelSeparationLimitCentre hL

end RicciFlow.Bamler.Structure
