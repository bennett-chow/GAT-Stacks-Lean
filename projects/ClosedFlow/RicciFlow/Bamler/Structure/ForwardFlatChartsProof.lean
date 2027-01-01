/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreSplitProof
import RicciFlow.Bamler.Structure.CentredFlatCoreReduction
import RicciFlow.Bamler.Structure.CentredForwardShiLeavesProof
import RicciFlow.Analysis.Calculus.JointSliceDerivative

/-! # The forward flat extension of the centred charts, by pseudolocality

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147 (pseudolocality, Perelman
§10). `ForwardFlatChartsStatement` (child B of `CentredFlatCoreSplitProof.lean`) is closed here
over two analytic children on fixed windows:

* `ForwardWindowShiStatement` (Shi's interior estimates and Hamilton's coordinate lemma):
  a uniform `|Rm|` bound at chart images on `[Tᵢ - 1/16, Tᵢ + 1/8]`, with the past
  convergence, bounds every derivative of the coordinate coefficients on that window;
* `ForwardWindowCompactnessStatement` (Arzelà–Ascoli and identification of the limit): those
  bounds, the past convergence and the pseudolocality bounds `|Rm| ≤ a/t + b` from the base
  time `Tᵢ - 1/16`, for all `a, b`, give convergence to the flat metric on the window.

Proved here, with no further input:

* `FlatWindowConverges.slice`: joint convergence on a window gives slice convergence at each
  of its times (generic slice bound `norm_iteratedFDeriv_slice_le`);
* `euclideanChartsConverge_of_slice`: slice convergence is `EuclideanChartsConverge`;
* `forwardFlat_curvature_bound`, `forwardFlat_pseudolocality`: Perelman's pseudolocality on
  the rows (`ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry`) seeded by the
  almost-Euclidean balls of `chartsInitialGeometry` at the past slices `-1/8` and `-1/16`;
* `forwardFlatCharts_of_children`: the assembly (glue the past and forward windows).

The base time `Tᵢ - 1/8` with `t ≥ 1/16` gives the uniform bound `1/t + 1 ≤ 17` up to the
slice `-1/16`, where the past convergence takes over, so no backward (Chen) estimate is used.
The existing chain (`CentredForwardCompactnessStatement` etc.) only yields windows `[0, η]`
with `η` depending on the compact set, which cannot be chained to the fixed time `1/8`; hence
the fixed-window children.

No all-`Δ`, `hCharts`, Prop 17.3, Cor 17.2 or kernel-continuity input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Slices of joint convergence -/

section Slices
variable {X : ℕ → ClosedUnitRicciSource.{u} E} {S : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {U : ℕ → Set (EuclideanSpace ℝ (Fin 4))} {χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M}

/-- The flat coefficient defect is smooth on `(-1, 1) × U i × ℝ⁴ × ℝ⁴`. -/
theorem flatDefect_contDiffOn (hreg : ∀ i, Icc (S i - 1) (S i + 1) ⊆ (X i).domain.regular)
    (hch : CentredChartsRegular X p U χ) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) =>
        rowMetricCoord (X i).data.S.base.metric (S i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) q -
          inner ℝ q.2.2.1 q.2.2.2)
      (Ioo (-1 : ℝ) 1 ×ˢ (U i ×ˢ univ)) := by
  intro q hq
  have hΦ : ContMDiffAt (𝓡 4) 𝓘(ℝ, E) ∞
      (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))).symm) q.2.1 :=
    (hch.2.2 i).1.contMDiffAt ((hch.1 i).1.mem_nhds hq.2.1)
  have h1 := (X i).rowMetricCoord_contDiffAt (hreg i) (χ i)
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) hq.1 hΦ
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 4) => inner ℝ q.2.2.1 q.2.2.2) :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).inner ℝ
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact (h1.sub h2.contDiffAt).contDiffWithinAt

/-- **Slices of joint convergence.** Joint flat convergence on `[a, b]` gives flat
convergence of the time-`(S i + σ)` metrics for every `σ ∈ [a, b] ∩ (-1, 1)`. -/
theorem FlatWindowConverges.slice (hreg : ∀ i, Icc (S i - 1) (S i + 1) ⊆ (X i).domain.regular)
    (hch : CentredChartsRegular X p U χ) {a b : ℝ} (h : FlatWindowConverges X S χ a b)
    {σ : ℝ} (hσ : σ ∈ Icc a b) (hσ1 : σ ∈ Ioo (-1 : ℝ) 1) :
    FlatSliceConverges X (fun i => S i + σ) χ := by
  intro K hK m ε hε
  obtain ⟨k0, hk0⟩ := h K hK m ε hε
  filter_upwards [eventually_ge_atTop k0, hch.2.1 K hK] with i hi hKU x hx v w hv hw
  have hmem : ((σ, x, v, w) : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 4)) ∈ Ioo (-1 : ℝ) 1 ×ˢ (U i ×ˢ univ) :=
    ⟨hσ1, hKU hx, mem_univ _⟩
  have hs := RicciFlow.Analysis.Calculus.norm_iteratedFDeriv_slice_le
    (isOpen_Ioo.prod ((hch.1 i).1.prod isOpen_univ)) (flatDefect_contDiffOn hreg hch i)
    σ v w x hmem m
  refine hs.trans ?_
  exact hk0 i hi m le_rfl (σ, x, v, w)
    ⟨hσ, hx, mem_closedBall_zero_iff.2 hv, mem_closedBall_zero_iff.2 hw⟩

/-- **Slice convergence is coefficient convergence** in the charts. -/
theorem euclideanChartsConverge_of_slice (hch : CentredChartsRegular X p U χ)
    (h : FlatSliceConverges X S χ) : EuclideanChartsConverge X 4 S p U χ := by
  refine ⟨hch.1, hch.2.1, hch.2.2, fun K hK m ε hε => ?_⟩
  filter_upwards [h K hK m ε hε] with i hi x hx a b
  have e : inner ℝ (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ)) =
      if a = b then (1 : ℝ) else 0 := by
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
    by_cases hab : a = b <;> simp [hab]
  have := hi x hx (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) (by simp) (by simp)
  rwa [e] at this

end Slices

/-! ## The fixed-window analytic children -/

/-- **Child 1: Shi's estimates on the fixed forward window.** Rows regular on
`[Tᵢ - 3, Tᵢ + 3]`, centred charts, flat past convergence on `[Tᵢ - 1/8, Tᵢ - 1/16]`, and on
each compact `K` a uniform bound `|Rm|(χ i x, Tᵢ + σ) ≤ C_K` for `σ ∈ [-1/16, 1/8]`: then
every derivative of the coordinate coefficients is uniformly bounded on
`[-1/16, 1/8] × K × B̄ × B̄`.

*Why true.* By the `C⁰` past convergence at `σ = -1/16` the pulled-back metrics are
uniformly equivalent to the Euclidean one near any compact set, so `χ i` is a local
diffeomorphism there, and (ball capture, `CentredPastChartBallStatement` at the slice
`-1/8`) small uniform row balls about `χ i x` lie in chart images of a compact
neighbourhood `K''`. On `[-1/8, -1/16]` the `C²` past convergence bounds `|Rm|` there
(`CentredPastCurvDerivBoundStatement`), on `[-1/16, 1/8]` the hypothesis on `K''` does, so
the local interior Shi estimate (`localInteriorShi`, Shi JDG 30 (1989); Chow–Lu–Ni Thm 14.16)
started at `-1/8` bounds every `|∇^m Rm|` at `χ i x` on `[-1/16, 1/8]`. Hamilton's coordinate
lemma (Amer. J. Math. 117 (1995) §2; `hamiltonChartMetricDerivativeNoInj`), integrated from
the slice `-1/16` where the past convergence bounds all spatial derivatives, turns these into
bounds of all mixed derivatives of the coefficients. Source: Bamler III, TeX line 7147.

*Strictly smaller.* No convergence is claimed and no pseudolocality enters: the curvature
bound is an input. -/
def ForwardWindowShiStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M),
  (∀ i, Icc (T i - 3) (T i + 3) ⊆ (X i).domain.regular) →
  CentredChartsRegular X p U χ →
  FlatWindowConverges X T χ (-1 / 8) (-1 / 16) →
  (∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
    ∀ σ ∈ Icc (-1 / 16 : ℝ) (1 / 8),
      RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric (T i + σ)) (χ i x) ≤
        C) →
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∀ q : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ v ∈ Icc (-1 / 16 : ℝ) (1 / 8) ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
      ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4)))) v‖ ≤ C

/-- **Child 2: compactness and identification on the fixed forward window.** Under the
hypotheses of child 1, with its conclusion (uniform bounds of every derivative of the
coefficients on `[-1/16, 1/8]`) and the pseudolocality bounds
`|Rm|(χ i x, Tᵢ - 1/16 + t) ≤ a/t + b` (`t ∈ (0, 1]`) for every `a > 0`, `b ∈ (0, 1]`,
the metrics converge to the flat metric on `[-1/16, 1/8]`.

*Why true.* The order-`(q+1)` bounds give equicontinuity of the order-`q` derivatives on the
convex box `[-1/16, 1/8] × K × B̄ × B̄`, so by Arzelà–Ascoli and a diagonal argument every
subsequence has a further subsequence converging in every `C^q` to a smooth `h∞`. As the
`χ i` are eventually local diffeomorphisms (past `C⁰` convergence), the coefficients solve the
coordinate Ricci flow `∂_σ h = -2 Ric(h)` and so does `h∞`; `h∞(-1/16) = ⟨·,·⟩` by the past
convergence. The pseudolocality bounds pass to the limit (`|Rm|` is a function of the `2`-jet)
and give `|Rm(h∞(σ))| ≤ a/(σ + 1/16) + b` for all `a, b`, so `Rm(h∞(σ)) = 0` for
`σ > -1/16`, `∂_σ h∞ = 0`, and `h∞ ≡ ⟨·,·⟩` (static flat `ℝ⁴`; uniqueness of the flat
limit). The limit is independent of the subsequence, so the whole sequence converges. Source:
Bamler III, TeX line 7147; Hamilton, Amer. J. Math. 117 (1995).

*Strictly smaller.* The window starts at `-1/16`, not `-1/8`; the derivative bounds and the
pseudolocality bounds are inputs (no Shi estimate, no pseudolocality theorem). -/
def ForwardWindowCompactnessStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M),
  (∀ i, Icc (T i - 3) (T i + 3) ⊆ (X i).domain.regular) →
  CentredChartsRegular X p U χ →
  FlatWindowConverges X T χ (-1 / 8) (-1 / 16) →
  (∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∀ q : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ v ∈ Icc (-1 / 16 : ℝ) (1 / 8) ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
      ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4)))) v‖ ≤ C) →
  (∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ K : Set (EuclideanSpace ℝ (Fin 4)),
    IsCompact K → ∀ᶠ i in atTop, ∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
      RicciFlow.Pseudolocality.curvatureNorm
        ((X i).data.S.base.metric (T i + -1 / 16 + t)) (χ i x) ≤ a / t + b) →
  FlatWindowConverges X T χ (-1 / 16) (1 / 8)

/-! ## Pseudolocality seeded by the past slices -/

section Pseudolocality
variable {X : ℕ → ClosedUnitRicciSource.{u} E} {T : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {U : ℕ → Set (EuclideanSpace ℝ (Fin 4))} {χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M}

/-- The past slices `σ ∈ [-1/8, -1/16]` give almost-Euclidean balls about the chart images
(`chartsInitialGeometry`). -/
theorem forwardFlat_initialGeometry (hdim : Module.finrank ℝ E = 4)
    (hreg : ∀ i, Icc (T i - 3) (T i + 3) ⊆ (X i).domain.regular)
    (hch : CentredChartsRegular X p U χ) (hpast : FlatWindowConverges X T χ (-1 / 8) (-1 / 16))
    {σ : ℝ} (hσ : σ ∈ Icc (-1 / 8 : ℝ) (-1 / 16)) (δ : ℝ) (hδ : 0 < δ) (r : ℝ) (hr : 0 < r)
    (K : Set (EuclideanSpace ℝ (Fin 4))) (hK : IsCompact K) :
    ∀ᶠ i in atTop, ∀ x ∈ K,
      RicciFlow.Pseudolocality.InitialGeometry
        (modelChangedMetric ((X i).data.S.base.metric (T i + σ)))
        (χ i x : ModelChanged E (X i).data.M) r δ := by
  have hreg1 : ∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular := fun i =>
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  have hs := hpast.slice hreg1 hch hσ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  exact chartsInitialGeometry.{u} hdim X (fun i => T i + σ) p U χ
    (euclideanChartsConverge_of_slice hch hs) δ hδ r hr K hK

/-- **Uniform curvature bound up to the slice `-1/16`.** Pseudolocality at the base time
`Tᵢ - 1/8` with `a = b = 1` gives `|Rm|(χ i x, Tᵢ + σ) ≤ 1/(σ + 1/8) + 1 ≤ 17` for
`σ ∈ [-1/16, 1/8]`. -/
theorem forwardFlat_curvature_bound (hdim : Module.finrank ℝ E = 4)
    (hreg : ∀ i, Icc (T i - 3) (T i + 3) ⊆ (X i).domain.regular)
    (hch : CentredChartsRegular X p U χ) (hpast : FlatWindowConverges X T χ (-1 / 8) (-1 / 16))
    (K : Set (EuclideanSpace ℝ (Fin 4))) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K, ∀ σ ∈ Icc (-1 / 16 : ℝ) (1 / 8),
      RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric (T i + σ)) (χ i x) ≤
        C := by
  obtain ⟨δ, hδ, r, hr, hrow⟩ :=
    ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry (E := E) hdim
      one_pos one_pos le_rfl
  refine ⟨17, ?_⟩
  filter_upwards [forwardFlat_initialGeometry hdim hreg hch hpast
    (σ := -1 / 8) ⟨le_rfl, by norm_num⟩ δ hδ r hr K hK] with i hi x hx σ hσ
  have hw : Icc (T i + -1 / 8 - 2) (T i + -1 / 8 + 2) ⊆ (X i).domain.regular :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  have h := hrow (X i) (T i + -1 / 8) hw (χ i x) (hi x hx) (σ + 1 / 8)
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have he : T i + -1 / 8 + (σ + 1 / 8) = T i + σ := by ring
  rw [he] at h
  have hinv : 1 / (σ + 1 / 8) ≤ 1 / (1 / 16) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [hσ.1])
  linarith

/-- **Pseudolocality from the slice `-1/16`.** For all `a > 0`, `b ∈ (0, 1]`, eventually
`|Rm|(χ i x, Tᵢ - 1/16 + t) ≤ a/t + b` for `t ∈ (0, 1]`, `x ∈ K`. -/
theorem forwardFlat_pseudolocality (hdim : Module.finrank ℝ E = 4)
    (hreg : ∀ i, Icc (T i - 3) (T i + 3) ⊆ (X i).domain.regular)
    (hch : CentredChartsRegular X p U χ) (hpast : FlatWindowConverges X T χ (-1 / 8) (-1 / 16))
    (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    (K : Set (EuclideanSpace ℝ (Fin 4))) (hK : IsCompact K) :
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
      RicciFlow.Pseudolocality.curvatureNorm
        ((X i).data.S.base.metric (T i + -1 / 16 + t)) (χ i x) ≤ a / t + b := by
  obtain ⟨δ, hδ, r, hr, hrow⟩ :=
    ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry (E := E) hdim ha hb hb1
  filter_upwards [forwardFlat_initialGeometry hdim hreg hch hpast
    (σ := -1 / 16) ⟨by norm_num, le_rfl⟩ δ hδ r hr K hK] with i hi x hx
  have hw : Icc (T i + -1 / 16 - 2) (T i + -1 / 16 + 2) ⊆ (X i).domain.regular :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  exact hrow (X i) (T i + -1 / 16) hw (χ i x) (hi x hx)

end Pseudolocality

/-! ## The assembly -/

/-- **`ForwardFlatChartsStatement` over the two fixed-window children.** Pseudolocality seeded
at the past slices gives the uniform curvature bound and the vanishing bounds; child 1 gives
the derivative bounds, child 2 the convergence on `[-1/16, 1/8]`; gluing with the past window
gives `[-1/8, 1/8]`, and the slices are restrictions of the joint convergence. -/
theorem forwardFlatCharts_of_children (hShi : ForwardWindowShiStatement.{u} E)
    (hAA : ForwardWindowCompactnessStatement.{u} E) : ForwardFlatChartsStatement.{u} E := by
  intro hdim X T p U χ hreg hch hpast
  have hfwd := hAA hdim X T p U χ hreg hch hpast
    (hShi hdim X T p U χ hreg hch hpast
      (fun K hK => forwardFlat_curvature_bound hdim hreg hch hpast K hK))
    (fun a ha b hb hb1 K hK => forwardFlat_pseudolocality hdim hreg hch hpast a ha b hb hb1 K hK)
  have hwin : FlatWindowConverges X T χ (-1 / 8) (1 / 8) := by
    intro K hK q
    refine ((hpast K hK q).union (hfwd K hK q)).mono_set ?_
    intro v hv
    rcases le_total v.1 (-1 / 16) with h | h
    · exact Or.inl ⟨⟨hv.1.1, h⟩, hv.2⟩
    · exact Or.inr ⟨⟨h, hv.1.2⟩, hv.2⟩
  have hreg1 : ∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular := fun i =>
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  exact ⟨hwin, fun σ hσ =>
    hwin.slice hreg1 hch hσ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩⟩

end RicciFlow.Bamler.Structure
