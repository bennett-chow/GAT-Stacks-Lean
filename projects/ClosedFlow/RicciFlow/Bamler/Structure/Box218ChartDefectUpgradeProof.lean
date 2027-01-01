/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218FlowSolitonAeSplit

/-! # Box 2.18, child (Ae-2): vanishing defect windows give the identity, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), (2.19), proof
via Theorem 15.69 (l.5581), second paragraph (l.5607–5614).

`Box218ChartDefectUpgradeStatement` (`Box218FlowSolitonAeSplit.lean:121`, frozen) is closed here
(`box218ChartDefectUpgrade_of_children`) over (P1-a1) `Box218FlowDensityPosStatement` (`v > 0`
on `ℛ`, an existing open leaf, taken as a hypothesis of the glue) and two new children:

* (Ae-2a) `Box218ChartDefectLocalLowerStatement`: if the soliton identity fails at `(p₀, s)`
  for some `v₀, w₀`, the weighted integrand `2|t| |Ric + ∇²f - g/(2|t|)|²_{g_t} v` of the chart
  window is bounded below by some `ε > 0` on a spacetime neighbourhood of `(p₀, s)`
  (joint continuity in `(p, t)` and `v > 0` on the chart).
* (Ae-2b) `Box218ChartVolumeLocalLowerStatement`: for a nonempty open set `U` of the chart
  manifold, `vol_{g_t}(U)` is bounded below by some `δ > 0` for `t` near `s`.

*Glue.* Suppose the identity fails at `(p₀, s)`. Shrink to a product neighbourhood
`U × (s - r, s + r)` on which the integrand is `≥ ε` and `vol_{g_t}(U) ≥ δ`, inside the chart
times. The window over
`(s - r/2, s + r/2)` is then at least `∫ ε vol_{g_t}(U) dt ≥ ε δ r > 0` (lower bounds only: no
measurability of the integrand is needed), contradicting the hypothesis. Hence the identity
holds at every point of every slice, in particular almost everywhere.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff NNReal ENNReal

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

/-! ## Children -/

/-- **Child (Ae-2a): the weighted defect is locally bounded below where the identity fails.**
Let `φ` be a regular chart on which the density `v` of `μ_∞` is positive. If at `(p₀, s)` the
soliton identity `Ric + ∇²f = g/(2|s|)` fails on some pair `v₀, w₀`, then for some `ε > 0`,
at every chart point `(p, t)` near `(p₀, s)`,
`2|t| |Ric + ∇²f - g/(2|t|)|²_{g_t}(p) v(φ(p, t)) ≥ ε`.
*Source:* Theorem 2.18 (2.19), l.748–752; the integrand of Theorem 15.69's proof (l.5607 ff.).
*Why true:* `s < 0`, so `2|t| ≥ |s|` near `s`. `v` is jointly continuous on the chart
(`isConjugateHeatOn_regularPartConjugateDensity`, `IsConjugateHeatOn.jointCont`) and positive,
so `v ≥ v(φ(p₀, s))/2` nearby; `v` is jointly smooth (`jointSmooth`), so is
`f = -log v - (n/2) log(4π|t|)`. In a coordinate chart the components of
`B_t = Ric_{g_t} + ∇²_{g_t} f_t - g_t/(2|t|)` are continuous in `(p, t)` (`g` is locally smooth up
to compact slabs, `IsRicciFlowOn.locallySmooth`); the defect is `|B_t|²_{g_t}` (the frame sum
does not depend on the orthonormal frame), continuous, and positive at `(p₀, s)` because
`B_s(v₀, w₀) ≠ 0` (`|B(v, w)|² ≤ |B|² |v|² |w|²`).
*Model:* Gaussian: the identity never fails, vacuous. A non-soliton (`f ≡ 0` on a static flat
torus, `B = -g/(2|t|)`): the defect is `dim/(4t²)`, locally bounded below.
*Size:* 300–450 lines (joint continuity of the chart Ricci and Hessian pairings; frame
existence and the Cauchy–Schwarz bound for the frame sum; split next). -/
def Box218ChartDefectLocalLowerStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas,
      (∀ (q : φ.Carrier) (t : φ.times), 0 < box218FlowDensity L (φ (q, t)).val) →
      ∀ (s : φ.times) (p₀ : φ.Carrier) (v₀ w₀ : TangentSpace (𝓡 φ.dim) p₀),
        ricciTensor (φ.metric s) p₀ v₀ w₀ +
            hessFun (φ.metric s) (fun q : φ.Carrier => box218FlowPotential L (φ (q, s)).val)
              p₀ v₀ w₀ ≠
          (|(s : ℝ)|⁻¹ / 2) * (φ.metric s).inner p₀ v₀ w₀ →
        ∃ ε : ℝ≥0∞, ε ≠ 0 ∧ ∀ᶠ x in 𝓝 (p₀, (s : ℝ)), ∀ hx : x.2 ∈ φ.times,
          ε ≤ ENNReal.ofReal (2 * |x.2|) * box218ChartSolitonDefect L φ ⟨x.2, hx⟩ x.1 *
            ENNReal.ofReal (box218FlowDensity L (φ (x.1, ⟨x.2, hx⟩)).val)

/-- **Child (Ae-2b): chart volumes of open sets are locally bounded below in time.** For a
regular chart `φ`, a chart time `s` and a nonempty open set `U` of the chart manifold, there is
`δ > 0` with `vol_{g_t}(U) ≥ δ` for all `t` near `s`.
*Why true:* the limit times `(-T_∞, 0)` are open, so `φ.times` is a neighbourhood of `s`, and
`g` is smooth on a compact slab `[s - η, s + η] × M'` (`IsRicciFlowOn.locallySmooth`). Pick a
coordinate ball `B` with `B̄ ⊆ U` inside one chart of `M'`; the Gram determinant `det G_t(x)` is
continuous on `[s - η, s + η] × B̄`, positive, hence `≥ m > 0`, and
`vol_{g_t}(U) ≥ ∫_B √(det G_t) dx ≥ √m · Leb(B) > 0` (chart formula of
`riemannianVolumeMeasure`). Only chart times matter: `t ∈ φ.times` for all `t` near `s`.
*Model:* static flat `ℝⁿ`: `vol_{g_t}(U) = Leb(U)`, constant. *Size:* 150–250 lines. -/
def Box218ChartVolumeLocalLowerStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas, ∀ (s : φ.times) (U : Set φ.Carrier), IsOpen U → U.Nonempty →
      ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ᶠ t in 𝓝 (s : ℝ),
        δ ≤ riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) U

/-! ## The glue -/

/-- `(-T, 0)` is open. -/
theorem box218_isOpen_limitTimes_ae2 (T : ℝ≥0∞) : IsOpen (limitTimes T) :=
  (isOpen_lt continuous_id continuous_const).inter
    (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_neg) continuous_const)

/-- **(Ae-2) `Box218ChartDefectUpgradeStatement`** over (P1-a1) positivity of `v`, (Ae-2a) the
local lower bound of the weighted defect and (Ae-2b) the local lower bound of chart volumes.
The identity even holds at every point of every slice. -/
theorem box218ChartDefectUpgrade_of_children (hpos : Box218FlowDensityPosStatement)
    (hD : Box218ChartDefectLocalLowerStatement) (hV : Box218ChartVolumeLocalLowerStatement) :
    Box218ChartDefectUpgradeStatement := by
  intro n _ Y₀ τ₀ Tinf L φ hφ hwin s
  have := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf φ.Carrier
  refine Filter.Eventually.of_forall fun p₀ => ?_
  intro v₀ w₀
  by_contra hne
  have hposφ : ∀ (q : φ.Carrier) (t : φ.times), 0 < box218FlowDensity L (φ (q, t)).val :=
    fun q t => hpos L _ (φ (q, t)).property
  obtain ⟨ε, hε0, hεev⟩ := hD L φ hφ hposφ s p₀ v₀ w₀ hne
  obtain ⟨U, hU, T, hT, hUT⟩ := mem_nhds_prod_iff.1 hεev
  obtain ⟨U', hU'U, hU'o, hp₀U'⟩ := mem_nhds_iff.1 hU
  obtain ⟨δ, hδ0, hδev⟩ := hV L φ hφ s U' hU'o ⟨p₀, hp₀U'⟩
  have hsub : φ.times ⊆ limitTimes Tinf := fun t ht => L.times_eq.subset (φ.times_subset ht)
  have hlim : IsOpen L.limit.times := by
    rw [L.times_eq]
    exact box218_isOpen_limitTimes_ae2 Tinf
  have htimes : φ.times ∈ 𝓝 (s : ℝ) := by
    have h := φ.times_mem_nhdsWithin _ s.2
    rwa [nhdsWithin_eq_nhds.2 (hlim.mem_nhds (φ.times_subset s.2))] at h
  obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hT hδev) htimes)
  have hmem : ∀ t ∈ Ioo ((s : ℝ) - r / 2) ((s : ℝ) + r / 2),
      t ∈ T ∧ δ ≤ riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) U' ∧
        t ∈ φ.times := by
    intro t ht
    have hb : t ∈ ball (s : ℝ) r := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨(hball hb).1.1, (hball hb).1.2, (hball hb).2⟩
  have hhi : (s : ℝ) + r / 2 ∈ limitTimes Tinf := by
    have hb : (s : ℝ) + r / 2 ∈ ball (s : ℝ) r := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith, by linarith⟩
    exact hsub (hball hb).2
  have hlo : (s : ℝ) - r / 2 ∈ limitTimes Tinf := by
    have hb : (s : ℝ) - r / 2 ∈ ball (s : ℝ) r := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith, by linarith⟩
    exact hsub (hball hb).2
  have hb0 : 0 < -((s : ℝ) + r / 2) := by linarith [hhi.1]
  have hbc : -((s : ℝ) + r / 2) < -((s : ℝ) - r / 2) := by linarith
  have hcT : ENNReal.ofReal (-((s : ℝ) - r / 2)) < Tinf := hlo.2
  have hzero := hwin _ _ hb0 hbc hcT
  have hlower : ε * δ * ENNReal.ofReal r ≤
      box218ChartDefectWindow L φ (-((s : ℝ) + r / 2)) (-((s : ℝ) - r / 2)) := by
    unfold box218ChartDefectWindow
    rw [neg_neg, neg_neg]
    have hvol : (volume (Ioo ((s : ℝ) - r / 2) ((s : ℝ) + r / 2))) = ENNReal.ofReal r := by
      rw [Real.volume_Ioo]
      congr 1
      ring
    rw [← hvol, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    obtain ⟨htT, htδ, htφ⟩ := hmem t ht
    rw [dite_eq_left htφ]
    calc ε * δ ≤ ε * riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) U' :=
          by gcongr
      _ = ∫⁻ p, U'.indicator (fun _ => ε) p
            ∂(riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)) :=
          (lintegral_indicator_const hU'o.measurableSet ε).symm
      _ ≤ _ := by
          refine lintegral_mono fun p => ?_
          by_cases hp : p ∈ U'
          · rw [indicator_of_mem hp]
            exact hUT (mk_mem_prod (hU'U hp) htT) htφ
          · rw [indicator_of_notMem hp]
            exact bot_le
  have hne0 : ε * δ * ENNReal.ofReal r ≠ 0 :=
    mul_ne_zero (mul_ne_zero hε0 hδ0) (ENNReal.ofReal_pos.2 hr0).ne'
  exact hne0 (le_antisymm (hzero ▸ hlower) bot_le)

end RicciFlow.Bamler.Structure
