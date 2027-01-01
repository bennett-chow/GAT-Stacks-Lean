/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ChartDefectUpgradeProof
import RicciFlow.Bamler.MetricFlow.FlowBoxConjugateMeasure

/-! # Box 2.18, child (Ae-2a): the weighted defect is locally bounded below, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), (2.19)
(l.748–752), proof via Theorem 15.69 (l.5581), second paragraph (l.5607–5614).

`Box218ChartDefectLocalLowerStatement` (`Box218ChartDefectUpgradeProof.lean:66`, frozen) is
closed here (`box218ChartDefectLocalLower_of_children`) over two children on the squared
soliton defect `D_t(p) = |Ric + ∇²f - g/(2|t|)|²_{g_t}(p)` (`box218ChartSolitonDefect`, a
supremum over `g_t`-orthonormal frames):

* (Dl-3) `Box218ChartDefectLowerSemicontStatement`: `(p, t) ↦ D_t(p)` is lower semicontinuous
  on the chart.
* (Dl-4) `Box218ChartDefectPosStatement`: if `B_s(v₀, w₀) ≠ 0` at `p₀`, then `D_s(p₀) > 0`.

The two remaining factors are proved here:

* (Dl-1) `box218ChartDensityLocalLower`: `v ≥ c > 0` near `(p₀, s)`, from the joint continuity
  of the chart density (`isConjugateHeatOn_regularPartConjugateDensity`, `jointCont`) and `v > 0`.
* (Dl-2) `box218_abs_le_two_abs_eventually`: `|s| ≤ 2|t|` for `t` near `s ≠ 0`.

*Glue.* `ε = |s| · η · c` with `0 < η < D_s(p₀)` (Dl-4), `η < D_t(p)` near `(p₀, s)` (Dl-3).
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

/-- **Child (Dl-3): the squared soliton defect is lower semicontinuous on the chart.** For a
regular chart `φ`, a chart time `s`, a point `p₀` and `η < D_s(p₀)`, `η < D_t(p)` at every chart
point `(p, t)` near `(p₀, s)`, where `D_t(p) = |Ric + ∇²f_t - g_t/(2|t|)|²_{g_t}(p)` is
`box218ChartSolitonDefect`.
*Why true:* `φ.times` is open (the limit times `(-T_∞, 0)` are open). In a coordinate chart of
`φ.Carrier` the components of `g_t` and `Ric_{g_t}` are continuous in `(p, t)` (`g` is locally
smooth up to compact slabs, `IsRicciFlowOn.locallySmooth`; `chartGramMatrix_joint_contMDiffOn`),
and `v` is jointly smooth and positive on the chart (`IsConjugateHeatOn.jointSmooth`), so
`f = -log v - (n/2) log(4π|t|)` is jointly smooth and the components of `∇²_{g_t} f_t` are
continuous in `(p, t)`. Gram–Schmidt applied to the coordinate frame gives a `g_t`-orthonormal
frame `e(p, t)` continuous in `(p, t)`, and the frame sum is the same for all orthonormal frames,
so `D_t(p) = ∑ᵢⱼ B_t(eᵢ(p, t), eⱼ(p, t))²` is continuous, in particular lower semicontinuous.
*Model:* static flat torus with `f ≡ 0`: `D_t = dim/(4t²)`, continuous.
*Size:* 200–300 lines (continuous Gram–Schmidt frames, joint continuity of the chart Ricci and
Hessian components; split next). -/
def Box218ChartDefectLowerSemicontStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas,
      (∀ (q : φ.Carrier) (t : φ.times), 0 < box218FlowDensity L (φ (q, t)).val) →
      ∀ (s : φ.times) (p₀ : φ.Carrier) (η : ℝ≥0∞), η < box218ChartSolitonDefect L φ s p₀ →
        ∀ᶠ x in 𝓝 (p₀, (s : ℝ)), ∀ hx : x.2 ∈ φ.times,
          η < box218ChartSolitonDefect L φ ⟨x.2, hx⟩ x.1

/-- **Child (Dl-4): the squared soliton defect is positive where the identity fails.** If
`B_s = Ric + ∇²f - g/(2|s|)` does not vanish on `(v₀, w₀)` at `p₀`, then `D_s(p₀) > 0`.
*Why true:* `ricciTensor`, `hessFun` (`pointwiseBilin`) and `inner` are bilinear at `p₀`, so `B_s`
is a bilinear form on `T_{p₀}`. `g_s(p₀)` is an inner product on the `φ.dim`-dimensional space
`T_{p₀} = ℝ^{φ.dim}`, so a `g_s`-orthonormal basis `e` exists (Gram–Schmidt). Expanding
`v₀ = ∑ aᵢ eᵢ`, `w₀ = ∑ bⱼ eⱼ`, `B_s(v₀, w₀) = ∑ aᵢ bⱼ B_s(eᵢ, eⱼ) ≠ 0`, so some
`B_s(eᵢ, eⱼ) ≠ 0` and the frame sum `∑ B_s(eᵢ, eⱼ)²` at `e` is positive, hence so is the
supremum. Pure linear algebra at one point.
*Model:* flat torus, `f ≡ 0`: `B = -g/(2|s|)`, `B(e₁, e₁) ≠ 0`, `D = dim/(4s²) > 0`.
*Size:* 60–120 lines (orthonormal basis of `(T_{p₀}, g_s(p₀))`, basis expansion). -/
def Box218ChartDefectPosStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas,
      ∀ (s : φ.times) (p₀ : φ.Carrier) (v₀ w₀ : TangentSpace (𝓡 φ.dim) p₀),
        ricciTensor (φ.metric s) p₀ v₀ w₀ +
            hessFun (φ.metric s) (fun q : φ.Carrier => box218FlowPotential L (φ (q, s)).val)
              p₀ v₀ w₀ ≠
          (|(s : ℝ)|⁻¹ / 2) * (φ.metric s).inner p₀ v₀ w₀ →
        0 < box218ChartSolitonDefect L φ s p₀

/-! ## (Dl-2): the time factor -/

/-- **(Dl-2)** `|s| ≤ 2|t|` for `t` near `s`. -/
theorem box218_abs_le_two_abs_eventually (s : ℝ) : ∀ᶠ t in 𝓝 s, |s| ≤ 2 * |t| := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact Eventually.of_forall fun t => by simp
  filter_upwards [(continuous_abs.tendsto s).eventually
    (lt_mem_nhds (half_lt_self (abs_pos.2 hs)))] with t ht
  linarith

/-! ## (Dl-1): the density factor -/

/-- **(Dl-1)** On a regular chart on which `v > 0`, `v ≥ c > 0` at every chart point near
`(p₀, s)`: the chart density is jointly continuous (journal Theorem 9.12(d),
`isConjugateHeatOn_regularPartConjugateDensity`). -/
theorem box218ChartDensityLocalLower {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (φ : SpacetimeChart L.limit.times L.flow.regularPart L.regSpacetime.time)
    (hφ : φ ∈ L.regSpacetime.atlas)
    (hpos : ∀ (q : φ.Carrier) (t : φ.times), 0 < box218FlowDensity L (φ (q, t)).val)
    (s : φ.times) (p₀ : φ.Carrier) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 (p₀, (s : ℝ)), ∀ hx : x.2 ∈ φ.times,
      c ≤ box218FlowDensity L (φ (x.1, ⟨x.2, hx⟩)).val := by
  classical
  obtain ⟨ψ, rfl⟩ : φ ∈ range (RegularChart.toRegularPartChart (F := L.flow)) := hφ
  have hlim : IsOpen L.limit.times := by
    rw [L.times_eq]
    exact box218_isOpen_limitTimes_ae2 Tinf
  have htimes : ψ.toRegularPartChart.times ∈ 𝓝 (s : ℝ) := by
    have h := ψ.toRegularPartChart.times_mem_nhdsWithin _ s.2
    rwa [nhdsWithin_eq_nhds.2 (hlim.mem_nhds (ψ.toRegularPartChart.times_subset s.2))] at h
  obtain ⟨δ, hδ0, hball⟩ := Metric.mem_nhds_iff.1 htimes
  have hmem : ∀ t : ℝ, |t - s| < δ → t ∈ L.limit.times ∧ t ∈ ψ.openTimes := fun t ht =>
    have h : t ∈ ψ.toRegularPartChart.times := hball (by rwa [mem_ball, Real.dist_eq])
    ⟨ψ.toRegularPartChart.times_subset h, h⟩
  have h1 := hmem ((s : ℝ) - δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  have h2 := hmem ((s : ℝ) + δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  have h3 := hmem ((s : ℝ) + 3 * δ / 4) (by rw [abs_lt]; constructor <;> linarith)
  have hheat := isConjugateHeatOn_regularPartConjugateDensity (F := L.flow) (J := L.limit.times)
    (subset_refl _) L.ordConnected
    (ConjugateHeatFlow.restrict L.flow L.limit.conjugate (subset_refl _)) ψ
    ((s : ℝ) - δ / 2) ((s : ℝ) + δ / 2) h1.1 h1.2 h2.1 h2.2
    ⟨(s : ℝ) + 3 * δ / 4, h3.1, h3.2, by linarith⟩ (by linarith)
  set V : ℝ → ψ.Carrier → ℝ := fun r p => if hr : r ∈ ψ.times then
    regularPartConjugateDensity (F := L.flow) (J := L.limit.times) (subset_refl _) L.ordConnected
      (ConjugateHeatFlow.restrict L.flow L.limit.conjugate (subset_refl _))
      (ψ.toSpaceTime (p, ⟨r, hr⟩)) else 0 with hV
  have hVeq : ∀ (p : ψ.Carrier) (t : ℝ) (ht : t ∈ ψ.toRegularPartChart.times),
      V t p = box218FlowDensity L (ψ.toRegularPartChart (p, ⟨t, ht⟩)).val := by
    intro p t ht
    simp only [hV]
    rw [dite_eq_left (ψ.openTimes_subset ht)]
    rfl
  have hlo : (s : ℝ) - δ / 2 < s := by linarith
  have hhi : (s : ℝ) < s + δ / 2 := by linarith
  have hc : ContinuousAt (fun q : ℝ × ψ.Carrier => V q.1 q.2) ((s : ℝ), p₀) :=
    hheat.jointCont.continuousAt (prod_mem_nhds (Icc_mem_nhds hlo hhi) univ_mem)
  have ha := hpos p₀ s
  rw [← hVeq p₀ s s.2] at ha
  have hev := (continuous_swap.tendsto (p₀, (s : ℝ))).eventually
    (hc.eventually (lt_mem_nhds (half_lt_self ha)))
  refine ⟨V s p₀ / 2, half_pos ha, ?_⟩
  filter_upwards [hev] with x hx hxt
  rw [← hVeq x.1 x.2 hxt]
  exact hx.le

/-! ## The glue -/

/-- **(Ae-2a) `Box218ChartDefectLocalLowerStatement`** over (Dl-3) lower semicontinuity and
(Dl-4) pointwise positivity of the squared soliton defect. -/
theorem box218ChartDefectLocalLower_of_children (hlsc : Box218ChartDefectLowerSemicontStatement)
    (hpt : Box218ChartDefectPosStatement) : Box218ChartDefectLocalLowerStatement := by
  intro n _ Y₀ τ₀ Tinf L φ hφ hpos s p₀ v₀ w₀ hne
  obtain ⟨c, hc0, hcev⟩ := box218ChartDensityLocalLower L φ hφ hpos s p₀
  obtain ⟨η, hη0, hηD⟩ := exists_between (hpt L φ hφ s p₀ v₀ w₀ hne)
  have hs0 : (s : ℝ) ≠ 0 := (L.times_eq.subset (φ.times_subset s.2)).1.ne
  refine ⟨ENNReal.ofReal |(s : ℝ)| * η * ENNReal.ofReal c,
    mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 (abs_pos.2 hs0)).ne' hη0.ne')
      (ENNReal.ofReal_pos.2 hc0).ne', ?_⟩
  filter_upwards [hcev, hlsc L φ hφ hpos s p₀ η hηD,
    (continuous_snd.tendsto (p₀, (s : ℝ))).eventually (box218_abs_le_two_abs_eventually _)]
    with x hxc hxη hxt hx
  exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hxt) (hxη hx).le)
    (ENNReal.ofReal_le_ofReal (hxc hx))

end RicciFlow.Bamler.Structure
