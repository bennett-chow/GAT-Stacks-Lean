/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ChildrenProof

/-! # Box 2.18, child `R_X ≥ 0` (`hnonneg`), over a transfer child and a chart bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: proof of Theorem 2.18
(`Thm_metric_soliton_limit_main`), l.7655 "Due to selfsimilarity of `ℛ` and the fact that `R`
is bounded from below, we must have `R ≥ 0` on `ℛ`".

`Box218ScalarNonnegStatement` (`Box218ChildrenProof.lean`, frozen) is closed here over two
children:

* `Box218ScalarScaledTransferStatement`: every `a ∈ ℛ_X` is read, at every time `t`, in a
  regular chart at time `t`, with `R_X(a) = |t| R_{g_t}(p)` (2.18(c) and Myers–Steenrod);
* `Box218ChartScalarLowerStatement`: in every regular chart of `𝒳_{<0}`, at time `s`,
  `R ≥ -n / (2 (s + T))` for every real `T` with `-s < T < T_∞` (Bamler I, `Lem_lower_scal`, on
  the rows, passed to the smooth limit on `ℛ`).

*Glue.* Fix `T ∈ (0, T_∞)`. For `t ∈ (-T, 0)`, `R_X(a) = |t| R_{g_t}(p) ≥ -n|t| / (2(t + T))`,
and the right side tends to `0` as `t ↗ 0`.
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

/-- **Child (scaled transfer of the scalar curvature).** For every soliton model and every
singular space structure on `X` with 2.18(b), (c): for every `a ∈ ℛ_X` and every time `t` there
is a regular chart `φ` of `𝒳_{<0}` with a time `s = t` and a point `p` with
`R_X(a) = |t| R_{φ.metric s}(p)`.
*Source:* 2.18(b), (c), l.762–765; Definition 2.15 (`ι` injective).
*Why true:* `y := φ_t⁻¹(ι a)` lies in `ℛ_t` by (b), so a chart `φ` of the atlas covers `(t, y)`
at a parameter `(p, s)` with `s = t`. The map `ψ` of (c) satisfies `ι (ψ p) = φ_t y = ι a`, so
`ψ p = a`. Near `p`, `d_{φ.metric s} = √|s| d_{g_X} ∘ (ψ × ψ)`; both sides are `n`-dimensional
(`ψ` is a homeomorphism onto an open set of `ℛ_X`: `ι ∘ ψ = φ_t ∘ φ(·, s)`), so by the local
Myers–Steenrod theorem (`isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq`) `ψ` is a local
diffeomorphism with `φ.metric s = |s| ψ^* g_X`, and the scaling and pullback naturality of `R`
(`metricScalarAt_scaleMetric`, `metricScalarAt_eq_of_partialDiffeomorph_restriction`) give
`R_{φ.metric s}(p) = |s|⁻¹ R_X(a)`.
*Size:* 250-400 lines (covering 60-100, `ι` injective and `φ.dim = n` 60-120, scaled local
isometry ⇒ scalar 120-180). -/
def Box218ScalarScaledTransferStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      ∀ (a : reg.R) (t : L.limit.times), ∃ φ ∈ L.regSpacetime.atlas, ∃ s : φ.times,
        (s : ℝ) = t ∧ ∃ p : φ.Carrier,
          scalarCurv reg.g a = |(t : ℝ)| * metricScalarAt (φ.metric s) p

/-- **Child (scalar lower bound in the regular charts).** In every regular chart `φ` of the
limit `𝒳_{<0}`, at every chart time `s` and every real `T` with `-s < T` and `T < T_∞`:
`R_{φ.metric s} ≥ -n / (2 (s + T))`.
*Source:* Bamler I, `Lem_lower_scal` (`R ≥ -n / (2(t - t₀))`), used at l.7655.
*Why true:* the rows are Ricci flows of closed `n`-manifolds on `(-Tᵢ, 0)` with `Tᵢ → T_∞`, so
eventually `Tᵢ > T` and `R_{g_{i,s}} ≥ -n / (2(s + Tᵢ)) ≥ -n / (2(s + T))` on the whole row
(`scalar_ge_of_past_room`). The `𝔽`-convergence is smooth on `ℛ` (Bamler II, Thm 9.31), so the
chart metric at `(p, s)` is a `C²`-limit of pulled-back row metrics and the bound passes to the
limit, as in `lem222_regularChart_dim_and_scalar_nonneg` for `LimitRow`.
*Size:* 200-400 lines (a slice engine for `NoncollapsedRFLimit`, e.g. through the proved row
bridge for `T_∞ = ∞`; for `T_∞ < ∞` the finite bridge is not available). -/
def Box218ChartScalarLowerStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas, ∀ (s : φ.times) (T : ℝ), -(s : ℝ) < T →
      ENNReal.ofReal T < Tinf → ∀ p : φ.Carrier,
        -(n : ℝ) / (2 * ((s : ℝ) + T)) ≤ metricScalarAt (φ.metric s) p

/-! ## The glue -/

/-- The bound `-n|t| / (2(t + T))` tends to `0` as `t ↗ 0`. -/
theorem box218_scalarLowerBound_tendsto (n : ℕ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun t : ℝ => -((n : ℝ) * (-t) / (2 * (t + T)))) (𝓝[<] 0) (𝓝 0) := by
  have h2 : (2 : ℝ) * (0 + T) ≠ 0 := by positivity
  have hc : ContinuousAt (fun t : ℝ => -((n : ℝ) * (-t) / (2 * (t + T)))) 0 := by
    refine ((continuousAt_const.mul continuousAt_id.neg).div
      (continuousAt_const.mul (continuousAt_id.add continuousAt_const)) ?_).neg
    exact h2
  convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2
  simp

/-- **`Box218ScalarNonnegStatement`** (`R_X ≥ 0`, l.7655) over the scaled transfer and the chart
scalar lower bound. -/
theorem box218ScalarNonneg_of_children (htr : Box218ScalarScaledTransferStatement)
    (hlow : Box218ChartScalarLowerStatement) : Box218ScalarNonnegStatement := by
  intro n _ Y₀ τ₀ Tinf L _W _hW hI X _ _ _ Sm reg hiff hmet a
  obtain ⟨T, -, hT0, hTlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp L.Tinf_pos
  have hTpos : 0 < T := ENNReal.ofReal_pos.mp hT0
  have key : ∀ t : ℝ, t ∈ Ioo (-T) 0 →
      -((n : ℝ) * (-t) / (2 * (t + T))) ≤ scalarCurv reg.g a := by
    intro t ht
    have htmem : t ∈ L.limit.times := by
      rw [L.times_eq]
      exact ⟨ht.2, (ENNReal.ofReal_le_ofReal (by linarith [ht.1])).trans_lt hTlt⟩
    obtain ⟨φ, hφ, s, hs, p, hp⟩ := htr L hI X Sm reg hiff hmet a ⟨t, htmem⟩
    have hst : (s : ℝ) = t := hs
    have hb := hlow L φ hφ s T (by rw [hst]; linarith [ht.1]) hTlt p
    have hb' : -(n : ℝ) / (2 * (t + T)) ≤ metricScalarAt (φ.metric s) p := by
      have h' : -(n : ℝ) / (2 * (t + T)) = -(n : ℝ) / (2 * ((s : ℝ) + T)) := by rw [hst]
      rw [h']
      exact hb
    rw [hp]
    have habs : |((⟨t, htmem⟩ : L.limit.times) : ℝ)| = -t := abs_of_neg ht.2
    rw [habs]
    have hmul := mul_le_mul_of_nonneg_left hb' (by linarith [ht.2] : (0 : ℝ) ≤ -t)
    have heq : -t * (-(n : ℝ) / (2 * (t + T))) = -((n : ℝ) * (-t) / (2 * (t + T))) := by ring
    linarith
  refine le_of_tendsto (box218_scalarLowerBound_tendsto n hTpos) ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : -T < 0)] with t ht
  exact key t ht

end RicciFlow.Bamler.Structure
