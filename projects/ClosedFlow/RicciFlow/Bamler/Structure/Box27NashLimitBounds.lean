/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27NashChildren
import RicciFlow.Bamler.Structure.Box27NashProofRowBounds
import RicciFlow.Bamler.Structure.Box210BoundsLimit

/-! # The bounds at the final point (`Box27NashLimitBoundsStatement`), over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5283–5291, at the final point `x'_∞ = x_∞` of `Thm_more_general_F_limit` (l.669–670), through
Bamler II, Theorem 9.21.

`box27NashLimitBounds_of_children` proves `Box27NashLimitBoundsStatement` over

* `Box27NashLimitFatouStatement` (the Fatou direction on a compact set of `R_{-τ} ∩ R*_{-τ}`
  from the rows `(μ_{i,-τ}, rowIntegrand)` to `(μ_{∞,-τ}, finalIntegrand)`), and
* `Box27NashLimitMeasurableStatement` (`finalIntegrand` is a.e. strongly measurable).

Proof (the glue of `box210BoundsLimit_of_children`, with `μ_∞` in place of `ν_{x'_∞}` and the
row bounds `box27NashRowBounds` in place of the kernel row bounds). Compacts
`G_j ⊆ R_{-τ} ∩ R*_{-τ}` with `μ_{∞,-τ}|_R(G_jᶜ) ≤ 1/(j+1)` (`final_tight`) and their
accumulations `H_j` exhaust `μ_{∞,-τ}|_R`. On each `H_j` the Fatou child gives
`∫_{H_j} ψ(f) dμ ≤ β` whenever the rows have `∫ ψ(f_k) dμ_k ≤ β` eventually; by monotone
continuity (`lintegral_le_of_monotone_exhaustion`) `∫ ψ(f) dμ ≤ β`. With `ψ(x) = max(-B - x, 0)`
and `β = 0` this is the floor `f ≥ -B` a.e., and with `ψ(x) = e^{x/2}` and `β = B` the integral
bound.

No weak-convergence shortcut replaces the Fatou child: `μ ↦ ∫ (dμ/dg)^{1/2} dg` is concave in
`μ`, so it is upper (not lower) semicontinuous under weak convergence (mass spreading out raises
it), and the reference measures `dg_{i,-τ}` live on different spaces. The lower bound needs the
local smooth convergence of the densities on `R*` (Bamler II, Theorem 9.21 (f)).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Child (the Fatou direction at the final point on a compact set of `R_{-τ} ∩ R*_{-τ}`)**
(Bamler III, l.5285–5291 with `ν_{x'_∞} = μ_∞`; Bamler II, Theorem 9.21 (a), (f)). Under the null
condition, for `τ` with `-τ, -τ/2` limit times, a compact `G ⊆ R_{-τ} ∩ R*_{-τ}`, a continuous
`ψ` and `β`: if for large `k` the row integrals `∫ ψ(f_k) dμ_{k,-τ}` are at most `β`, then
`∫_G ψ(f) dμ_{∞,-τ} ≤ β`.

*Why true.* The proof of `setLIntegral_le_of_rows` with `μ` in place of `ν_x`. In a chart of the
atlas near `G`, `μ_{o,-τ}` has the density `v_o = nonterminalDensity` (journal Theorem 9.12 (d),
`comap_eq_withDensity_nonterminalDensity`), and `v_k ∘ ψ_k → v_∞` locally uniformly
(`ConvergenceChart.nonterminalDensity_tendsto`, Theorem 9.21 (f)); `v_∞ > 0` on `R`
(reproduction from `-τ/2` with `K > 0` on `R`). On `R` the reproduction integral defining
`finalIntegrand` is `v_∞` a.e. (Tonelli over `μ_{∞,-τ} = ∫ ν_{y;-τ} dμ_{∞,-τ/2}(y)` with
`ν_{y;-τ} = K(y; ·) dg`), and on the smooth rows `rowIntegrand = -log v_k - c`. So
`ψ(f_k) ∘ ψ_k → ψ(f)` uniformly on chart compacts, the volume forms converge (Theorem 9.21 (a)),
and `∫_G ψ(f) dμ ≤ liminf ∫_{ψ_k(G)} ψ(f_k) dμ_k + ε ≤ β + ε` (the integrands `ofReal ∘ ψ` are
nonnegative, so restricting the row integral to `ψ_k(G)` only lowers it). -/
def Box27NashLimitFatouStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial),
    (∀ (t : L.limit.times) (x : L.flow.Slice t) (s : ℝ) (hs : s ∈ L.limit.times)
      (hst : s < (t : ℝ)),
      L.flow.kernel ⟨s, hs⟩ t hst.le x
        {y | (⟨⟨s, hs⟩, y⟩ : L.flow.SpaceTime) ∉
          smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0) →
    ∀ (τ : ℝ) (h : 0 < τ ∧ -τ ∈ L.limit.times ∧ -(τ / 2) ∈ L.limit.times)
      (ψ : ℝ → ℝ), Continuous ψ → ∀ β : ℝ≥0∞,
      (∀ᶠ k in atTop, ∀ hk : 0 < τ ∧ -τ ∈ limitTimes (L.toSmoothSeq.T k) ∧
          -(τ / 2) ∈ limitTimes (L.toSmoothSeq.T k),
        ∫⁻ z, ENNReal.ofReal (ψ (L.toSmoothSeq.rowIntegrand k τ hk z))
          ∂L.toSmoothSeq.rowBaseMeasure k τ hk ≤ β) →
      ∀ G : Set (L.flow.Slice ⟨-τ, h.2.1⟩), IsCompact G →
        G ⊆ regularSlice L.flow ⟨-τ, h.2.1⟩ →
        (∀ y ∈ G, (⟨⟨-τ, h.2.1⟩, y⟩ : L.flow.SpaceTime) ∈
          smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible') →
        ∫⁻ z in G, ENNReal.ofReal (ψ (L.finalIntegrand τ h z)) ∂L.finalBaseMeasure τ h ≤ β

/-- **Child (`finalIntegrand` is a.e. strongly measurable)** against `μ_{∞,-τ}|_{R_{-τ}}`, under
the null condition.

*Why true.* By Tonelli over the reproduction formula, `μ_{∞,-τ}|_R`-a.e. the reproduction
integral equals the density `v = nonterminalDensity` of `μ_{∞,-τ}`, so `finalIntegrand` agrees
a.e. with `-log v - (n/2) log(4πτ)`; `v` is continuous on each chart slice
(`continuous_nonterminalDensity`), and `μ_{∞,-τ}` is carried by countably many chart slice
images (`R*_{-τ}` has full measure by `final_null` and is covered by the atlas, Bamler II,
Theorem 9.21). -/
def Box27NashLimitMeasurableStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial),
    (∀ (t : L.limit.times) (x : L.flow.Slice t) (s : ℝ) (hs : s ∈ L.limit.times)
      (hst : s < (t : ℝ)),
      L.flow.kernel ⟨s, hs⟩ t hst.le x
        {y | (⟨⟨s, hs⟩, y⟩ : L.flow.SpaceTime) ∉
          smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0) →
    ∀ (τ : ℝ) (h : 0 < τ ∧ -τ ∈ L.limit.times ∧ -(τ / 2) ∈ L.limit.times),
      AEStronglyMeasurable (L.finalIntegrand τ h) (L.finalBaseMeasure τ h)

/-- **`Box27NashLimitBoundsStatement` over the Fatou and measurability children.** See the
module docstring. -/
theorem box27NashLimitBounds_of_children (hFatou : Box27NashLimitFatouStatement)
    (hMeas : Box27NashLimitMeasurableStatement) : Box27NashLimitBoundsStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn hnull τ h
  have hτT : ENNReal.ofReal τ < Tinf := by
    have h1 := h.2.1
    rw [L.times_eq] at h1
    simpa using h1.2
  obtain ⟨B, hB0, hrow⟩ := box27NashRowBounds L τ h.1 hτT
  refine ⟨B, hB0, ?_⟩
  set ν := L.finalBaseMeasure τ h with hν
  set f := L.finalIntegrand τ h with hf
  -- the compact exhaustion
  have ht := fun j : ℕ => L.final_tight hS hIn hnull τ h (1 / ((j : ℝ) + 1)) (by positivity)
  choose Gj hGc hGR hGs hGm using ht
  set H : ℕ → Set (L.flow.Slice ⟨-τ, h.2.1⟩) := accumulate Gj with hH
  have hHc : ∀ j, IsCompact (H j) := isCompact_accumulate hGc
  have hHm : ∀ j, MeasurableSet (H j) := fun j => (hHc j).isClosed.measurableSet
  have hHmono : Monotone H := monotone_accumulate
  have hHR : ∀ j, H j ⊆ regularSlice L.flow ⟨-τ, h.2.1⟩ := fun j y hy => by
    obtain ⟨i, -, hi⟩ := mem_accumulate.1 hy
    exact hGR i hi
  have hHs : ∀ j, ∀ y ∈ H j, (⟨⟨-τ, h.2.1⟩, y⟩ : L.flow.SpaceTime) ∈
      smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible' := fun j y hy => by
    obtain ⟨i, -, hi⟩ := mem_accumulate.1 hy
    exact hGs i y hi
  set U := ⋃ j, H j with hUdef
  have hUnull : ν Uᶜ = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from hε)
    rw [zero_add]
    calc ν Uᶜ ≤ ν (Gj j)ᶜ := measure_mono (compl_subset_compl.2 fun y hy =>
          mem_iUnion.2 ⟨j, subset_accumulate hy⟩)
      _ ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := hGm j
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hj.le
      _ = ε := ENNReal.ofReal_coe_nnreal
  have hfm : AEStronglyMeasurable f ν := hMeas L hS hIn hnull τ h
  have hbound : ∀ (ψ : ℝ → ℝ), Continuous ψ → ∀ β : ℝ≥0∞,
      (∀ᶠ k in atTop, ∀ hk : 0 < τ ∧ -τ ∈ limitTimes (L.toSmoothSeq.T k) ∧
          -(τ / 2) ∈ limitTimes (L.toSmoothSeq.T k),
        ∫⁻ z, ENNReal.ofReal (ψ (L.toSmoothSeq.rowIntegrand k τ hk z))
          ∂L.toSmoothSeq.rowBaseMeasure k τ hk ≤ β) →
      ∫⁻ y, ENNReal.ofReal (ψ (f y)) ∂ν ≤ β := fun ψ hψ β hr =>
    lintegral_le_of_monotone_exhaustion _ H hHm hHmono hUnull fun j =>
      hFatou L hS hIn hnull τ h ψ hψ β hr (H j) (hHc j) (hHR j) (hHs j)
  -- the floor
  have hfloor : ∫⁻ y, ENNReal.ofReal (max (-B - f y) 0) ∂ν ≤ 0 := by
    refine hbound (fun x => max (-B - x) 0)
      ((continuous_const.sub continuous_id).max continuous_const) 0 ?_
    filter_upwards [hrow] with k hk
    intro hk'
    obtain ⟨h1, -, -⟩ := hk hk'
    refine (lintegral_congr_ae (h1.mono fun y hy => ?_)).trans_le (le_of_eq lintegral_zero)
    rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
  have hexp : ∫⁻ y, ENNReal.ofReal (Real.exp (f y / 2)) ∂ν ≤ ENNReal.ofReal B := by
    refine hbound (fun x => Real.exp (x / 2))
      (Real.continuous_exp.comp (continuous_id.div_const 2)) _ ?_
    filter_upwards [hrow] with k hk
    intro hk'
    obtain ⟨-, h2, h3⟩ := hk hk'
    rw [← ofReal_integral_eq_lintegral_ofReal h2
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal h3
  have hnn : 0 ≤ᵐ[ν] fun y => Real.exp (f y / 2) := ae_of_all _ fun _ => (Real.exp_pos _).le
  have hgm : AEStronglyMeasurable (fun y => Real.exp (f y / 2)) ν :=
    (Real.continuous_exp.comp (continuous_id.div_const 2)).comp_aestronglyMeasurable hfm
  refine ⟨?_, ⟨hgm, (hasFiniteIntegral_iff_ofReal hnn).2
    (hexp.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  · have hm : AEMeasurable (fun y => ENNReal.ofReal (max (-B - f y) 0)) ν :=
      ((continuous_const.sub continuous_id).max continuous_const).comp_aestronglyMeasurable hfm
        |>.aemeasurable.ennreal_ofReal
    have h0 := (lintegral_eq_zero_iff' hm).1 (le_antisymm hfloor bot_le)
    filter_upwards [h0] with y hy
    have h1 : max (-B - f y) 0 ≤ 0 := ENNReal.ofReal_eq_zero.1 hy
    linarith [le_max_left (-B - f y) 0]
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hgm]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hexp

end RicciFlow.Bamler.Structure
