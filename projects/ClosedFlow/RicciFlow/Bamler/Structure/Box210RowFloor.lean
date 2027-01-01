/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210Bounds
import RicciFlow.Bamler.Structure.Box210RowFloorTransport
import RicciFlow.Bamler.Structure.NashFloorRow
import RicciFlow.Bamler.Structure.OriginalParabolicEntropy
import RicciFlow.Bamler.Entropy.BasicProperties
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting
import RicciFlow.Bamler.Structure.BoxThm25

/-! # The uniform Nash floor at converging row points, in the setting of Subsection 2.3

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.663–665, `Lem_conv_P_star` (l.4476) and
`Prop_NN_variation_bound`; Bamler I, arXiv:2008.07093v3, Corollary 5.11 and Proposition 5.2
(the two-scale bound under a scalar lower bound, as in Theorem 5.9).

`box210BoundsRowFloor_of_children` proves `Box210BoundsRowFloorStatement` (`Box210Bounds.lean`)
over one statement-only child, `Box210RowPoleStatement` (the approximating poles of l.663–665).

The proof. Write `t_∞ = t'_∞`, pick a limit time `a' < t_∞ - τ` and `d = t_∞ - a'`; the
comparison time is `r = a' + d/2`.

1. For each row `k` the child gives a pole `(y_k, t''_k)` with `t''_k ≥ max(-τ₀/2, t'_k)`,
   `d_{W_1}(μ_{k, t''_k}, δ_{y_k}) ≤ 1` and `𝒩_{y_k, t''_k}(t''_k + τ₀) ≥ -Y₀ - 1` by (2.13).
2. `Lem_conv_P_star` (`exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt`, the source
   distances being finite through the pole) gives `A₀` with `d_{W_1}(μ_{k,r}, ν_{x'_k; r}) < A₀`
   for large `k`; so `d_{W_1}(ν_{y_k; r}, ν_{x'_k; r}) < 1 + A₀` and `x'_k` lies in
   `P*(y_k, t''_k; 1 + A₀, -(t''_k - r), 0)` in the row flow.
3. Bamler I, Corollary 5.11 (`pointedNashEntropy_ge_of_original_parabolicNeighborhood`) at
   `δ = min(τ₀/2, d/8)` gives `𝒩_{x'_k, t'_k}(σ) ≥ -Y₁`, `σ = min(δ, τ)`, with `Y₁` uniform since
   `t''_k - r ≤ -r` (`waitingTransportNashBudget_mono`).
4. The two-scale bound (Bamler I, Proposition 5.2, `two_scale`) with `R ≥ -n/(2c)` on
   `[t'_k - τ, t'_k]`, `c = (t_∞ - τ - a')/2` (`scalar_ge_of_past_room`), passes from `σ` to `τ`.

No subsequence is taken.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy DifferentialGeometry.Geometry.Curvature
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Child (approximating poles for a conjugate heat flow)** (Bamler III, l.663–665). For a
row `i` of a `SmoothSeq`, a scale `τ ∈ (0, T_i)`, any `b < 0` and `ε > 0`, there is a point
`(y, t)` of the row with `t ≥ b`, `t > -τ`, `d_{W_1}^{g_t}(μ_{i,t}, δ_y) ≤ ε` and
`𝒩_{y,t}(t + τ) ≥ 𝒩_{(μ_{i,t})}(τ) - ε`.

*Why true.* `Var(μ_{i,t}) → 0` as `t ↗ 0` (`variance_tendsto`), and for each `t` some `y` has
`∫ d_{g_t}(y, ·)² dμ_{i,t} ≤ Var(μ_{i,t})`, so `d_{W_1}(μ_{i,t}, δ_y) ≤ Var(μ_{i,t})^{1/2} → 0`.
For `t > -τ/2`, the transport distance is non-increasing backwards, so
`d_{W_1}(ν_{y,t; -τ/2}, μ_{i,-τ/2}) → 0`. The densities at `-τ` are
`K(y,t; ·, -τ) = ∫ K(w, -τ/2; ·, -τ) dν_{y,t;-τ/2}(w)` and
`v = ∫ K(w, -τ/2; ·, -τ) dμ_{i,-τ/2}(w)`; `w ↦ K(w, -τ/2; z, -τ)` is Lipschitz uniformly in
`z` on the compact `M_i`, so `K(y,t; ·, -τ) → v` uniformly, and `v > 0` is continuous. Hence
`𝒩_{y,t}(t + τ) = -∫ log K dν - (n/2) log(4π(t + τ)) - n/2 → 𝒩_{(μ_{i,t})}(τ)`. -/
def Box210RowPoleStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (S : SmoothSeq n) (i : ℕ) {τ : ℝ}, 0 < τ → ENNReal.ofReal τ < S.T i →
    ∀ {b ε : ℝ}, b < 0 → 0 < ε →
      ∃ (t : limitTimes (S.T i)) (y : S.M i), b ≤ (t : ℝ) ∧ -τ < (t : ℝ) ∧
        wassersteinOnePrimal ((S.μ i).probability t)
            (Measure.dirac (show (S.rowFlow i).Slice t from y)).toProbabilityMeasure ≤
          ENNReal.ofReal ε ∧
        S.rowNash i τ - ε ≤ pointedNashEntropy (S.g i) (S.K i) (-τ) t y

/-- **The uniform Nash floor at converging row points, over the approximating poles.** -/
theorem box210BoundsRowFloor_of_children (hpole : Box210RowPoleStatement) :
    Box210BoundsRowFloorStatement := by
  intro n _ Y₀ τ₀ Tinf L t' x' hconv τ hτ hb
  have hτ₀ := L.τ₀_pos
  set tinf : ℝ := (t' none : ℝ) with htinf_def
  have htinf : tinf ∈ limitTimes Tinf := L.limit.subset (t' none).2
  obtain ⟨a', ha', ha't⟩ := limitTimes_leftOpen Tinf _ (L.limit.subset hb)
  set d : ℝ := tinf - a' with hd_def
  have hd : τ < d := by rw [hd_def]; linarith
  set rW : ℝ := a' + d / 2 with hrW
  set bW : ℝ := a' + 3 * d / 4 with hbW
  have hrb : rW < bW := by rw [hrW, hbW]; linarith
  have hbt : bW < tinf := by rw [hbW]; linarith
  have hwinL : Icc rW bW ⊆ L.limit.times := fun r hr => L.fullyDefined
    ((limitTimes_ordConnected _).out ha' htinf ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hC : ∀ a b : ℝ, Icc a b ⊆ L.limit.times → volume (Icc a b \ limitTimes Tinf) = 0 :=
    fun a b h => by rw [sdiff_eq_empty.2 (h.trans L.limit.subset), measure_empty]
  -- the poles
  have hneg : ∀ k, max (-τ₀ / 2) (t' (some k) : ℝ) < 0 := fun k =>
    max_lt (by linarith) ((pairFamily L.toSmoothSeq Tinf L.limit (some k)).subset
      (t' (some k)).2).1
  choose tp yp htp using fun k => hpole L.toSmoothSeq k hτ₀ (L.τ₀_lt k) (hneg k) one_pos
  have htk_le : ∀ k, (t' (some k) : ℝ) ≤ tp k := fun k => (le_max_right _ _).trans (htp k).1
  have htp_low : ∀ k, -τ₀ / 2 ≤ (tp k : ℝ) := fun k => (le_max_left _ _).trans (htp k).1
  -- the source distances are finite
  have hfin : ∀ᶠ k in atTop, ∀ (s : (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times)
      (hs : s ≤ t' (some k)),
      wassersteinOnePrimal
        ((pairFamily L.toSmoothSeq Tinf L.limit (some k)).conjugate.probability s)
        ((pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow.kernelProbability s
          (t' (some k)) hs (x' (some k))) ≠ ∞ :=
    Eventually.of_forall fun k s hs => ne_of_eq_of_ne
      (wassersteinOnePrimal_support_conjugate_kernel (L.toSmoothSeq.μ k) s (t' (some k)) hs
        (x' (some k)))
      (wassersteinOnePrimal_conjugate_kernel_ne_top_of_dirac (L.toSmoothSeq.rowFlow k)
        (isHConcentrated_metricFlowOfRicciFlowOn _ _ _) _ s (t' (some k)) (tp k) hs
        (le_trans (show (s : ℝ) ≤ t' (some k) from hs) (htk_le k)) (x' (some k)).val (yp k)
        ENNReal.ofReal_ne_top (htp k).2.2.1)
  -- `Lem_conv_P_star`
  obtain ⟨A₀, hA⟩ := exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt (C := L.C) hC
    (fun o => (pairFamily L.toSmoothSeq Tinf L.limit o).conjugate)
    L.converges.conjugateFlowConvergesWithinOnCompacts (fun o => ⟨t' o, x' o⟩) hconv hrb hwinL
    hbt hfin
  -- the constants
  set nn : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) with hnn
  set c : ℝ := (tinf - τ - a') / 2 with hc_def
  have hc : 0 < c := by rw [hc_def]; linarith
  let δ : ℝ≥0 := ⟨min (τ₀ / 2) (d / 8), le_min (by linarith) (by linarith)⟩
  have hδ : (0 : ℝ) < δ := lt_min (by linarith) (by linarith)
  have hδτ₀ : (δ : ℝ) ≤ τ₀ / 2 := min_le_left _ _
  have hδd : (δ : ℝ) ≤ d / 8 := min_le_right _ _
  set σ : ℝ := min (δ : ℝ) τ with hσ_def
  have hσ : 0 < σ := lt_min hδ hτ
  have hσδ : σ ≤ δ := min_le_left _ _
  have hστ : σ ≤ τ := min_le_right _ _
  set Rmin : ℝ := -nn / (2 * c) with hRmin
  let A : ℝ≥0 := 1 + A₀
  have hA_eq : ((A : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 1 + A₀ := by simp [A]
  let Tmax : ℝ≥0 := (-rW).toNNReal
  refine ⟨waitingTransportNashBudget (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) (Y₀ + 1)
      (A / NNReal.sqrt δ) (Tmax / δ) +
    nn / 2 * Real.log (τ / σ * (1 - 2 * Rmin / nn * (τ - σ))), ?_⟩
  -- the eventual properties
  have haa : Icc a' a' ⊆ (none : Option ℕ).elim (limitTimes Tinf)
      (fun i => limitTimes (L.toSmoothSeq.T i)) := by
    intro y hy
    rw [le_antisymm hy.2 hy.1]
    exact ha'
  have hev_a : ∀ᶠ k in atTop, a' ∈ limitTimes (L.toSmoothSeq.T k) :=
    (L.converges a' a' haa).2.1.mono fun _ hk => hk.1 (left_mem_Icc.2 le_rfl)
  have hTt : Tendsto (fun k => ((t' (some k) : ℝ))) atTop (𝓝 tinf) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have hev_room : ∀ᶠ k in atTop, a' + c ≤ (t' (some k) : ℝ) - τ := by
    have hlt : a' + c < tinf - τ := by rw [hc_def]; linarith
    filter_upwards [(hTt.sub_const τ).eventually (lt_mem_nhds hlt)] with k hk
    exact hk.le
  have hrt : rW < tinf := by rw [hrW]; linarith
  filter_upwards [hA, hev_a, hev_room, hTt.eventually (lt_mem_nhds hrt)]
    with k hkA hak hroom hkr
  have htk : (t' (some k) : ℝ) ∈ limitTimes (L.toSmoothSeq.T k) :=
    (pairFamily L.toSmoothSeq Tinf L.limit (some k)).subset (t' (some k)).2
  have hrT : rW ≤ tp k := by linarith [htk_le k]
  let Tm : ℝ≥0 := ((tp k : ℝ) - rW).toNNReal
  have hTm : (tp k : ℝ) - (Tm : ℝ) = rW := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hrT)]
    ring
  have hwinr : Icc a' (t' (some k) : ℝ) ⊆ limitTimes (L.toSmoothSeq.T k) := fun r hr =>
    (limitTimes_ordConnected _).out hak htk hr
  have haP : (tp k : ℝ) - (Tm : ℝ) ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times := by
    rw [hTm]
    exact hwinr ⟨by rw [hrW]; linarith, hkr.le⟩
  have hle : (⟨_, haP⟩ : (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times) ≤
      t' (some k) :=
    show (tp k : ℝ) - (Tm : ℝ) ≤ t' (some k) by rw [hTm]; exact hkr.le
  have hsT : (⟨_, haP⟩ : limitTimes (L.toSmoothSeq.T k)) ≤ tp k :=
    show (tp k : ℝ) - (Tm : ℝ) ≤ tp k from sub_le_self _ Tm.coe_nonneg
  have hW1 := (wassersteinOnePrimal_support_conjugate_kernel (L.toSmoothSeq.μ k) _ _ hle
    (x' (some k))).symm.trans_lt (hkA ⟨_, haP⟩ hTm.le hle)
  have hW2 := wassersteinOnePrimal_kernel_kernel_lt_of_dirac (L.toSmoothSeq.rowFlow k)
    (L.toSmoothSeq.μ k) ⟨_, haP⟩ (t' (some k)) (tp k) hle hsT (x' (some k)).val (yp k)
    ENNReal.ofReal_ne_top (htp k).2.2.1 hW1
  -- Bamler I, Corollary 5.11 at the scale `σ`
  set aS : ℝ := min a' (-τ₀) with haS_def
  have hτ₀k : -τ₀ ∈ limitTimes (L.toSmoothSeq.T k) :=
    ⟨by linarith, by rw [neg_neg]; exact L.τ₀_lt k⟩
  have haS : aS ∈ limitTimes (L.toSmoothSeq.T k) := by
    rcases min_choice a' (-τ₀) with h | h <;> rw [haS_def, h]
    · exact hak
    · exact hτ₀k
  have hslab : Icc aS (tp k : ℝ) ⊆ (L.rowTimeInterval k).carrier := fun r hr =>
    (limitTimes_ordConnected _).out haS (tp k).2 hr
  have hwait : aS ≤ (tp k : ℝ) - Tm - 2 * (δ : ℝ) := by
    rw [hTm, hrW]
    linarith [min_le_left a' (-τ₀)]
  have hρ : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  have hsq : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ.le
  have hN : -(Y₀ + 1) ≤ pointedNashEntropy (L.rowSolution k).base.metric (L.K k)
      ((tp k : ℝ) - ((tp k : ℝ) + τ₀)) (tp k) (yp k) := by
    rw [show (tp k : ℝ) - ((tp k : ℝ) + τ₀) = -τ₀ by ring]
    have h1 := (htp k).2.2.2
    have h2 := L.noncollapsed k
    change -(Y₀ + 1) ≤ pointedNashEntropy (L.toSmoothSeq.g k) (L.toSmoothSeq.K k) (-τ₀)
      (tp k) (yp k)
    linarith
  have hN5 := pointedNashEntropy_ge_of_original_parabolicNeighborhood (L.rowSolution k)
    (limitTimes_ordConnected _) interior_subset (L.toSmoothSeq.isRicciFlowOn k)
    (L.toSmoothSeq.isKernel k) (tp k) (t' (some k)) A Tm δ (by exact_mod_cast hδ)
    (τ₀ := (tp k : ℝ) + τ₀) hslab hwait (by linarith [htp_low k])
    (by linarith [min_le_right a' (-τ₀)])
    hρ (by rw [hsq]; exact hσδ) (yp k) (x' (some k)).val
    ⟨show (tp k : ℝ) - (Tm : ℝ) ≤ t' (some k) from hle, by simpa using htk_le k,
      hW2.trans_eq hA_eq.symm⟩ hN
  rw [hsq] at hN5
  have hmono : Tm / δ ≤ Tmax / δ := by
    gcongr
    exact Real.toNNReal_le_toNNReal (by linarith [(tp k).2.1])
  have hbud := waitingTransportNashBudget_mono (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
    (Y₀ + 1) (A / NNReal.sqrt δ) hmono
  -- the two-scale bound from `σ` to `τ`
  have hwin2 : Icc ((t' (some k) : ℝ) - τ) (t' (some k)) ⊆ limitTimes (L.toSmoothSeq.T k) :=
    fun r hr => hwinr ⟨by linarith [hr.1], hr.2⟩
  have hP := pointedNashBasicProperties_on_interval (L.toSmoothSeq.isRicciFlowOn k)
    (L.toSmoothSeq.isKernel k) (sub_lt_self _ hτ) hwin2 (x' (some k)).val
  have hR : ∀ s ∈ Icc ((t' (some k) : ℝ) - τ) ((t' (some k) : ℝ) - σ), ∀ y,
      Rmin ≤ metricScalarAt (L.toSmoothSeq.g k s) y := fun s hs y =>
    scalar_ge_of_past_room (L.toSmoothSeq.isRicciFlowOn k) hc (by linarith [hs.1])
      (fun r hr => hwinr ⟨hr.1, by linarith [hr.2, hs.2]⟩) y
  obtain ⟨-, h2, -⟩ := hP.two_scale σ τ Rmin hσ hστ (by linarith) hR
  change -(Y₀ + 1) ≤ _ at hN
  change _ ≤ pointedNashEntropy (L.toSmoothSeq.g k) (L.toSmoothSeq.K k) _ _ _ at hN5
  change _ ≤ pointedNashEntropy (L.toSmoothSeq.g k) (L.toSmoothSeq.K k) _ _ _
  linarith

end RicciFlow.Bamler.Structure
