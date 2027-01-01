/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27NashChildren
import RicciFlow.Bamler.Structure.Box210RowPole
import RicciFlow.Bamler.Structure.Box210BoundsIdent
import RicciFlow.Bamler.Structure.Box210RowFloor

/-! # The (N1) row bounds of Theorem 2.14: `Box27NashFinalRowBoundsStatement`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.663–671 and l.5283–5291, with
`Lem_conv_P_star` (l.4476) at the final point `x_∞` (`ν_{x_∞;t} = μ_{∞,t}`, l.646–648).

* `NoncollapsedRFLimit.eventually_final_wasserstein_lt`: the final-point form of
  `Lem_conv_P_star`. If `(x'_k, t'_k) → x_∞` within `L.C`, then for a window `[a, b]` of limit
  times, eventually `d_{W_1}(μ_{k,s}, ν_{x'_k; s}) < 3` for every row time `s ≤ a`. Both the
  conjugate flows `μ_k` and the kernels `ν_{x'_k}` converge within `L.C` to `μ_∞` on `[a, b]`;
  at one common good time `s' ∈ (a, b)` along a further subsequence both embedded distances to
  `μ_{∞,s'}` are `≤ 1`, and `s ↦ d_{W_1}(μ_{k,s}, ν_{x'_k;s})` is nondecreasing.
* `NoncollapsedRFLimit.exists_row_nashFloor`: the proof of `box210BoundsRowFloor_of_children`
  for one row point, with a floor `Y` depending only on `τ` and a limit time `a' < -τ`.
* `NoncollapsedRFLimit.eventually_final_nashFloor`: the floor at row points converging to `x_∞`.
* `box27NashFinalRowBounds`: `Box27NashFinalRowBoundsStatement`, from the floor,
  `kernelPotential_bounds_of_nashFloor` and `box210BoundsRowIdent`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **`Lem_conv_P_star` at the final point.** See the module docstring. -/
theorem NoncollapsedRFLimit.eventually_final_wasserstein_lt {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    {t' : ∀ i, limitTimes (L.toSmoothSeq.T i)}
    {x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)} (hc : L.ConvergesToFinal t' x')
    {a b : ℝ} (hab : a < b) (hwin : Icc a b ⊆ L.limit.times) :
    ∀ᶠ k in atTop, ∀ (s : (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times),
      (s : ℝ) ≤ a → ∀ hs : s ≤ t' k,
        wassersteinOnePrimal
          ((pairFamily L.toSmoothSeq Tinf L.limit (some k)).conjugate.probability s)
          ((pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow.kernelProbability s (t' k) hs
            (x' k)) < 3 := by
  by_contra hbad
  rw [not_eventually] at hbad
  obtain ⟨ns, hns, hBn⟩ := extraction_of_frequently_atTop hbad
  have hμc := L.converges.conjugateFlowConvergesWithinOnCompacts a b hwin
  have hνc := hc.2 a b hwin
  obtain ⟨κ, hκ, Nμ, hNμ, hμstrict⟩ := hμc.exists_subsequence_ae_strict hns
  obtain ⟨ψ, hψ, Ny, hNy, hystrict⟩ := hνc.exists_subsequence_ae_strict (hns.comp hκ)
  have hnull : volume (Nμ ∪ Ny) = 0 := measure_union_null hNμ hNy
  obtain ⟨s, hs, hsbad⟩ := exists_mem_Ioo_notMem_of_volume_eq_zero hnull hab
  have hsc : s ∈ Icc a b := Ioo_subset_Icc_self hs
  have hsA : s ∈ limitTimes Tinf := L.limit.subset (hwin hsc)
  obtain ⟨hμmem, hμW⟩ := hμstrict s ⟨⟨hwin hsc, hsA, hsc⟩, fun h => hsbad (Or.inl h)⟩
  obtain ⟨hymem, hyW⟩ := hystrict s ⟨⟨hwin hsc, hsA, hsc⟩, fun h => hsbad (Or.inr h)⟩
  have hall := ((hψ.tendsto_atTop.eventually hμmem).and hymem).and
    ((hψ.tendsto_atTop.eventually (hμW 1 one_pos)).and (hyW 1 one_pos))
  obtain ⟨k, ⟨hμm, hym⟩, hμe, hye⟩ := hall.exists
  set m := ns (κ (ψ k)) with hm
  have hB := hBn (κ (ψ k))
  simp only [not_forall, not_lt] at hB
  obtain ⟨s₀, hs₀a, hs₀, hW3⟩ := hB
  have hsn : s ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some m)).times := hμm.1
  have hst : s < (t' m : ℝ) := hym.1.2
  let sm : (pairFamily L.toSmoothSeq Tinf L.limit (some m)).times := ⟨s, hsn⟩
  have hss : s₀ ≤ sm := show (s₀ : ℝ) ≤ s from hs₀a.trans hs.1.le
  have hsm : sm ≤ t' m := show s ≤ (t' m : ℝ) from hst.le
  have hmono := conjugate_kernel_wassersteinOnePrimal_mono
    (pairFamily L.toSmoothSeq Tinf L.limit (some m)).flow
    (pairFamily L.toSmoothSeq Tinf L.limit (some m)).conjugate s₀ sm (t' m) hss hsm (x' m)
  set C' := L.C.restrictTime (inter_subset_left : limitTimes Tinf ∩ Icc a b ⊆ limitTimes Tinf)
    with hC'
  have hc : s ∈ C'.commonTimes (some m) none := hμm.2
  have hi := C'.isometry_embedding (some m) ⟨s, hc.1⟩
  have hj := C'.isometry_embedding none ⟨s, hc.2⟩
  let s' : L.limit.times := ⟨s, hwin hsc⟩
  have hcomp := wassersteinOnePrimal_le_add_map_costs
    ((pairFamily L.toSmoothSeq Tinf L.limit (some m)).conjugate.probability sm)
    ((pairFamily L.toSmoothSeq Tinf L.limit (some m)).flow.kernelProbability sm (t' m) hsm
      (x' m))
    (L.limit.conjugate.probability s') (L.limit.conjugate.probability s') hi hj
  rw [wassersteinOnePrimal_self, zero_add] at hcomp
  have e1 : wassersteinOnePrimal
      (((pairFamily L.toSmoothSeq Tinf L.limit (some m)).conjugate.probability sm).map
        (C'.embedding (some m) ⟨s, hc.1⟩))
      ((L.limit.conjugate.probability s').map (C'.embedding none ⟨s, hc.2⟩)) ≤ 1 :=
    hμe hsn (hwin hsc) hc
  have e2 : wassersteinOnePrimal
      (((pairFamily L.toSmoothSeq Tinf L.limit (some m)).flow.kernelProbability sm (t' m) hsm
        (x' m)).map (C'.embedding (some m) ⟨s, hc.1⟩))
      ((L.limit.conjugate.probability s').map (C'.embedding none ⟨s, hc.2⟩)) ≤ 1 :=
    hye ⟨hsn, hst⟩ (hwin hsc) hc
  have h2 : (1 : ℝ≥0∞) + 1 < 3 := by norm_num
  exact absurd (hW3.trans (hmono.trans (hcomp.trans (add_le_add e1 e2)))) (not_le.2 h2)

/-- **The uniform Nash floor at row points close to the conjugate heat flow** (Bamler III,
l.663–665 and `Prop_NN_variation_bound`; Bamler I, Corollary 5.11 and Proposition 5.2; the
proof of `box210BoundsRowFloor_of_children`). Fix `τ > 0` and a limit time `a' < -τ`. There is
one `Y` such that, on every row `k` with `a'` a row time, every point `(y, t)` with
`t > a'/2`, past room `a' + (-τ - a')/2 ≤ t - τ` and `d_{W_1}(μ_{k, a'/2}, ν_{y,t; a'/2}) < 3`
has `𝒩_{y,t}(τ) ≥ -Y`. -/
theorem NoncollapsedRFLimit.exists_row_nashFloor {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) {τ a' : ℝ} (hτ : 0 < τ)
    (ha't : a' < -τ) :
    ∃ Y : ℝ, ∀ (k : ℕ) (t : limitTimes (L.toSmoothSeq.T k)) (y : L.toSmoothSeq.M k),
      a' ∈ limitTimes (L.toSmoothSeq.T k) → a' + (-τ - a') / 2 ≤ (t : ℝ) - τ →
      a' + -a' / 2 < (t : ℝ) →
      (∀ (s : limitTimes (L.toSmoothSeq.T k)) (hs : s ≤ t), (s : ℝ) = a' + -a' / 2 →
        wassersteinOnePrimal ((L.toSmoothSeq.μ k).probability s)
          ((L.toSmoothSeq.rowFlow k).kernelProbability s t hs y) < 3) →
      -Y ≤ pointedNashEntropy (L.g k) (L.K k) ((t : ℝ) - τ) t y := by
  have hτ₀ := L.τ₀_pos
  set d : ℝ := -a' with hd_def
  have hd : τ < d := by rw [hd_def]; linarith
  set rW : ℝ := a' + d / 2 with hrW
  -- the constants
  set nn : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) with hnn
  set c : ℝ := (-τ - a') / 2 with hc_def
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
  let A : ℝ≥0 := 1 + 3
  have hA_eq : ((A : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 1 + 3 := by
    simp only [A, ENNReal.ofReal_one, ENNReal.coe_add, ENNReal.coe_one]
    rfl
  let Tmax : ℝ≥0 := (-rW).toNNReal
  refine ⟨waitingTransportNashBudget (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) (Y₀ + 1)
      (A / NNReal.sqrt δ) (Tmax / δ) +
    nn / 2 * Real.log (τ / σ * (1 - 2 * Rmin / nn * (τ - σ))), ?_⟩
  intro k t y hak hroom hkr hkA
  have htk : (t : ℝ) ∈ limitTimes (L.toSmoothSeq.T k) := t.2
  -- the pole, after `t`
  have hneg : max (-τ₀ / 2) (t : ℝ) < 0 := max_lt (by linarith) t.2.1
  obtain ⟨tp₀, yp₀, htp⟩ := box210RowPole L.toSmoothSeq k hτ₀ (L.τ₀_lt k) hneg one_pos
  have htk_le : (t : ℝ) ≤ tp₀ := (le_max_right _ _).trans htp.1
  have hrT : rW ≤ tp₀ := hkr.le.trans htk_le
  have htp_low : -τ₀ / 2 ≤ (tp₀ : ℝ) := (le_max_left _ _).trans htp.1
  let Tm : ℝ≥0 := ((tp₀ : ℝ) - rW).toNNReal
  have hTm : (tp₀ : ℝ) - (Tm : ℝ) = rW := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hrT)]
    ring
  have hwinr : Icc a' (t : ℝ) ⊆ limitTimes (L.toSmoothSeq.T k) := fun r hr =>
    (limitTimes_ordConnected _).out hak htk hr
  have haP : (tp₀ : ℝ) - (Tm : ℝ) ∈ limitTimes (L.toSmoothSeq.T k) := by
    rw [hTm]
    exact hwinr ⟨by rw [hrW, hd_def]; linarith, hkr.le⟩
  have hle : (⟨_, haP⟩ : limitTimes (L.toSmoothSeq.T k)) ≤ t :=
    show (tp₀ : ℝ) - (Tm : ℝ) ≤ t by rw [hTm]; exact hkr.le
  have hsT : (⟨_, haP⟩ : limitTimes (L.toSmoothSeq.T k)) ≤ tp₀ :=
    show (tp₀ : ℝ) - (Tm : ℝ) ≤ tp₀ from sub_le_self _ Tm.coe_nonneg
  have hW1 := hkA ⟨_, haP⟩ hle hTm
  have hW2 := wassersteinOnePrimal_kernel_kernel_lt_of_dirac (L.toSmoothSeq.rowFlow k)
    (L.toSmoothSeq.μ k) ⟨_, haP⟩ t (tp₀) hle hsT y (yp₀)
    ENNReal.ofReal_ne_top htp.2.2.1 hW1
  -- Bamler I, Corollary 5.11 at the scale `σ`
  set aS : ℝ := min a' (-τ₀) with haS_def
  have hτ₀k : -τ₀ ∈ limitTimes (L.toSmoothSeq.T k) :=
    ⟨by linarith, by rw [neg_neg]; exact L.τ₀_lt k⟩
  have haS : aS ∈ limitTimes (L.toSmoothSeq.T k) := by
    rcases min_choice a' (-τ₀) with h | h <;> rw [haS_def, h]
    · exact hak
    · exact hτ₀k
  have hslab : Icc aS (tp₀ : ℝ) ⊆ (L.rowTimeInterval k).carrier := fun r hr =>
    (limitTimes_ordConnected _).out haS (tp₀).2 hr
  have hwait : aS ≤ (tp₀ : ℝ) - Tm - 2 * (δ : ℝ) := by
    rw [hTm, hrW]
    linarith [min_le_left a' (-τ₀)]
  have hρ : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  have hsq : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ.le
  have hN : -(Y₀ + 1) ≤ pointedNashEntropy (L.rowSolution k).base.metric (L.K k)
      ((tp₀ : ℝ) - ((tp₀ : ℝ) + τ₀)) (tp₀) (yp₀) := by
    rw [show (tp₀ : ℝ) - ((tp₀ : ℝ) + τ₀) = -τ₀ by ring]
    have h1 := htp.2.2.2
    have h2 := L.noncollapsed k
    change -(Y₀ + 1) ≤ pointedNashEntropy (L.toSmoothSeq.g k) (L.toSmoothSeq.K k) (-τ₀)
      (tp₀) (yp₀)
    linarith
  have hN5 := pointedNashEntropy_ge_of_original_parabolicNeighborhood (L.rowSolution k)
    (limitTimes_ordConnected _) interior_subset (L.toSmoothSeq.isRicciFlowOn k)
    (L.toSmoothSeq.isKernel k) (tp₀) t A Tm δ (by exact_mod_cast hδ)
    (τ₀ := (tp₀ : ℝ) + τ₀) hslab hwait (by linarith [htp_low])
    (by linarith [min_le_right a' (-τ₀)])
    hρ (by rw [hsq]; exact hσδ) (yp₀) y
    ⟨show (tp₀ : ℝ) - (Tm : ℝ) ≤ t from hle, by simpa using htk_le,
      hW2.trans_eq hA_eq.symm⟩ hN
  rw [hsq] at hN5
  have hmono : Tm / δ ≤ Tmax / δ := by
    gcongr
    exact Real.toNNReal_le_toNNReal (by linarith [(tp₀).2.1])
  have hbud := waitingTransportNashBudget_mono (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
    (Y₀ + 1) (A / NNReal.sqrt δ) hmono
  -- the two-scale bound from `σ` to `τ`
  have hwin2 : Icc ((t : ℝ) - τ) t ⊆ limitTimes (L.toSmoothSeq.T k) :=
    fun r hr => hwinr ⟨by linarith [hr.1], hr.2⟩
  have hP := pointedNashBasicProperties_on_interval (L.toSmoothSeq.isRicciFlowOn k)
    (L.toSmoothSeq.isKernel k) (sub_lt_self _ hτ) hwin2 y
  have hR : ∀ s ∈ Icc ((t : ℝ) - τ) ((t : ℝ) - σ), ∀ y,
      Rmin ≤ metricScalarAt (L.toSmoothSeq.g k s) y := fun s hs y =>
    scalar_ge_of_past_room (L.toSmoothSeq.isRicciFlowOn k) hc (by linarith [hs.1])
      (fun r hr => hwinr ⟨hr.1, by linarith [hr.2, hs.2]⟩) y
  obtain ⟨-, h2, -⟩ := hP.two_scale σ τ Rmin hσ hστ (by linarith) hR
  change -(Y₀ + 1) ≤ _ at hN
  change _ ≤ pointedNashEntropy (L.toSmoothSeq.g k) (L.toSmoothSeq.K k) _ _ _ at hN5
  change _ ≤ pointedNashEntropy (L.toSmoothSeq.g k) (L.toSmoothSeq.K k) _ _ _
  linarith

/-- **The uniform Nash floor at row points converging to the final point** (Bamler III,
l.663–665, with `Lem_conv_P_star` at `x_∞`, `eventually_final_wasserstein_lt`, and
`exists_row_nashFloor`). -/
theorem NoncollapsedRFLimit.eventually_final_nashFloor {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    {t' : ∀ i, limitTimes (L.toSmoothSeq.T i)}
    {x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)} (hconv : L.ConvergesToFinal t' x')
    {τ : ℝ} (hτ : 0 < τ) (hb : -τ ∈ L.limit.times) :
    ∃ Y : ℝ, ∀ᶠ k in atTop,
      -Y ≤ pointedNashEntropy (L.g k) (L.K k) ((t' k : ℝ) - τ) (t' k) (x' k).val := by
  obtain ⟨a', ha', ha't⟩ := limitTimes_leftOpen Tinf _ (L.limit.subset hb)
  obtain ⟨Y, hY⟩ := L.exists_row_nashFloor hτ ha't
  set rW : ℝ := a' + -a' / 2 with hrW
  set bW : ℝ := a' + 3 * -a' / 4 with hbW
  have hrb : rW < bW := by rw [hrW, hbW]; linarith
  have hwinL : Icc rW bW ⊆ L.limit.times := fun r hr => L.fullyDefined
    ⟨by linarith [hr.2], (ENNReal.ofReal_le_ofReal (by linarith [hr.1])).trans_lt ha'.2⟩
  have hA := L.eventually_final_wasserstein_lt hconv hrb hwinL
  have haa : Icc a' a' ⊆ (none : Option ℕ).elim (limitTimes Tinf)
      (fun i => limitTimes (L.toSmoothSeq.T i)) := by
    intro y hy
    rw [le_antisymm hy.2 hy.1]
    exact ha'
  have hev_a : ∀ᶠ k in atTop, a' ∈ limitTimes (L.toSmoothSeq.T k) :=
    (L.converges a' a' haa).2.1.mono fun _ hk => hk.1 (left_mem_Icc.2 le_rfl)
  have hTt : Tendsto (fun k => ((t' k : ℝ))) atTop (𝓝 0) := hconv.1
  have hev_room : ∀ᶠ k in atTop, a' + (-τ - a') / 2 ≤ (t' k : ℝ) - τ := by
    have hlt : a' + (-τ - a') / 2 < 0 - τ := by linarith
    filter_upwards [(hTt.sub_const τ).eventually (lt_mem_nhds hlt)] with k hk
    exact hk.le
  have hrt : rW < 0 := by rw [hrW]; linarith
  refine ⟨Y, ?_⟩
  filter_upwards [hA, hev_a, hev_room, hTt.eventually (lt_mem_nhds hrt)]
    with k hkA hak hroom hkr
  refine hY k (t' k) (x' k).val hak hroom hkr fun s hs hsr => ?_
  exact (wassersteinOnePrimal_support_conjugate_kernel (L.toSmoothSeq.μ k) _ _ hs
    (x' k)).symm.trans_lt (hkA s hsr.le hs)

/-- **Child ((N1) rows: the bounds), proved** (Bamler III, l.5283–5291 with `x'_∞ = x_∞`): the
final-point floor, `kernelPotential_bounds_of_nashFloor` (`Prop_L_infty_HK_bound`,
`Prop_int_ealphaf`) and the rows' integrand `box210BoundsRowIdent`. -/
theorem box27NashFinalRowBounds : Box27NashFinalRowBoundsStatement := by
  intro n _ Y₀ τ₀ Tinf L t' x' hconv τ hτ hτT
  have h := L.final_times hτ hτT
  obtain ⟨Y, hY⟩ := L.eventually_final_nashFloor hconv hτ h.2.1
  obtain ⟨a, ha, has⟩ := limitTimes_leftOpen Tinf _ (L.limit.subset h.2.1)
  set c : ℝ := (-τ - a) / 2 with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  have hTt : Tendsto (fun k => ((t' k : ℝ))) atTop (𝓝 0) := hconv.1
  have haa : Icc a a ⊆ (none : Option ℕ).elim (limitTimes Tinf)
      (fun i => limitTimes (L.toSmoothSeq.T i)) := by
    intro y hy
    rw [le_antisymm hy.2 hy.1]
    exact ha
  have hev_a : ∀ᶠ k in atTop, a ∈ limitTimes (L.toSmoothSeq.T k) :=
    (L.converges a a haa).2.1.mono fun _ hk => hk.1 (left_mem_Icc.2 le_rfl)
  have hev_room : ∀ᶠ k in atTop, a + c ≤ (t' k : ℝ) - τ := by
    have hlt : a + c < 0 - τ := by rw [hcdef]; linarith
    filter_upwards [(hTt.sub_const τ).eventually (lt_mem_nhds hlt)] with k hk
    exact hk.le
  set nn : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) with hnn
  set B1 : ℝ := Real.log (kernelBound (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
      (nn / (2 * c) * τ)) + Y + nn / 2 * Real.log (4 * Real.pi) with hB1
  set B2 : ℝ := Real.exp ((nn + τ * (nn / (2 * c))) * (1 / 2)) with hB2
  set B : ℝ := max (max B1 B2) 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB1B : B1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB2B : B2 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨B, hB0, ?_⟩
  filter_upwards [hY, hev_a, hev_room] with k hYk hak hroom
  intro hk
  have htk : ((t' k : ℝ)) ∈ limitTimes (L.toSmoothSeq.T k) := (t' k).2
  have hwin : Icc a (t' k : ℝ) ⊆ limitTimes (L.toSmoothSeq.T k) := fun r hr =>
    (limitTimes_ordConnected _).out hak htk hr
  obtain ⟨h1, h2⟩ := kernelPotential_bounds_of_nashFloor (L.toSmoothSeq.isRicciFlowOn k)
    (L.toSmoothSeq.isKernel k) hc hroom (sub_lt_self _ hτ) hwin (x' k).val hYk
  simp only [sub_sub_cancel] at h1 h2
  refine box210BoundsRowIdent L k ⟨t' k, x' k⟩ τ hk B (fun y => ?_) (h2.trans hB2B)
  exact (neg_le_neg hB1B).trans (h1 y)

end RicciFlow.Bamler.Structure
