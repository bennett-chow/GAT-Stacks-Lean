/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowOffStratumFrequentRadiusProof
import RicciFlow.Bamler.Structure.NashFloorRow
import RicciFlow.Bamler.Structure.SplittingRegularityModelTransportChildrenProof

/-! # Child (a) of U2-(ii): the uniform P-star containment of the row points

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_conv_P_star` (l.4476), on the piece
`P*(x₀; A, Tm, 0)` of the proof of `Prop_cover_sublevel_tdrrm` (l.4939–4943).

* `eventually_wassersteinOnePrimal_conjugate_kernel_lt_of_le`: the bound of
  `exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt` with an explicit constant: if the
  limit distances `d_{W₁}(μ^∞_c, ν_{y_∞; c})` are at most `B` on a window `(a, b)`, then
  eventually `d_{W₁}(μ^i_s, ν_{y_i; s}) < B + 1` at every source time `s ≤ a`.
* `exists_wassersteinOnePrimal_conjugate_kernel_ne_top_limit`: if the row distances are
  finite (frequently), some limit distance in the window is finite.
* `nashRowUniformPStarContainment` (**proved**): `NashRowUniformPStarContainmentStatement E`.
  With `t₁ = t(x₀) − Tm`, `s = t₁ − η²/2`, `θ = η/2`, `b = t₁ − η²/4` and
  `L₀ = d_{W₁}(μ^∞_b, ν_{x₀; b})`, the triangle inequality and the two monotonicities bound the
  limit distances on `(s, b)` by `L₀ + A` for every `X`; `L₀ < ∞` once one such `X` exists.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlow.Correspondence
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal

universe u v uE
namespace RicciFlow.Bamler.Structure

section Generic

variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
  {C : Correspondence.{u, v} F A}

/-- A common good comparison time for the conjugate flows and the backward kernels of a
converging point family, along a frequent index set (a copy of the private helper of
`NashFloorConjugateComparison`). -/
private theorem exists_common_conjugate_kernel_comparison'
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (μ : ∀ o, (F o).ConjugateHeatFlow) {J J' : Set ℝ}
    (hconj : ConjugateFlowConvergesWithinOnCompacts C (fun o => I o) (fun _ => subset_rfl)
      (fullConjugate μ) J)
    (y : ∀ o, (F o).SpaceTime)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) J')
    {a b : ℝ} (hab : a < b)
    (hywin : Icc a b ⊆ I none ∩ Iio ((y none).time : ℝ))
    {B : ℕ → Prop} (hB : ∃ᶠ n in atTop, B n) {e : ℝ≥0∞} (he : 0 < e) :
    ∃ s ∈ Ioo a b, ∃ n, B n ∧
      ∃ hc : s ∈ C.commonTimes (some n) none,
      ∃ hsy : s < ((y (some n)).time : ℝ),
      ∃ hty : s < ((y none).time : ℝ),
        wassersteinOnePrimal
          (((μ (some n)).probability ⟨s, C.subset_domain (some n) hc.1⟩).map
            (C.embedding (some n) ⟨s, hc.1⟩))
          (((μ none).probability ⟨s, C.subset_domain none hc.2⟩).map
            (C.embedding none ⟨s, hc.2⟩)) ≤ e ∧
        wassersteinOnePrimal
          (((F (some n)).kernelProbability ⟨s, C.subset_domain (some n) hc.1⟩
            (y (some n)).time hsy.le (y (some n)).point).map
              (C.embedding (some n) ⟨s, hc.1⟩))
          (((F none).kernelProbability ⟨s, C.subset_domain none hc.2⟩
            (y none).time hty.le (y none).point).map (C.embedding none ⟨s, hc.2⟩)) ≤ e := by
  obtain ⟨ns, hns, hBn⟩ := extraction_of_frequently_atTop hB
  have hwin : Icc a b ⊆ I none := fun t ht => (hywin ht).1
  have hμc := hconj a b hwin
  have hyc := ((C.pointConvergesWithin_iff _ _ _).mp hy).2 a b hywin
  obtain ⟨κ, hκ, Nμ, hNμ, hμstrict⟩ := hμc.exists_subsequence_ae_strict hns
  obtain ⟨ψ, hψ, Ny, hNy, hystrict⟩ := hyc.exists_subsequence_ae_strict (hns.comp hκ)
  have hnull : volume ((Nμ ∪ Ny) ∪ (Icc a b \ A)) = 0 :=
    measure_union_null (measure_union_null hNμ hNy) (hC a b hwin)
  obtain ⟨s, hs, hsbad⟩ := exists_mem_Ioo_notMem_of_volume_eq_zero hnull hab
  have hsc : s ∈ Icc a b := Ioo_subset_Icc_self hs
  have hsA : s ∈ A := by
    by_contra h
    exact hsbad (Or.inr ⟨hsc, h⟩)
  have hsNμ : s ∉ Nμ := fun h => hsbad (Or.inl (Or.inl h))
  have hsNy : s ∉ Ny := fun h => hsbad (Or.inl (Or.inr h))
  obtain ⟨hμmem, hμW⟩ := hμstrict s ⟨⟨hwin hsc, hsA, hsc⟩, hsNμ⟩
  obtain ⟨hymem, hyW⟩ := hystrict s ⟨⟨hywin hsc, hsA, hsc⟩, hsNy⟩
  have hgood : ∀ᶠ k in atTop,
      ∃ hc : s ∈ C.commonTimes (some (ns (κ (ψ k)))) none,
      ∃ hsy : s < ((y (some (ns (κ (ψ k))))).time : ℝ),
        wassersteinOnePrimal
          (((μ (some (ns (κ (ψ k))))).probability
            ⟨s, C.subset_domain (some (ns (κ (ψ k)))) hc.1⟩).map
              (C.embedding (some (ns (κ (ψ k)))) ⟨s, hc.1⟩))
          (((μ none).probability ⟨s, C.subset_domain none hc.2⟩).map
            (C.embedding none ⟨s, hc.2⟩)) ≤ e ∧
        wassersteinOnePrimal
          (((F (some (ns (κ (ψ k))))).kernelProbability
            ⟨s, C.subset_domain (some (ns (κ (ψ k)))) hc.1⟩
            (y (some (ns (κ (ψ k))))).time hsy.le (y (some (ns (κ (ψ k))))).point).map
              (C.embedding (some (ns (κ (ψ k)))) ⟨s, hc.1⟩))
          (((F none).kernelProbability ⟨s, C.subset_domain none hc.2⟩
            (y none).time (hywin hsc).2.le (y none).point).map
              (C.embedding none ⟨s, hc.2⟩)) ≤ e := by
    filter_upwards [hψ.tendsto_atTop.eventually hμmem, hymem,
      hψ.tendsto_atTop.eventually (hμW e he), hyW e he]
      with k hμm hym hμe hye
    have hc : s ∈ C.commonTimes (some (ns (κ (ψ k)))) none :=
      ⟨hμm.2.1.1, hμm.2.2.1⟩
    refine ⟨hc, hym.1.2, ?_, ?_⟩
    · exact hμe hμm.1 (hwin hsc) hμm.2
    · exact hye hym.1 (hywin hsc) hym.2
  obtain ⟨k, hc, hsy, hμe, hye⟩ := hgood.exists
  exact ⟨s, hs, ns (κ (ψ k)), hBn (κ (ψ k)), hc, hsy, (hywin hsc).2, hμe, hye⟩

/-- **The uniform transport bound with an explicit constant** (Bamler III, `Lem_conv_P_star`).
If the conjugate flows `μ^i` converge within the correspondence on compact time-intervals,
`y_i → y_∞` within it, `[a, b]` is an interval of limit times with `b < t(y_∞)`, and the limit
distances `d_{W₁}(μ^∞_c, ν_{y_∞; c})` are at most `B` for `c ∈ (a, b)`, then eventually
`d_{W₁}(μ^i_s, ν_{y_i; s}) < B + 1` at every source time `s ≤ a`. -/
theorem eventually_wassersteinOnePrimal_conjugate_kernel_lt_of_le
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (μ : ∀ o, (F o).ConjugateHeatFlow) {J J' : Set ℝ}
    (hconj : ConjugateFlowConvergesWithinOnCompacts C (fun o => I o) (fun _ => subset_rfl)
      (fullConjugate μ) J)
    (y : ∀ o, (F o).SpaceTime)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) J')
    {a b : ℝ} (hab : a < b) (hwin : Icc a b ⊆ I none) (hb : b < ((y none).time : ℝ))
    (B : ℝ≥0)
    (hB : ∀ (c : I none) (hc : c ≤ (y none).time), a < (c : ℝ) → (c : ℝ) < b →
      wassersteinOnePrimal ((μ none).probability c)
        ((F none).kernelProbability c (y none).time hc (y none).point) ≤ B) :
    ∀ᶠ n in atTop, ∀ (s : I (some n)), (s : ℝ) ≤ a →
      ∀ hs : s ≤ (y (some n)).time,
        wassersteinOnePrimal ((μ (some n)).probability s)
          ((F (some n)).kernelProbability s (y (some n)).time hs (y (some n)).point) <
            ((B + 1 : ℝ≥0) : ℝ≥0∞) := by
  have hywin : Icc a b ⊆ I none ∩ Iio ((y none).time : ℝ) :=
    fun t ht => ⟨hwin ht, ht.2.trans_lt hb⟩
  by_contra hbad
  rw [not_eventually] at hbad
  simp only [not_forall, not_lt] at hbad
  obtain ⟨s', hs', n, hn, hc', hsy, hty, hμe', hye'⟩ :=
    exists_common_conjugate_kernel_comparison' hC μ hconj y hy hab hywin hbad
      (e := ((1 / 4 : ℝ≥0) : ℝ≥0∞)) (ENNReal.coe_pos.2 (by norm_num))
  obtain ⟨s, hsa, hs, hA⟩ := hn
  let sn : I (some n) := ⟨s', C.subset_domain (some n) hc'.1⟩
  let s₀ : I none := ⟨s', C.subset_domain none hc'.2⟩
  have hss : s ≤ sn := show (s : ℝ) ≤ s' from hsa.trans hs'.1.le
  have h1 := conjugate_kernel_wassersteinOnePrimal_mono (F (some n)) (μ (some n)) s sn
    (y (some n)).time hss hsy.le (y (some n)).point
  have hi := C.isometry_embedding (some n) ⟨s', hc'.1⟩
  have hj := C.isometry_embedding none ⟨s', hc'.2⟩
  have hcomp := wassersteinOnePrimal_le_add_map_costs ((μ (some n)).probability sn)
    ((F (some n)).kernelProbability sn (y (some n)).time hsy.le (y (some n)).point)
    ((μ none).probability s₀)
    ((F none).kernelProbability s₀ (y none).time hty.le (y none).point) hi hj
  have h2 := hB s₀ hty.le hs'.1 hs'.2
  have hq : ((1 / 4 : ℝ≥0) : ℝ≥0∞) + ((1 / 4 : ℝ≥0) : ℝ≥0∞) < 1 := by
    rw [← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    norm_num
  have hlt : wassersteinOnePrimal ((μ (some n)).probability s)
      ((F (some n)).kernelProbability s (y (some n)).time hs (y (some n)).point) <
        ((B + 1 : ℝ≥0) : ℝ≥0∞) :=
    calc _ ≤ _ := h1
      _ ≤ _ := hcomp
      _ ≤ (B : ℝ≥0∞) + (((1 / 4 : ℝ≥0) : ℝ≥0∞) + ((1 / 4 : ℝ≥0) : ℝ≥0∞)) :=
        add_le_add h2 (add_le_add hμe' hye')
      _ < (B : ℝ≥0∞) + 1 := ENNReal.add_lt_add_left ENNReal.coe_ne_top hq
      _ = _ := by rw [ENNReal.coe_add, ENNReal.coe_one]
  exact absurd hA (not_le.2 hlt)

/-- **A finite limit distance in the window.** Under the convergence hypotheses of
`eventually_wassersteinOnePrimal_conjugate_kernel_lt_of_le`, if frequently the row distances
`d_{W₁}(μ^i_s, ν_{y_i; s})` are finite, then some limit distance `d_{W₁}(μ^∞_c, ν_{y_∞; c})`
with `c ∈ (a, b)` is finite. -/
theorem exists_wassersteinOnePrimal_conjugate_kernel_ne_top_limit
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (μ : ∀ o, (F o).ConjugateHeatFlow) {J J' : Set ℝ}
    (hconj : ConjugateFlowConvergesWithinOnCompacts C (fun o => I o) (fun _ => subset_rfl)
      (fullConjugate μ) J)
    (y : ∀ o, (F o).SpaceTime)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) J')
    {a b : ℝ} (hab : a < b) (hwin : Icc a b ⊆ I none) (hb : b < ((y none).time : ℝ))
    (hfin : ∃ᶠ n in atTop, ∀ (s : I (some n)) (hs : s ≤ (y (some n)).time),
      wassersteinOnePrimal ((μ (some n)).probability s)
        ((F (some n)).kernelProbability s (y (some n)).time hs (y (some n)).point) ≠ ∞) :
    ∃ (c : I none) (hc : c ≤ (y none).time), a < (c : ℝ) ∧ (c : ℝ) < b ∧
      wassersteinOnePrimal ((μ none).probability c)
        ((F none).kernelProbability c (y none).time hc (y none).point) ≠ ∞ := by
  have hywin : Icc a b ⊆ I none ∩ Iio ((y none).time : ℝ) :=
    fun t ht => ⟨hwin ht, ht.2.trans_lt hb⟩
  obtain ⟨c, hc, n₀, hn₀, hcc, hcy, hcty, hμe, hye⟩ :=
    exists_common_conjugate_kernel_comparison' hC μ hconj y hy hab hywin hfin
      (e := 1) one_pos
  let c₀ : I none := ⟨c, C.subset_domain none hcc.2⟩
  let cn : I (some n₀) := ⟨c, C.subset_domain (some n₀) hcc.1⟩
  refine ⟨c₀, hcty.le, hc.1, hc.2, ?_⟩
  have hi := C.isometry_embedding (some n₀) ⟨c, hcc.1⟩
  have hj := C.isometry_embedding none ⟨c, hcc.2⟩
  have hcomp := wassersteinOnePrimal_le_add_map_costs ((μ none).probability c₀)
    ((F none).kernelProbability c₀ (y none).time hcty.le (y none).point)
    ((μ (some n₀)).probability cn)
    ((F (some n₀)).kernelProbability cn (y (some n₀)).time hcy.le (y (some n₀)).point) hj hi
  rw [wassersteinOnePrimal_map_comm _ _ hj hi, wassersteinOnePrimal_map_comm _ _ hj hi]
    at hcomp
  refine ne_top_of_le_ne_top ?_ hcomp
  exact ENNReal.add_ne_top.2 ⟨hn₀ cn hcy.le, ENNReal.add_ne_top.2
    ⟨ne_top_of_le_ne_top ENNReal.one_ne_top hμe, ne_top_of_le_ne_top ENNReal.one_ne_top hye⟩⟩

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Child (a): the uniform P-star containment of the row points**
(`NashRowUniformPStarContainmentStatement`; Bamler III `Lem_conv_P_star`, l.4476). With
`t₁ = t(x₀) − Tm`, `s = t₁ − η²/2`, `θ = η/2`, `b = t₁ − η²/4` and
`L₀ = d_{W₁}(μ^∞_b, ν_{x₀; b})`, take `A' = L₀ + A + 1`. For `X_∞ ∈ P*(x₀; A, Tm, 0)` and
`c ∈ (s, b)`, `d_{W₁}(μ^∞_c, ν_{X_∞; c}) ≤ d_{W₁}(μ^∞_c, ν_{x₀; c}) + d_{W₁}(ν_{x₀; c},
ν_{X_∞; c}) ≤ L₀ + A` (`conjugate_kernel_wassersteinOnePrimal_mono`,
`wassersteinOnePrimal_kernel_mono_of_terminal_times`), and `L₀ < ∞` by a finite limit distance
at some `c ∈ (b, t₁ − η²/8)`. The explicit uniform bound gives `d_{W₁}(μ^k_s, ν_{X_k; s}) <
A'` eventually, which is the row-flow distance from the pole at base time `s`
(`NashSupportRow'.wassersteinOnePrimal_conjugate_kernel_eq`). -/
theorem nashRowUniformPStarContainment : NashRowUniformPStarContainmentStatement.{u} E := by
  intro I P A C W hS τ₀ Y₀ _hτ₀ ρ _hTop x₀ Ar Tm hbase η hη hmargin
  set t₁ : ℝ := (x₀.time : ℝ) - Tm with ht₁
  have hη2 : 0 < η ^ 2 := by positivity
  have hTm0 : (0 : ℝ) ≤ Tm := Tm.coe_nonneg
  have hord := hS.ordConnected_times none
  have hIcc : Icc (t₁ - η ^ 2) t₁ ⊆ (P none).times := fun r hr => hord.out hmargin hbase hr
  have hbT : t₁ - η ^ 2 / 4 ∈ (P none).times := hIcc ⟨by linarith, by linarith⟩
  let bb : (P none).times := ⟨t₁ - η ^ 2 / 4, hbT⟩
  have hbx : bb ≤ x₀.time := show t₁ - η ^ 2 / 4 ≤ (x₀.time : ℝ) by linarith
  set L₀ := wassersteinOnePrimal ((P none).conjugate.probability bb)
    ((P none).flow.kernelProbability bb x₀.time hbx x₀.point) with hL₀def
  refine ⟨L₀.toNNReal + Ar + 1, t₁ - η ^ 2 / 2, η / 2, half_pos hη, ?_⟩
  intro X hX hXc
  obtain ⟨hy, -, hcost⟩ := hX
  have hXt : t₁ ≤ ((X none).time : ℝ) := hy
  have hC : ∀ a' b' : ℝ, Icc a' b' ⊆ (P none).times → volume (Icc a' b' \ A) = 0 :=
    fun a' b' h => (hS.converges a' b' (h.trans (P none).subset)).1
  have hconj := hS.converges.conjugateFlowConvergesWithinOnCompacts
  have hfin : ∀ k (r : (P (some k)).times) (hr : r ≤ (X (some k)).time),
      wassersteinOnePrimal ((P (some k)).conjugate.probability r)
        ((P (some k)).flow.kernelProbability r (X (some k)).time hr (X (some k)).point) ≠ ∞ :=
    fun k r hr => by
      rw [(ρ k).wassersteinOnePrimal_conjugate_kernel_eq (X (some k)) r hr]
      exact kernelProbability_wassersteinOnePrimal_ne_top _
        (isHConcentrated_metricFlowOfRicciFlowOn (ρ k).ordConnected (ρ k).isRicciFlowOn
          (ρ k).isKernel) _ _ _ _ _ _ _
  have ht₁x : t₁ ≤ (x₀.time : ℝ) := by linarith
  -- the limit kernels of `x₀` and `X_∞` stay `A`-close before `t₁`
  have hnear : ∀ (c : (P none).times) (hc : (c : ℝ) ≤ t₁),
      wassersteinOnePrimal
        ((P none).flow.kernelProbability c x₀.time (show (c : ℝ) ≤ x₀.time by linarith)
          x₀.point)
        ((P none).flow.kernelProbability c (X none).time
          (show (c : ℝ) ≤ (X none).time by linarith) (X none).point) < Ar := fun c hc =>
    ((P none).flow.wassersteinOnePrimal_kernel_mono_of_terminal_times c ⟨t₁, hbase⟩ x₀.time
      (X none).time hc ht₁x hy x₀.point (X none).point).trans_lt hcost
  have hL₀ : L₀ ≠ ∞ := by
    obtain ⟨c, hcX, hbc, -, hfc⟩ := exists_wassersteinOnePrimal_conjugate_kernel_ne_top_limit
      (C := C) hC (fun o => (P o).conjugate) hconj X hXc
      (a := t₁ - η ^ 2 / 4) (b := t₁ - η ^ 2 / 8) (by linarith)
      (fun r hr => hIcc ⟨by linarith [hr.1], by linarith [hr.2]⟩) (by linarith)
      (Frequently.of_forall hfin)
    have h1 := conjugate_kernel_wassersteinOnePrimal_mono (P none).flow (P none).conjugate bb c
      (X none).time hbc.le hcX (X none).point
    have hle : L₀ ≤ wassersteinOnePrimal ((P none).conjugate.probability c)
        ((P none).flow.kernelProbability c (X none).time hcX (X none).point) + (Ar : ℝ≥0∞) :=
      calc L₀ ≤ _ := wassersteinOnePrimal_triangle _
            ((P none).flow.kernelProbability bb (X none).time
              (show t₁ - η ^ 2 / 4 ≤ ((X none).time : ℝ) by linarith) (X none).point) _
        _ ≤ _ := add_le_add h1 ((wassersteinOnePrimal_comm _ _).le.trans
            (hnear bb (show t₁ - η ^ 2 / 4 ≤ t₁ by linarith)).le)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfc, ENNReal.coe_ne_top⟩) hle
  have hB : ∀ (c : (P none).times) (hc : c ≤ (X none).time), t₁ - η ^ 2 / 2 < (c : ℝ) →
      (c : ℝ) < t₁ - η ^ 2 / 4 →
      wassersteinOnePrimal ((P none).conjugate.probability c)
        ((P none).flow.kernelProbability c (X none).time hc (X none).point) ≤
          ((L₀.toNNReal + Ar : ℝ≥0) : ℝ≥0∞) := by
    intro c hc _hsc hcb
    have hcbb : c ≤ bb := show (c : ℝ) ≤ t₁ - η ^ 2 / 4 from hcb.le
    have h1 := conjugate_kernel_wassersteinOnePrimal_mono (P none).flow (P none).conjugate c bb
      x₀.time hcbb hbx x₀.point
    calc _ ≤ _ := wassersteinOnePrimal_triangle _
          ((P none).flow.kernelProbability c x₀.time (hcbb.trans hbx) x₀.point) _
      _ ≤ L₀ + Ar := add_le_add h1 (hnear c (show (c : ℝ) ≤ t₁ by linarith)).le
      _ = _ := by rw [ENNReal.coe_add, ENNReal.coe_toNNReal hL₀]
  have hev := eventually_wassersteinOnePrimal_conjugate_kernel_lt_of_le (C := C) hC
    (fun o => (P o).conjugate) hconj X hXc (a := t₁ - η ^ 2 / 2) (b := t₁ - η ^ 2 / 4)
    (by linarith) (fun r hr => hIcc ⟨by linarith [hr.1], by linarith [hr.2]⟩) (by linarith)
    _ hB
  have hrows : ∀ᶠ k in atTop, Icc (t₁ - η ^ 2) t₁ ⊆ I (some k) :=
    (hS.converges _ _ (hIcc.trans (P none).subset)).2.1.mono fun _ hk => hk.1
  have htime : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hXc).1
  filter_upwards [hev, hrows,
    htime.eventually (eventually_gt_nhds (by linarith : t₁ - η ^ 2 / 2 < (X none).time))]
    with k hkA hkI hkt
  have hsI : t₁ - η ^ 2 / 2 ∈ I (some k) := hkI ⟨by linarith, by linarith⟩
  have hsk : t₁ - η ^ 2 / 2 ∈ (P (some k)).times := hS.fullyDefined (some k) hsI
  have htkD : ((X (some k)).time : ℝ) ∈ (ρ k).D :=
    (ρ k).ambient_subset ((P (some k)).subset (X (some k)).time.2)
  have hstop : t₁ - η ^ 2 / 2 ≤ (ρ k).top := (ρ k).isGreatest.2 ((ρ k).ambient_subset hsI)
  refine ⟨(ρ k).ambient_subset (hkI ⟨by nlinarith, by nlinarith⟩), hstop, fun hb => ?_⟩
  have hTm' : (ρ k).top - ((((ρ k).top - (t₁ - η ^ 2 / 2)).toNNReal : ℝ≥0) : ℝ) =
      t₁ - η ^ 2 / 2 := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hstop)]
    ring
  let sk : (P (some k)).times := ⟨t₁ - η ^ 2 / 2, hsk⟩
  have hskX : sk ≤ (X (some k)).time := show t₁ - η ^ 2 / 2 ≤ ((X (some k)).time : ℝ) from hkt.le
  have hd := hkA sk le_rfl hskX
  rw [(ρ k).wassersteinOnePrimal_conjugate_kernel_eq (X (some k)) sk hskX] at hd
  let sD : (ρ k).D := ⟨t₁ - η ^ 2 / 2, (ρ k).ambient_subset ((P (some k)).subset sk.2)⟩
  have key : ∀ (w : (ρ k).D), w = sD → ∀ (h1 : w ≤ ⟨(ρ k).top, (ρ k).isGreatest.1⟩)
      (h2 : w ≤ ⟨((X (some k)).time : ℝ), htkD⟩),
      wassersteinOnePrimal
        ((metricFlowOfRicciFlowOn (ρ k).ordConnected (ρ k).isRicciFlowOn
          (ρ k).isKernel).kernelProbability w ⟨(ρ k).top, (ρ k).isGreatest.1⟩ h1 (ρ k).pole)
        ((metricFlowOfRicciFlowOn (ρ k).ordConnected (ρ k).isRicciFlowOn
          (ρ k).isKernel).kernelProbability w ⟨((X (some k)).time : ℝ), htkD⟩ h2
            ((ρ k).point (X (some k)))) <
        ((L₀.toNNReal + Ar + 1 : ℝ≥0) : ℝ≥0∞) := by
    rintro w rfl h1 h2
    exact hd
  have hbase' : (⟨(ρ k).top - ((((ρ k).top - (t₁ - η ^ 2 / 2)).toNNReal : ℝ≥0) : ℝ), hb⟩ :
      (ρ k).D) ≤ ⟨((X (some k)).time : ℝ), htkD⟩ :=
    (le_of_eq hTm').trans hkt.le
  simp only [MetricFlow.parabolicNeighborhood, Set.mem_ofPred_eq]
  refine ⟨hbase', ?_, key _ (Subtype.ext hTm') _ hbase'⟩
  show ((X (some k)).time : ℝ) ≤ (ρ k).top + ((0 : ℝ≥0) : ℝ)
  rw [NNReal.coe_zero, add_zero]
  exact (ρ k).isGreatest.2 htkD

/-! ## Child (b): the model-`E` neighborhood curvature scale -/

section Scale

open Manifold DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Transport RicciFlow.Bamler.Regularity
open scoped Manifold ContDiff

/-- **The neighborhood Nash budget is nondecreasing in the waiting time** (zero future
extent). -/
theorem parabolicNeighborhoodNashLowerBudget_mono_Tm (n : ℕ) (Y : ℝ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (A : ℝ≥0) {Tm Tm' : ℝ≥0} (h : Tm ≤ Tm') {η : ℝ} (hη : 0 < η) :
    parabolicNeighborhoodNashLowerBudget n Y τ₀ A Tm 0 η ≤
      parabolicNeighborhoodNashLowerBudget n Y τ₀ A Tm' 0 η := by
  have h' : (Tm : ℝ) ≤ Tm' := by exact_mod_cast h
  have hη2 : 0 < η ^ 2 := by positivity
  unfold parabolicNeighborhoodNashLowerBudget nashTransportLowerBudget
  have hΦ1 : max 1 (((Tm : ℝ) + η ^ 2 / 2) / τ₀) ≤ max 1 (((Tm' : ℝ) + η ^ 2 / 2) / τ₀) :=
    max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith) hτ₀.le)
  have hΦ2 : 1 + 2 * ((Tm : ℝ) + η ^ 2 / 2) / η ^ 2 ≤ 1 + 2 * ((Tm' : ℝ) + η ^ 2 / 2) / η ^ 2 := by
    gcongr
  have hm1 : (0 : ℝ) < max 1 (((Tm : ℝ) + η ^ 2 / 2) / τ₀) := lt_max_of_lt_left one_pos
  have hm2 : (0 : ℝ) < 1 + 2 * ((Tm : ℝ) + η ^ 2 / 2) / η ^ 2 := by positivity
  have hlog1 := Real.log_le_log (mul_pos hm1 hm2)
    (mul_le_mul hΦ1 hΦ2 hm2.le (hm1.le.trans hΦ1))
  have hL : Real.toNNReal (((Tm : ℝ) + ((0 : ℝ≥0) : ℝ)) / (η ^ 2 / 2)) ≤
      Real.toNNReal (((Tm' : ℝ) + ((0 : ℝ≥0) : ℝ)) / (η ^ 2 / 2)) :=
    Real.toNNReal_le_toNNReal (by gcongr)
  have hL' := NNReal.coe_le_coe.2 hL
  have hlog2 := Real.log_le_log (by positivity : (0 : ℝ) < 1 +
      (Real.toNNReal (((Tm : ℝ) + ((0 : ℝ≥0) : ℝ)) / (η ^ 2 / 2)) : ℝ))
    (by linarith : 1 + (Real.toNNReal (((Tm : ℝ) + ((0 : ℝ≥0) : ℝ)) / (η ^ 2 / 2)) : ℝ) ≤
      1 + (Real.toNNReal (((Tm' : ℝ) + ((0 : ℝ≥0) : ℝ)) / (η ^ 2 / 2)) : ℝ))
  have hn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hlog1 hn, mul_le_mul_of_nonneg_left hlog2 hn]

variable (E) in
/-- **Child (b1): the scale-normalized curvature scale in the model `E`**
(`CanonicalSplittingRegularity.exists_scaleNormalized_curvature_scale` with
`NativeSplittingRegularity E Δ` and charts in `E`).

*Why true.* Copy the template: rescale parabolically to unit radius at `T`
(`parabolicSolution`, `rescaledKernel`, `pointedNashEntropy_rescaled`,
`IsStronglySplit.rescaled`, `IsScaleNormalizedAlmostStatic.rescaled`,
`isScaleNormalizedAlmostStatic_one_iff`, `curvatureRadius_parabolicSolution`), apply the
assumption at radius `1` and keep its tolerance; none of these steps uses the model
`EuclideanSpace ℝ (Fin n)`. -/
def NativeScaleNormalizedCurvatureScaleStatement : Prop :=
  ∀ Δ : ℕ, NativeSplittingRegularity.{u} E Δ → ∀ Y : ℝ, ∃ ε : ℝ, ε ∈ Ioo (0 : ℝ) 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [CompactSpace M]
      (D : RealTimeInterval) (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D),
      OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
      RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
      ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
      ∀ (p : M) (T r : ℝ), 0 < r →
        Icc (splittingStart T ε r) T ⊆ D.carrier →
        -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
        (IsStronglySplit S.base.metric K T ε r p ((Module.finrank ℝ E : ℤ) + 3 - Δ) ∨
          (IsScaleNormalizedAlmostStatic S K T ε r p ∧
            IsStronglySplit S.base.metric K T ε r p ((Module.finrank ℝ E : ℤ) + 1 - Δ))) →
        ENNReal.ofReal (ε * r) ≤ curvatureRadius S p T

/-- **Child (b) over (b1)** (`NativeNeighborhoodCurvatureScaleStatement`). The template
`exists_continuous_original_neighborhood_curvature_scale` at the single budget
`Y_loc = parabolicNeighborhoodNashLowerBudget (dim E) Y τ₀ A Tmax 0 η`: the Nash floor at the
neighborhood point (`pointedNashEntropy_ge_of_mem_kernelParabolicNeighborhood`) holds with the
budget at `Tm ≤ Tmax`, which is at most `Y_loc` (`parabolicNeighborhoodNashLowerBudget_mono_Tm`);
the tolerance of (b1) at `Y_loc` serves every smaller tolerance. -/
theorem nativeNeighborhoodCurvatureScale_of_scaleNormalized
    (hsn : NativeScaleNormalizedCurvatureScaleStatement.{u} E) :
    NativeNeighborhoodCurvatureScaleStatement.{u} E := by
  intro Δ hnat Y τ₀ hτ₀ A Tmax η hη
  obtain ⟨d, hd, hreg⟩ := hsn Δ hnat
    (parabolicNeighborhoodNashLowerBudget (Module.finrank ℝ E) Y τ₀ A Tmax 0 η)
  refine ⟨d, hd, ?_⟩
  intro M _ _ _ _ _ _ J S hi hregular hf K hK a T hT ha p Tm hTm hanchor hpast hN hbase z hz
    ε r hε hr hwindow hgood
  have haT : a < T := hanchor.trans_lt (sub_lt_self T hτ₀)
  have hcarrier : Icc a T ⊆ J.carrier := hi.out ha hT.1
  have hS : IsSolutionOn S := hf.isSolutionOn_of_ordConnected hi haT hcarrier
  have hg : MetricFamilyLocallySmoothOn S.base.metric a T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hf.metric_local_extension hcarrier
  have hflow : Ioo a T ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hcarrier)).trans hregular
  let hKs := hK a T haT hcarrier
  have hpast0 : a ≤ T - (Tm : ℝ) := by nlinarith only [hpast, sq_nonneg η]
  have hztime : (z.time : ℝ) ∈ Icc a T :=
    ⟨hpast0.trans hz.choose, hT.2 z.time.2⟩
  let o' : SlabPoint M a T := (p, ⟨T, haT.le, le_rfl⟩)
  let z' : SlabPoint M a T := (z.point, ⟨z.time, hztime⟩)
  have htransport : z' ∈ transportNeighborhood S.base.metric K hKs o' A Tm 0 :=
    (mem_parabolicNeighborhood_evolvingMetricFlowOfSuperRicciFlowOn_iff
      hi _ _ _ haT.le ha hT.1 o' z' A Tm 0 hpast0).mp hz
  have hkernel : (z.point, (z.time : ℝ)) ∈
      kernelParabolicNeighborhood hKs (p, T) A Tm 0 :=
    (Set.ext_iff.mp (preimage_kernelParabolicNeighborhood_slab hKs o' A Tm 0) z').mpr
      htransport
  have hlocal : -parabolicNeighborhoodNashLowerBudget (Module.finrank ℝ E) Y τ₀ A Tmax 0 η ≤
      pointedNashEntropy S.base.metric K (z.time - r ^ 2) z.time z.point :=
    (neg_le_neg (parabolicNeighborhoodNashLowerBudget_mono_Tm _ Y hτ₀ A hTm hη)).trans
      (pointedNashEntropy_ge_of_mem_kernelParabolicNeighborhood S hS hKs hg hflow hcarrier
        (p, T) (z.point, (z.time : ℝ)) A Tm 0 hτ₀ hη hanchor hpast hkernel hr hN)
  have hstart : splittingStart z.time ε r ≤ splittingStart z.time d r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hε.1 hε.2) (sq_nonneg r)) _
  apply hreg M J S hi hregular hf K hK z.point z.time r hr.1
    ((Icc_subset_Icc hstart le_rfl).trans hwindow) hlocal
  rcases hgood with hs | ⟨hs, hsplit⟩
  · exact Or.inl (hs.mono hε.1 hε.2)
  · exact Or.inr ⟨hs.mono hε.2 hd.2, hsplit.mono hε.1 hε.2⟩

/-- **U2-(ii) over (b1)**: `NashRowOffStratumFrequentRadiusStatement' E` from child (a)
(`nashRowUniformPStarContainment`) and child (b) over (b1). -/
theorem nashRowOffStratumFrequentRadius'_of_scaleNormalized
    (hsn : NativeScaleNormalizedCurvatureScaleStatement.{u} E) :
    NashRowOffStratumFrequentRadiusStatement'.{u} E :=
  nashRowOffStratumFrequentRadius'_of_children nashRowUniformPStarContainment
    (nativeNeighborhoodCurvatureScale_of_scaleNormalized hsn)

/-- **U2 over (b1)**: `NashRowOffStratumRadiusStatement' E` from the proved model transport
(`splittingRegularityModelTransport`) and U2-(ii) over (b1). -/
theorem nashRowOffStratumRadius'_of_scaleNormalized
    (hsn : NativeScaleNormalizedCurvatureScaleStatement.{u} E) :
    NashRowOffStratumRadiusStatement'.{u} E :=
  nashRowOffStratumRadius'_of_children splittingRegularityModelTransport
    (nashRowOffStratumFrequentRadius'_of_scaleNormalized hsn)

omit [NeZero (Module.finrank ℝ E)] in
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality in
/-- **Child (b1)** (`NativeScaleNormalizedCurvatureScaleStatement`): the template
`CanonicalSplittingRegularity.exists_scaleNormalized_curvature_scale` in the model `E`. Rescale
parabolically to unit radius at `T`, apply the assumption at radius `1`, and scale back. -/
theorem nativeScaleNormalizedCurvatureScale :
    NativeScaleNormalizedCurvatureScaleStatement.{u} E := by
  intro Δ h Y
  obtain ⟨ε, hε, hreg⟩ := h Y
  refine ⟨ε, hε, ?_⟩
  intro M _ _ _ _ _ D S hi hregular hf K hK p T r hr hwindow hN hgood
  let a := splittingStart T ε r
  have haT : a < T := sub_lt_self T (mul_pos (inv_pos.mpr hε.1) (sq_pos_of_pos hr))
  have hT : T ∈ D.carrier := hwindow ⟨haT.le, le_rfl⟩
  let c : ℝ := r⁻¹ ^ 2
  have hc : 0 < c := pow_pos (inv_pos.mpr hr) 2
  have hscale : Real.sqrt c * r = 1 := by
    dsimp only [c]
    rw [Real.sqrt_sq (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hcR : c * r ^ 2 = 1 := by
    dsimp only [c]
    field_simp [hr.ne']
  let S' := parabolicSolution S T c hc hT
  let K' := rescaledKernel (Module.finrank ℝ E) K c T
  have hi' := parabolicInterval_ordConnected hi T c hc hT
  have hregular' := parabolicInterval_interior_subset_regular hregular T c hc hT
  have hf' : RicciFlow.Geometry.Flow.IsRicciFlowOn S'.base.metric
      (parabolicInterval D T c hT).carrier := hf.parabolic c hc T
  have hK' : IsEvolvingHeatKernelOn S'.base.metric
      (parabolicInterval D T c hT).carrier K' :=
    hK.parabolic_rescale hf.metric_local_extension c hc T
  have hstart : splittingStart 0 ε 1 = c * (splittingStart T ε r - T) := by
    simpa only [sub_self, mul_zero, hscale] using splittingStart_rescaled hc T T ε r
  have hwindow' : Icc (splittingStart 0 ε 1) 0 ⊆
      (parabolicInterval D T c hT).carrier := by
    intro t ht
    change T + t / c ∈ D.carrier
    apply hwindow
    have hl : c * (splittingStart T ε r - T) ≤ t := by
      simpa only [hstart] using ht.1
    have hl' := div_le_div_of_nonneg_right hl hc.le
    have hu' := div_le_div_of_nonneg_right ht.2 hc.le
    rw [mul_div_cancel_left₀ _ hc.ne'] at hl'
    rw [zero_div] at hu'
    constructor <;> linarith only [hl', hu']
  have har : a ≤ T - r ^ 2 := by
    have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε.1).mpr hε.2.le
    exact sub_le_sub_left (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hinv (sq_nonneg r)) T
  have htime : -1 = c * (T - r ^ 2 - T) := by
    rw [← hcR]
    ring
  have hN' : -Y ≤ pointedNashEntropy S'.base.metric K' (0 - 1 ^ 2) 0 p := by
    change -Y ≤ pointedNashEntropy (rescaledMetricFamily S.base.metric c hc T) K'
      (0 - 1 ^ 2) 0 p
    rw [one_pow, zero_sub, htime]
    have he := pointedNashEntropy_rescaled (hK a T haT hwindow) har
      (sub_lt_self T (sq_pos_of_pos hr)) le_rfl hc T p
    simp only [sub_self, mul_zero] at he
    rw [he]
    exact hN
  have hgood' : IsStronglySplit S'.base.metric K' 0 ε 1 p
        ((Module.finrank ℝ E : ℤ) + 3 - Δ) ∨
      (IsAlmostStatic S' K' 0 ε 1 p ∧
        IsStronglySplit S'.base.metric K' 0 ε 1 p ((Module.finrank ℝ E : ℤ) + 1 - Δ)) := by
    rcases hgood with hs | ⟨hs, hsplit⟩
    · apply Or.inl
      change IsStronglySplit (rescaledMetricFamily S.base.metric c hc T) K'
        0 ε 1 p ((Module.finrank ℝ E : ℤ) + 3 - Δ)
      simpa only [sub_self, mul_zero, hscale] using hs.rescaled hc T hε hr
    · have hstatic : IsScaleNormalizedAlmostStatic S' K' 0 ε 1 p := by
        simpa only [sub_self, mul_zero, hscale] using hs.rescaled hc T hT
      refine Or.inr ⟨(isScaleNormalizedAlmostStatic_one_iff S' K' 0 ε p).mp hstatic, ?_⟩
      change IsStronglySplit (rescaledMetricFamily S.base.metric c hc T) K'
        0 ε 1 p ((Module.finrank ℝ E : ℤ) + 1 - Δ)
      simpa only [sub_self, mul_zero, hscale] using hsplit.rescaled hc T hε hr
  have hb := hreg M (parabolicInterval D T c hT) S' hi' hregular' hf' K' hK'
    p 0 1 (by norm_num) hwindow' hN' hgood'
  change ENNReal.ofReal (ε * 1) ≤
    curvatureRadius (parabolicSolution S T c hc hT) p 0 at hb
  rw [curvatureRadius_parabolicSolution, parabolicTime_zero, mul_one] at hb
  have hfac : ENNReal.ofReal r * ENNReal.ofReal (Real.sqrt c) = 1 := by
    rw [← ENNReal.ofReal_mul hr.le, mul_comm r, hscale]
    simp
  have hm := mul_le_mul_right hb (ENNReal.ofReal r)
  rw [← mul_assoc, hfac, one_mul] at hm
  simpa only [← ENNReal.ofReal_mul hr.le, mul_comm r ε] using hm

/-- **Child (b)**: `NativeNeighborhoodCurvatureScaleStatement E`. -/
theorem nativeNeighborhoodCurvatureScale : NativeNeighborhoodCurvatureScaleStatement.{u} E :=
  nativeNeighborhoodCurvatureScale_of_scaleNormalized nativeScaleNormalizedCurvatureScale

/-- **U2-(ii)**: `NashRowOffStratumFrequentRadiusStatement' E`. -/
theorem nashRowOffStratumFrequentRadius' : NashRowOffStratumFrequentRadiusStatement'.{u} E :=
  nashRowOffStratumFrequentRadius'_of_scaleNormalized nativeScaleNormalizedCurvatureScale

/-- **U2**: `NashRowOffStratumRadiusStatement' E`. -/
theorem nashRowOffStratumRadius' : NashRowOffStratumRadiusStatement'.{u} E :=
  nashRowOffStratumRadius'_of_scaleNormalized nativeScaleNormalizedCurvatureScale

end Scale

end RicciFlow.Bamler.Structure
