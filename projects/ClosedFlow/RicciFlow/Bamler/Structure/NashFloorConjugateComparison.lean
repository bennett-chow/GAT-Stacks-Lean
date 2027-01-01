/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointConvergenceNeighborhood
import RicciFlow.Bamler.MetricFlow.TransportMixture

/-! # A uniform transport bound between converging conjugate flows and converging points

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_conv_P_star` (l.4476), in the form
used for Claim `Cl_rrm_RRstar_conv` (a): when conjugate heat flows `μ^i` converge within a
correspondence on compact time-intervals and points `y_i → y_∞` converge within it, the
transport distances `d_{W_1}^{X^i_s}(μ^i_s, ν_{y_i; s})` are bounded uniformly in `i` and in
every time `s` not after a fixed limit time `a < t(y_∞)`.

* `conjugate_kernel_wassersteinOnePrimal_mono`: `s ↦ d_{W_1}(μ_s, ν_{y; s})` is nondecreasing.
* `exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt`: the uniform bound, given that
  the source distances are finite.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped ENNReal NNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure

/-- **Monotonicity of the transport distance between a conjugate heat flow and a kernel.** -/
theorem conjugate_kernel_wassersteinOnePrimal_mono {I : Set ℝ} (F : MetricFlow.{u} I)
    (μ : F.ConjugateHeatFlow) (a s t : I) (has : a ≤ s) (hst : s ≤ t) (y : F.Slice t) :
    wassersteinOnePrimal (μ.probability a) (F.kernelProbability a t (has.trans hst) y) ≤
      wassersteinOnePrimal (μ.probability s) (F.kernelProbability s t hst y) := by
  have h1 : μ.probability a =
      (F.kernel a s has ∘ₘ (μ.probability s : Measure (F.Slice s))).toProbabilityMeasure :=
    Subtype.ext (μ.reproduction a s has)
  have h2 : F.kernelProbability a t (has.trans hst) y =
      (F.kernel a s has ∘ₘ
        (F.kernelProbability s t hst y : Measure (F.Slice s))).toProbabilityMeasure := by
    apply Subtype.ext
    change F.kernel a t (has.trans hst) y = F.kernel a s has ∘ₘ F.kernel s t hst y
    rw [← F.kernel_comp a s t has hst, Kernel.comp_apply]
  rw [h1, h2]
  exact F.wassersteinOnePrimal_comp_le a s has (μ.probability s)
    (F.kernelProbability s t hst y)

variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
  {C : Correspondence.{u, v} F A}

private theorem exists_error_budget' {A₀ A₁ : ℝ≥0} (hA : A₀ < A₁) :
    ∃ e : ℝ≥0, 0 < e ∧ (A₀ : ℝ≥0∞) + ((e : ℝ≥0∞) + e) < A₁ := by
  have hA' : (A₀ : ℝ≥0∞) < A₁ := by exact_mod_cast hA
  obtain ⟨a, ha, hAa⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hA'
  obtain ⟨b, hb, hAb⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hAa
  refine ⟨min a b, lt_min ha hb, ?_⟩
  calc
    _ ≤ (A₀ : ℝ≥0∞) + ((a : ℝ≥0∞) + b) := add_le_add le_rfl
      (add_le_add (by exact_mod_cast min_le_left a b)
        (by exact_mod_cast min_le_right a b))
    _ = ((A₀ : ℝ≥0∞) + a) + b := (add_assoc _ _ _).symm
    _ < (A₁ : ℝ≥0∞) := hAb

/-- A common good comparison time for the conjugate flows and the backward kernels of a
converging point family, along a frequent index set. -/
private theorem exists_common_conjugate_kernel_comparison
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

/-- **A uniform transport bound between converging conjugate flows and converging points**
(Bamler III, `Lem_conv_P_star`). If the conjugate flows `μ^i` converge within the
correspondence on compact time-intervals, `y_i → y_∞` within it, `[a, b]` is an interval of
limit times with `b < t(y_∞)`, and the source distances `d_{W_1}(μ^i_s, ν_{y_i; s})` are
finite, then for some `A₀` eventually `d_{W_1}(μ^i_s, ν_{y_i; s}) < A₀` at every source time
`s ≤ a`. The bound is the limit distance at one good comparison time in `(a, b)`, plus one. -/
theorem exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (μ : ∀ o, (F o).ConjugateHeatFlow) {J J' : Set ℝ}
    (hconj : ConjugateFlowConvergesWithinOnCompacts C (fun o => I o) (fun _ => subset_rfl)
      (fullConjugate μ) J)
    (y : ∀ o, (F o).SpaceTime)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) J')
    {a b : ℝ} (hab : a < b) (hwin : Icc a b ⊆ I none) (hb : b < ((y none).time : ℝ))
    (hfin : ∀ᶠ n in atTop, ∀ (s : I (some n)) (hs : s ≤ (y (some n)).time),
      wassersteinOnePrimal ((μ (some n)).probability s)
        ((F (some n)).kernelProbability s (y (some n)).time hs (y (some n)).point) ≠ ∞) :
    ∃ A₀ : ℝ≥0, ∀ᶠ n in atTop, ∀ (s : I (some n)), (s : ℝ) ≤ a →
      ∀ hs : s ≤ (y (some n)).time,
        wassersteinOnePrimal ((μ (some n)).probability s)
          ((F (some n)).kernelProbability s (y (some n)).time hs (y (some n)).point) <
            A₀ := by
  have hywin : Icc a b ⊆ I none ∩ Iio ((y none).time : ℝ) :=
    fun t ht => ⟨hwin ht, ht.2.trans_lt hb⟩
  obtain ⟨c, hc, n₀, hn₀, hcc, hcy, hcty, hμe, hye⟩ :=
    exists_common_conjugate_kernel_comparison hC μ hconj y hy hab hywin hfin.frequently
      (e := 1) one_pos
  let c₀ : I none := ⟨c, C.subset_domain none hcc.2⟩
  let cn : I (some n₀) := ⟨c, C.subset_domain (some n₀) hcc.1⟩
  let L := wassersteinOnePrimal ((μ none).probability c₀)
    ((F none).kernelProbability c₀ (y none).time hcty.le (y none).point)
  have hL : L ≠ ∞ := by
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
  have hLeq : (L.toNNReal : ℝ≥0∞) = L := ENNReal.coe_toNNReal hL
  obtain ⟨e, he, hbudget⟩ := exists_error_budget' (lt_add_one L.toNNReal)
  refine ⟨L.toNNReal + 1, ?_⟩
  by_contra hbad
  rw [not_eventually] at hbad
  simp only [not_forall, not_lt] at hbad
  have hywin' : Icc a c ⊆ I none ∩ Iio ((y none).time : ℝ) :=
    fun t ht => hywin ⟨ht.1, ht.2.trans hc.2.le⟩
  obtain ⟨s', hs', n, hn, hc', hsy, hty, hμe', hye'⟩ :=
    exists_common_conjugate_kernel_comparison hC μ hconj y hy hc.1 hywin' hbad
      (e := (e : ℝ≥0∞)) (by exact_mod_cast he)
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
  have h2 := conjugate_kernel_wassersteinOnePrimal_mono (F none) (μ none) s₀ c₀
    (y none).time (show s' ≤ c from hs'.2.le) hcty.le (y none).point
  have hlt : wassersteinOnePrimal ((μ (some n)).probability s)
      ((F (some n)).kernelProbability s (y (some n)).time hs (y (some n)).point) <
        ((L.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) :=
    calc _ ≤ _ := h1
      _ ≤ _ := hcomp
      _ ≤ L + ((e : ℝ≥0∞) + e) := add_le_add h2 (add_le_add hμe' hye')
      _ < _ := by rw [← hLeq]; exact hbudget
  exact absurd hA (not_le.2 hlt)

end RicciFlow.Bamler.Structure
