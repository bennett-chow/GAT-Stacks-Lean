/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Bamler.MetricFlow.ConjugateFlowTimewise
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood
import RicciFlow.Bamler.MetricFlow.IntrinsicLimit
import RicciFlow.MeasureTheory.WassersteinOne.PairComparison

/-! # Point convergence and actual parabolic neighborhoods

Neighborhood comparison for arbitrary metric flows and their original point
families. On every compact interval of the actual limit time domain, the
correspondence ambient times are conull. No distinguished conjugate measure,
full-support restriction, or point displacement is required.

The common comparison time is chosen after extracting subsequences of both
backward kernel families. All original kernels and embeddings are retained.
Bamler III, arXiv:2009.03243v2, `Lem_conv_P_star` (a), (b), supplies the first
application. The pair-convergence API is a corollary in Structure.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence

variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
  {C : Correspondence.{u, v} F A}

private def embeddedPointKernel (C : Correspondence.{u, v} F A)
    (x : ∀ o, (F o).SpaceTime) (o : Option ℕ) (s : ℝ) (hs : s ∈ C.times o)
    (hst : s ≤ (x o).time) : ProbabilityMeasure (C.Space ⟨s, C.subset_ambient o hs⟩) :=
  ((F o).kernelProbability ⟨s, C.subset_domain o hs⟩ (x o).time hst (x o).point).map
    (C.embedding o ⟨s, hs⟩)

private theorem exists_transport_error_budget {A₀ A₁ : ℝ≥0} (hA : A₀ < A₁) :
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

private theorem exists_common_kernel_comparison
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (x y : ∀ o, (F o).SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅)
    {a b : ℝ} (hab : a < b)
    (hxwin : Icc a b ⊆ I none ∩ Iio ((x none).time : ℝ))
    (hywin : Icc a b ⊆ I none ∩ Iio ((y none).time : ℝ))
    {B : ℕ → Prop} (hB : ∃ᶠ n in atTop, B n)
    {R : ℕ → ℝ → Prop} (hR : ∀ s ∈ Ioo a b, ∀ᶠ n in atTop, R n s)
    {e : ℝ≥0∞} (he : 0 < e) :
    ∃ s ∈ Ioo a b, ∃ n, B n ∧ R n s ∧
      ∃ hc : s ∈ C.commonTimes (some n) none,
      ∃ hsx : s < ((x (some n)).time : ℝ),
      ∃ hsy : s < ((y (some n)).time : ℝ),
      ∃ htx : s < ((x none).time : ℝ),
      ∃ hty : s < ((y none).time : ℝ),
        wassersteinOnePrimal
          (embeddedPointKernel C x (some n) s hc.1 hsx.le)
          (embeddedPointKernel C x none s hc.2 htx.le) ≤ e ∧
        wassersteinOnePrimal
          (embeddedPointKernel C y (some n) s hc.1 hsy.le)
          (embeddedPointKernel C y none s hc.2 hty.le) ≤ e := by
  obtain ⟨ns, hns, hBn⟩ := extraction_of_frequently_atTop hB
  have hxc := ((C.pointConvergesWithin_iff _ _ _).mp hx).2 a b hxwin
  have hyc := ((C.pointConvergesWithin_iff _ _ _).mp hy).2 a b hywin
  obtain ⟨κ, hκ, Nx, hNx, hxstrict⟩ := hxc.exists_subsequence_ae_strict hns
  obtain ⟨ψ, hψ, Ny, hNy, hystrict⟩ := hyc.exists_subsequence_ae_strict (hns.comp hκ)
  have hnull : volume ((Nx ∪ Ny) ∪ (Icc a b \ A)) = 0 :=
    measure_union_null (measure_union_null hNx hNy)
      (hC a b (fun t ht => (hxwin ht).1))
  obtain ⟨s, hs, hsbad⟩ := exists_mem_Ioo_notMem_of_volume_eq_zero hnull hab
  have hsc : s ∈ Icc a b := Ioo_subset_Icc_self hs
  have hsA : s ∈ A := by
    by_contra h
    exact hsbad (Or.inr ⟨hsc, h⟩)
  have hsNx : s ∉ Nx := fun h => hsbad (Or.inl (Or.inl h))
  have hsNy : s ∉ Ny := fun h => hsbad (Or.inl (Or.inr h))
  obtain ⟨hxmem, hxW⟩ := hxstrict s ⟨⟨hxwin hsc, hsA, hsc⟩, hsNx⟩
  obtain ⟨hymem, hyW⟩ := hystrict s ⟨⟨hywin hsc, hsA, hsc⟩, hsNy⟩
  have hgood : ∀ᶠ k in atTop, R (ns (κ (ψ k))) s ∧
      ∃ hc : s ∈ C.commonTimes (some (ns (κ (ψ k)))) none,
      ∃ hsx : s < ((x (some (ns (κ (ψ k))))).time : ℝ),
      ∃ hsy : s < ((y (some (ns (κ (ψ k))))).time : ℝ),
        wassersteinOnePrimal
          (embeddedPointKernel C x (some (ns (κ (ψ k)))) s hc.1 hsx.le)
          (embeddedPointKernel C x none s hc.2 (hxwin hsc).2.le) ≤ e ∧
        wassersteinOnePrimal
          (embeddedPointKernel C y (some (ns (κ (ψ k)))) s hc.1 hsy.le)
          (embeddedPointKernel C y none s hc.2 (hywin hsc).2.le) ≤ e := by
    filter_upwards [hψ.tendsto_atTop.eventually hxmem, hymem,
      hψ.tendsto_atTop.eventually (hxW e he), hyW e he,
      ((hns.comp hκ).comp hψ).tendsto_atTop.eventually (hR s hs)]
      with k hxm hym hxe hye hRk
    have hc : s ∈ C.commonTimes (some (ns (κ (ψ k)))) none :=
      ⟨hxm.2.1.1, hxm.2.2.1⟩
    refine ⟨hRk, hc, hxm.1.2, hym.1.2, ?_, ?_⟩
    · exact hxe hxm.1 (hxwin hsc) hxm.2
    · exact hye hym.1 (hywin hsc) hym.2
  obtain ⟨k, hRk, hc, hsx, hsy, hxe, hye⟩ := hgood.exists
  exact ⟨s, hs, ns (κ (ψ k)), hBn (κ (ψ k)), hRk, hc, hsx, hsy,
    (hxwin hsc).2, (hywin hsc).2, hxe, hye⟩

/-- Frequent membership in the smaller actual source P-star neighborhoods implies
membership of the limit in the enlarged limit neighborhood. The spatial and
backward radii have strict slack; the forward radius may be unchanged. All
kernels, slice metrics, and embeddings belong to the original F and C. -/
theorem mem_parabolicNeighborhood_of_pointConverges_of_frequently_mem
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (hTimes : (I none).OrdConnected)
    (x y : ∀ o, (F o).SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ ≤ p₁)
    (hbase : ((x none).time : ℝ) - m₁ ∈ I none)
    (hmem : ∃ᶠ n in atTop,
      ∃ hb : ((x (some n)).time : ℝ) - m₀ ∈ I (some n),
        y (some n) ∈ (F (some n)).parabolicNeighborhood (x (some n)) A₀ m₀ p₀ hb) :
    y none ∈ (F none).parabolicNeighborhood (x none) A₁ m₁ p₁ hbase := by
  have htx := ((C.pointConvergesWithin_iff _ _ _).mp hx).1
  have hty := ((C.pointConvergesWithin_iff _ _ _).mp hy).1
  have hlower : ((x none).time : ℝ) - m₀ ≤ (y none).time :=
    le_of_tendsto_of_tendsto_of_frequently (htx.sub_const (m₀ : ℝ)) hty
      (hmem.mono fun n ⟨_, hl, _, _⟩ => hl)
  have hupper : ((y none).time : ℝ) ≤ (x none).time + p₀ :=
    le_of_tendsto_of_tendsto_of_frequently hty (htx.add_const (p₀ : ℝ))
      (hmem.mono fun n ⟨_, _, hu, _⟩ => hu)
  have hmreal : (m₀ : ℝ) < m₁ := by exact_mod_cast hm
  have hgap : ((x none).time : ℝ) - m₁ < (x none).time - m₀ :=
    sub_lt_sub_left hmreal _
  obtain ⟨b, hbL, hbU⟩ := exists_between hgap
  obtain ⟨a, haL, hab⟩ := exists_between hbL
  have hxwin : Icc a b ⊆ I none ∩ Iio ((x none).time : ℝ) := by
    intro t ht
    have htT : t < ((x none).time : ℝ) :=
      (ht.2.trans_lt hbU).trans_le (sub_le_self _ m₀.coe_nonneg)
    exact ⟨hTimes.out hbase (x none).time.property ⟨haL.le.trans ht.1, htT.le⟩, htT⟩
  have hywin : Icc a b ⊆ I none ∩ Iio ((y none).time : ℝ) :=
    fun t ht => ⟨(hxwin ht).1, (ht.2.trans_lt hbU).trans_le hlower⟩
  obtain ⟨e, he, hbudget⟩ := exists_transport_error_budget hA
  have hR : ∀ s ∈ Ioo a b, ∀ᶠ n in atTop, s < ((x (some n)).time : ℝ) - m₀ :=
    fun s hs => (htx.sub_const (m₀ : ℝ)).eventually_const_lt (hs.2.trans hbU)
  obtain ⟨s, hs, n, hn, hsn, hc, hsx, hsy, htxs, htys, hxe, hye⟩ :=
    exists_common_kernel_comparison hC x y hx hy hab hxwin hywin hmem hR
      (show (0 : ℝ≥0∞) < e by exact_mod_cast he)
  obtain ⟨hbn, hynlow, _, hyncost⟩ := hn
  let sn : I (some n) := ⟨s, C.subset_domain (some n) hc.1⟩
  let s₀ : I none := ⟨s, C.subset_domain none hc.2⟩
  let μn := (F (some n)).kernelProbability sn (x (some n)).time hsx.le (x (some n)).point
  let νn := (F (some n)).kernelProbability sn (y (some n)).time hsy.le (y (some n)).point
  let μ₀ := (F none).kernelProbability s₀ (x none).time htxs.le (x none).point
  let ν₀ := (F none).kernelProbability s₀ (y none).time htys.le (y none).point
  have hsource : wassersteinOnePrimal μn νn < (A₀ : ℝ≥0∞) :=
    ((F (some n)).wassersteinOnePrimal_kernel_mono_of_terminal_times
      sn ⟨((x (some n)).time : ℝ) - m₀, hbn⟩ (x (some n)).time (y (some n)).time
      hsn.le (sub_le_self _ m₀.coe_nonneg) hynlow (x (some n)).point
      (y (some n)).point).trans_lt hyncost
  have hi := C.isometry_embedding (some n) ⟨s, hc.1⟩
  have hj := C.isometry_embedding none ⟨s, hc.2⟩
  have hcompare := wassersteinOnePrimal_le_add_map_costs μ₀ ν₀ μn νn hj hi
  rw [wassersteinOnePrimal_map_comm μ₀ μn hj hi,
    wassersteinOnePrimal_map_comm ν₀ νn hj hi] at hcompare
  have hlimit : wassersteinOnePrimal μ₀ ν₀ < (A₁ : ℝ≥0∞) :=
    (hcompare.trans (add_le_add hsource.le (add_le_add hxe hye))).trans_lt hbudget
  refine ⟨?_, ?_, ?_⟩
  · exact (sub_le_sub_left hmreal.le _).trans hlower
  · exact hupper.trans (add_le_add le_rfl (by exact_mod_cast hp))
  · have hLs : ((x none).time : ℝ) - m₁ ≤ s := haL.le.trans hs.1.le
    exact ((F none).wassersteinOnePrimal_kernel_mono_of_terminal_times
      ⟨((x none).time : ℝ) - m₁, hbase⟩ s₀ (x none).time (y none).time hLs
      htxs.le htys.le (x none).point (y none).point).trans_lt hlimit

/-- Limit membership in the smaller P-star neighborhood implies eventual source
membership in the enlarged one, whenever the latter base times exist eventually.
This is the literal neighborhood-existence qualification of the source lemma.
The moving source base times are retained; they are never identified with the
fixed limit comparison time. -/
theorem eventually_mem_parabolicNeighborhood_of_pointConverges
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (hTimes : (I none).OrdConnected)
    (x y : ∀ o, (F o).SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ < p₁)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ I none)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ I none)
    (hsourceBase : ∀ᶠ n in atTop,
      ((x (some n)).time : ℝ) - m₁ ∈ I (some n))
    (hmem : y none ∈ (F none).parabolicNeighborhood (x none) A₀ m₀ p₀ hbase₀) :
    ∀ᶠ n in atTop,
      ∃ hb : ((x (some n)).time : ℝ) - m₁ ∈ I (some n),
        y (some n) ∈ (F (some n)).parabolicNeighborhood (x (some n)) A₁ m₁ p₁ hb := by
  obtain ⟨hyLower, hyUpper, hyCost⟩ := hmem
  by_contra hbad
  rw [not_eventually] at hbad
  have htx := ((C.pointConvergesWithin_iff _ _ _).mp hx).1
  have hty := ((C.pointConvergesWithin_iff _ _ _).mp hy).1
  have hmreal : (m₀ : ℝ) < m₁ := by exact_mod_cast hm
  have hpreal : (p₀ : ℝ) < p₁ := by exact_mod_cast hp
  have hgap : ((x none).time : ℝ) - m₁ < (x none).time - m₀ :=
    sub_lt_sub_left hmreal _
  obtain ⟨b, hbL, hbU⟩ := exists_between hgap
  obtain ⟨a, haL, hab⟩ := exists_between hbL
  have hxwin : Icc a b ⊆ I none ∩ Iio ((x none).time : ℝ) := by
    intro t ht
    have htT : t < ((x none).time : ℝ) :=
      (ht.2.trans_lt hbU).trans_le (sub_le_self _ m₀.coe_nonneg)
    exact ⟨hTimes.out hbase₁ (x none).time.property ⟨haL.le.trans ht.1, htT.le⟩, htT⟩
  have hywin : Icc a b ⊆ I none ∩ Iio ((y none).time : ℝ) :=
    fun t ht => ⟨(hxwin ht).1, (ht.2.trans_lt hbU).trans_le hyLower⟩
  have hupper : ∀ᶠ n in atTop,
      ((y (some n)).time : ℝ) ≤ (x (some n)).time + p₁ :=
    (hty.eventually_lt (htx.add_const (p₁ : ℝ))
      (hyUpper.trans_lt (add_lt_add_of_le_of_lt le_rfl hpreal))).mono fun _ h => h.le
  let R (n : ℕ) (s : ℝ) : Prop :=
    ((x (some n)).time : ℝ) - m₁ ∈ I (some n) ∧
      ((x (some n)).time : ℝ) - m₁ < s ∧
      ((y (some n)).time : ℝ) ≤ (x (some n)).time + p₁
  have hR : ∀ s ∈ Ioo a b, ∀ᶠ n in atTop, R n s := by
    intro s hs
    exact hsourceBase.and (((htx.sub_const (m₁ : ℝ)).eventually_lt_const
      (haL.trans hs.1)).and hupper)
  obtain ⟨e, he, hbudget⟩ := exists_transport_error_budget hA
  obtain ⟨s, hs, n, hn, hRn, hc, hsx, hsy, htxs, htys, hxe, hye⟩ :=
    exists_common_kernel_comparison hC x y hx hy hab hxwin hywin hbad hR
      (show (0 : ℝ≥0∞) < e by exact_mod_cast he)
  let sn : I (some n) := ⟨s, C.subset_domain (some n) hc.1⟩
  let s₀ : I none := ⟨s, C.subset_domain none hc.2⟩
  let μn := (F (some n)).kernelProbability sn (x (some n)).time hsx.le (x (some n)).point
  let νn := (F (some n)).kernelProbability sn (y (some n)).time hsy.le (y (some n)).point
  let μ₀ := (F none).kernelProbability s₀ (x none).time htxs.le (x none).point
  let ν₀ := (F none).kernelProbability s₀ (y none).time htys.le (y none).point
  have hsU : s ≤ ((x none).time : ℝ) - m₀ := (hs.2.trans hbU).le
  have hlimit : wassersteinOnePrimal μ₀ ν₀ < (A₀ : ℝ≥0∞) :=
    ((F none).wassersteinOnePrimal_kernel_mono_of_terminal_times s₀
      ⟨((x none).time : ℝ) - m₀, hbase₀⟩ (x none).time (y none).time hsU
      (sub_le_self _ m₀.coe_nonneg) hyLower (x none).point (y none).point).trans_lt hyCost
  have hi := C.isometry_embedding (some n) ⟨s, hc.1⟩
  have hj := C.isometry_embedding none ⟨s, hc.2⟩
  have hcompare := wassersteinOnePrimal_le_add_map_costs μn νn μ₀ ν₀ hi hj
  have hsource : wassersteinOnePrimal μn νn < (A₁ : ℝ≥0∞) :=
    (hcompare.trans (add_le_add hlimit.le (add_le_add hxe hye))).trans_lt hbudget
  apply hn
  refine ⟨hRn.1, hRn.2.1.le.trans hsy.le, hRn.2.2, ?_⟩
  exact ((F (some n)).wassersteinOnePrimal_kernel_mono_of_terminal_times
    ⟨((x (some n)).time : ℝ) - m₁, hRn.1⟩ sn (x (some n)).time (y (some n)).time
    hRn.2.1.le hsx.le hsy.le (x (some n)).point (y (some n)).point).trans_lt hsource

/-- An actual eventual upper-time bound permits a closed forward radius,
including zero, in the limit-to-source neighborhood comparison. -/
theorem eventually_mem_parabolicNeighborhood_of_pointConverges_of_eventually_time_le
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (hTimes : (I none).OrdConnected)
    (x y : ∀ o, (F o).SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ I none)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ I none)
    (hsourceBase : ∀ᶠ n in atTop,
      ((x (some n)).time : ℝ) - m₁ ∈ I (some n))
    (hupper : ∀ᶠ n in atTop, ((y (some n)).time : ℝ) ≤ (x (some n)).time + p₁)
    (hmem : y none ∈ (F none).parabolicNeighborhood (x none) A₀ m₀ p₀ hbase₀) :
    ∀ᶠ n in atTop,
      ∃ hb : ((x (some n)).time : ℝ) - m₁ ∈ I (some n),
        y (some n) ∈ (F (some n)).parabolicNeighborhood (x (some n)) A₁ m₁ p₁ hb := by
  have he := eventually_mem_parabolicNeighborhood_of_pointConverges hC hTimes x y hx hy
    hA hm (show p₀ < p₀ + 1 by simp) hbase₀ hbase₁ hsourceBase hmem
  filter_upwards [he, hupper] with n hn hu
  obtain ⟨hb, hl, _, hc⟩ := hn
  exact ⟨hb, hl, hu, hc⟩

end Bamler.MetricFlow.Correspondence
