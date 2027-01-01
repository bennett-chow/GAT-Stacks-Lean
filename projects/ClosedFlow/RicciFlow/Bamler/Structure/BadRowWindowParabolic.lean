/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadRowWindowChart
import RicciFlow.Bamler.MetricFlow.PointConvergenceLocalization

/-! # Bad-row window points lie in one P-star neighborhood of the original pole

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5277 (`Lem_conv_P_star`), in the
bad-row window form `BadRowWindowParabolicNeighborhoodStatement E n`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving DifferentialGeometry
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

/-- Transport cost does not see which of two equal metrics defines the slice. -/
theorem wassersteinOnePrimal_riemannianSlice_congr {E : Type uE} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [RegularSpace M]
    [PreconnectedSpace M]
    {g₁ g₂ : SmoothRiemannianMetric 𝓘(ℝ, E) M} (h : g₁ = g₂)
    (μ ν : ProbabilityMeasure (RiemannianSlice g₁))
    (μ' ν' : ProbabilityMeasure (RiemannianSlice g₂))
    (hμ : (μ : Measure (RiemannianSlice g₁)) = (μ' : Measure (RiemannianSlice g₂)))
    (hν : (ν : Measure (RiemannianSlice g₁)) = (ν' : Measure (RiemannianSlice g₂))) :
    wassersteinOnePrimal μ ν = wassersteinOnePrimal μ' ν' := by
  subst h
  rw [Subtype.ext hμ, Subtype.ext hν]

/-- An isometry between metric-flow slices does not increase transport cost. -/
theorem MetricFlow.wassersteinOnePrimal_map_le_of_isometry {I J : Set ℝ}
    (F : MetricFlow.{u} I) (G : MetricFlow.{u} J) (s : I) (s' : J)
    {f : F.Slice s → G.Slice s'} (hf : Isometry f) (μ ν : ProbabilityMeasure (F.Slice s)) :
    wassersteinOnePrimal (μ.map f) (ν.map f) ≤ wassersteinOnePrimal μ ν := by
  simpa only [ENNReal.coe_one, one_mul] using wassersteinOnePrimal_map_le μ ν hf.lipschitzWith

/-- `wassersteinOnePrimal_le_add_map_costs` for slices of two metric flows. -/
theorem MetricFlow.wassersteinOnePrimal_le_add_map_costs_slices {I J : Set ℝ}
    (F : MetricFlow.{u} I) (G : MetricFlow.{u} J) (s : I) (s' : J) {W : Type*} [MetricSpace W]
    (μ ν : ProbabilityMeasure (F.Slice s)) (μ' ν' : ProbabilityMeasure (G.Slice s'))
    {i : F.Slice s → W} {j : G.Slice s' → W} (hi : Isometry i) (hj : Isometry j) :
    letI : MeasurableSpace W := borel W
    haveI : BorelSpace W := ⟨rfl⟩
    wassersteinOnePrimal μ ν ≤ wassersteinOnePrimal μ' ν' +
      (wassersteinOnePrimal (μ.map i) (μ'.map j) + wassersteinOnePrimal (ν.map i) (ν'.map j)) :=
  letI : MeasurableSpace W := borel W
  haveI : BorelSpace W := ⟨rfl⟩
  wassersteinOnePrimal_le_add_map_costs μ ν μ' ν' hi hj

/-- Transport cost in the support pair of a conjugate heat flow dominates the cost of the
underlying probabilities and kernels. -/
theorem MetricFlow.ConjugateHeatFlow.wassersteinOnePrimal_le_ofConjugateHeatFlowSupport
    {I : Set ℝ} {F : MetricFlow.{u} I} (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t)
    (x : (ofConjugateHeatFlowSupport μ).flow.Slice t) :
    wassersteinOnePrimal (μ.probability s) (F.kernelProbability s t hst x.val) ≤
      wassersteinOnePrimal ((ofConjugateHeatFlowSupport μ).conjugate.probability s)
        ((ofConjugateHeatFlowSupport μ).flow.kernelProbability s t hst x) := by
  refine le_trans (le_of_eq ?_) (MetricFlow.wassersteinOnePrimal_map_le_of_isometry
    (ofConjugateHeatFlowSupport μ).flow F s s (μ.restrictSupport_isometry s) _ _)
  congr 1
  · exact Subtype.ext (MetricFlowPair.ofConjugateHeatFlowSupport_map_probability μ s).symm
  · exact Subtype.ext (MetricFlowPair.ofConjugateHeatFlowSupport_map_kernel μ s t hst x).symm

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace CodimTwoBadRowGen

variable {n : ℕ} {Y : ℝ}

private local instance (X : CodimTwoBadRowGen.{u} E n Y) : MeasurableSpace X.M := borel _
private local instance (X : CodimTwoBadRowGen.{u} E n Y) : BorelSpace X.M := ⟨rfl⟩

/-- The translated conjugate measures are the row's, for every base point and time. -/
theorem shift_conjugateKernelMeasure_gen (Z : CodimTwoBadRowGen.{u} E n Y) (t : ℝ) (x : Z.M)
    (s : ℝ) :
    conjugateKernelMeasure Z.shiftMetric Z.shiftKernel t x s =
      conjugateKernelMeasure Z.S.base.metric Z.K (Z.T + t) x (Z.T + s) := by
  have hk : ∀ y : Z.M, Z.shiftKernel x t y s = Z.K x (Z.T + t) y (Z.T + s) := fun y => by
    rw [shiftKernel_apply]
  have hiff : (Z.T + s = Z.T + t) ↔ s = t := add_right_inj _
  unfold conjugateKernelMeasure sliceVolume
  simp only [shiftMetric_apply, hk, hiff]

variable [NeZero (Module.finrank ℝ E)]

/-- The original transport cost between the pole kernel and the kernel of a slab point is at
most the slab cost between the distinguished probability and the kernel of the point. -/
theorem original_wassersteinOnePrimal_le_slab (Z : CodimTwoBadRowGen.{u} E n Y)
    {s t : ℝ} (hs : s ∈ Icc Z.shiftStart 0) (ht : t ∈ Icc Z.shiftStart 0) (hst : s ≤ t)
    (z : Z.slabPair.flow.Slice ⟨t, ht⟩)
    (hTs : Z.T + s ∈ Z.D.carrier) (hTt : Z.T + t ∈ Z.D.carrier) (hT : Z.T ∈ Z.D.carrier)
    (h₁ : (⟨_, hTs⟩ : Z.D.carrier) ≤ ⟨_, hT⟩) (h₂ : (⟨_, hTs⟩ : Z.D.carrier) ≤ ⟨_, hTt⟩) :
    wassersteinOnePrimal
      ((metricFlowOfRicciFlowOn Z.interval Z.flow Z.kernel).kernelProbability ⟨_, hTs⟩ ⟨_, hT⟩
        h₁ Z.p)
      ((metricFlowOfRicciFlowOn Z.interval Z.flow Z.kernel).kernelProbability ⟨_, hTs⟩ ⟨_, hTt⟩
        h₂ (show Z.M from z.val)) ≤
    wassersteinOnePrimal (Z.slabPair.conjugate.probability ⟨s, hs⟩)
      (Z.slabPair.flow.kernelProbability ⟨s, hs⟩ ⟨t, ht⟩ hst z) := by
  refine le_trans (le_of_eq ?_)
    (MetricFlow.ConjugateHeatFlow.wassersteinOnePrimal_le_ofConjugateHeatFlowSupport
      Z.slabConjugate ⟨s, hs⟩ ⟨t, ht⟩ hst z)
  refine wassersteinOnePrimal_riemannianSlice_congr (Z.shiftMetric_apply s).symm _ _ _ _ ?_ ?_
  · exact (metricFlowOfRicciFlowOn_kernel _ _ _ h₁ Z.p).trans
      (slabConjugate_probability Z ⟨s, hs⟩).symm
  · refine (metricFlowOfRicciFlowOn_kernel _ _ _ h₂ _).trans ?_
    change _ = Z.slabFlow.kernel ⟨s, hs⟩ ⟨t, ht⟩ hst z.val
    exact ((metricFlowOfRicciFlowOn_kernel ordConnected_Icc Z.shift_isRicciFlowOn
      Z.shift_isEvolvingHeatKernelOn hst (show Z.M from z.val)).trans
        (Z.shift_conjugateKernelMeasure_gen t _ s)).symm

end CodimTwoBadRowGen

/-- With a singleton slice at the top time `0`, the distinguished probabilities are the
kernels of its point; against the kernels of any point their transport cost is bounded below
any earlier time `b`. -/
theorem MetricFlowPair.exists_wassersteinOnePrimal_conjugate_kernel_lt
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hR : R.times = Iic 0) (hsing : R.HasSingletonSlice 0)
    {H : ℝ≥0} (hH : R.flow.IsHConcentrated H) (t : R.times) (x : R.flow.Slice t)
    {b : ℝ} (hbt : b < t) :
    ∃ A₀ : ℝ≥0, ∀ (s : ℝ) (hs : s ∈ R.times), s ≤ b → ∀ hst : (⟨s, hs⟩ : R.times) ≤ t,
      wassersteinOnePrimal (R.conjugate.probability ⟨s, hs⟩)
        (R.flow.kernelProbability ⟨s, hs⟩ t hst x) < A₀ := by
  obtain ⟨h0, hsub⟩ := hsing
  have hb : b ∈ R.times := by
    rw [hR]
    exact (hbt.trans_le (by simpa [hR] using t.2 : (t : ℝ) ≤ 0)).le
  have ht0 : t ≤ (⟨0, h0⟩ : R.times) := by
    change (t : ℝ) ≤ 0
    simpa [hR] using t.2
  let q : R.flow.Slice ⟨0, h0⟩ := Classical.choice (MetricFlowPair.nonempty_slice R ⟨0, h0⟩)
  have hconj (s : R.times) (hs0 : s ≤ ⟨0, h0⟩) :
      R.conjugate.probability s = R.flow.kernelProbability s ⟨0, h0⟩ hs0 q := by
    apply Subtype.ext
    have hdirac : (R.conjugate.probability ⟨0, h0⟩ : Measure (R.flow.Slice ⟨0, h0⟩)) =
        Measure.dirac q := by
      ext S hS
      by_cases hq : q ∈ S
      · have hSu : S = univ := eq_univ_of_forall fun y => Subsingleton.elim q y ▸ hq
        rw [hSu, measure_univ, measure_univ]
      · have hSe : S = ∅ := eq_empty_of_forall_notMem fun y hy => hq (Subsingleton.elim y q ▸ hy)
        rw [hSe, measure_empty, measure_empty]
    change _ = R.flow.kernel s ⟨0, h0⟩ hs0 q
    exact (R.conjugate.reproduction s ⟨0, h0⟩ hs0).trans
      ((congrArg (fun m => Measure.bind m (R.flow.kernel s ⟨0, h0⟩ hs0)) hdirac).trans
        (Measure.dirac_bind (ProbabilityTheory.Kernel.measurable _) q))
  have hbt' : (⟨b, hb⟩ : R.times) ≤ t := hbt.le
  have hfin := R.flow.kernelProbability_wassersteinOnePrimal_ne_top hH ⟨b, hb⟩ ⟨0, h0⟩ t
    (hbt'.trans ht0) hbt' q x
  refine ⟨(wassersteinOnePrimal (R.flow.kernelProbability ⟨b, hb⟩ ⟨0, h0⟩ (hbt'.trans ht0) q)
    (R.flow.kernelProbability ⟨b, hb⟩ t hbt' x)).toNNReal + 1, fun s hs hsb hst => ?_⟩
  rw [hconj ⟨s, hs⟩ (hst.trans ht0)]
  refine (R.flow.wassersteinOnePrimal_kernel_mono_of_terminal_times ⟨s, hs⟩ ⟨b, hb⟩ ⟨0, h0⟩ t
    hsb (hbt'.trans ht0) hbt' q x).trans_lt ?_
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal hfin, ENNReal.coe_one]
  exact ENNReal.lt_add_right hfin one_ne_zero

/-- Two positive errors fit under a strict gap. -/
private theorem exists_error_budget_lt {A₀ A₁ : ℝ≥0} (hA : A₀ < A₁) :
    ∃ e : ℝ≥0, 0 < e ∧ (A₀ : ℝ≥0∞) + ((e : ℝ≥0∞) + e) < A₁ := by
  have hA' : (A₀ : ℝ≥0∞) < A₁ := by exact_mod_cast hA
  obtain ⟨c, hc, hAc⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hA'
  obtain ⟨d, hd, hAd⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hAc
  refine ⟨min c d, lt_min hc hd, ?_⟩
  calc
    _ ≤ (A₀ : ℝ≥0∞) + ((c : ℝ≥0∞) + d) := add_le_add le_rfl
      (add_le_add (by exact_mod_cast min_le_left c d)
        (by exact_mod_cast min_le_right c d))
    _ = ((A₀ : ℝ≥0∞) + c) + d := (add_assoc _ _ _).symm
    _ < (A₁ : ℝ≥0∞) := hAd

/-- **`Lem_conv_P_star` on bad-row windows** (`BadRowWindowParabolicNeighborhoodStatement`).
The comparison time `s ∈ (a, t_∞)` is chosen after extracting subsequences; the limit cost
`d_{W₁}(ν^∞_s, ν_{x_∞; s})` is bounded uniformly below `t_∞` through the singleton slice of
the limit at `0`, and the row cost passes from the window to the original row. -/
theorem badRowWindowParabolicNeighborhood (n : ℕ) :
    BadRowWindowParabolicNeighborhoodStatement.{u} E n := by
  intro _ _ Y X _ φ R C hX a M hS Z hconv
  have hta : a < ((Z none).time : ℝ) := (Z none).time.2.1.2.1
  have ht0 : ((Z none).time : ℝ) < 0 := (Z none).time.2.1.2.2
  set τ : ℝ := ((Z none).time : ℝ) with hτ
  have hRt : R.times = Iic 0 := hX.2.1
  have hH : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hX.2.2.2.1 (Iic 0) subset_rfl).concentrated
  let a₁ : ℝ := a + (τ - a) / 3
  let b₁ : ℝ := a + 2 * (τ - a) / 3
  have haa₁ : a < a₁ := by simp only [a₁]; linarith
  have hab₁ : a₁ < b₁ := by simp only [a₁, b₁]; linarith
  have hb₁τ : b₁ < τ := by simp only [b₁]; linarith
  obtain ⟨A₀, hA₀⟩ := MetricFlowPair.exists_wassersteinOnePrimal_conjugate_kernel_lt R hRt
    hX.2.2.2.2.1 hH ⟨τ, (Z none).time.2.2⟩ (Z none).point hb₁τ
  obtain ⟨e, he, hbudget⟩ := exists_error_budget_lt (lt_add_one A₀)
  refine ⟨A₀ + 1, ⟨-a, by linarith⟩, ?_⟩
  by_contra hbad
  rw [not_eventually] at hbad
  have hwin : Icc a₁ b₁ ⊆ (badRowWindow X φ R M a none).times ∩ Iio τ := by
    intro u hu
    have hu0 : u ≤ 0 := by linarith [hu.2]
    refine ⟨⟨⟨hu0, by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩,
      (show u < τ by linarith [hu.2])⟩
    change u ∈ R.times
    rw [hRt]
    exact hu0
  have hxc := ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).mp hconv).2 a₁ b₁
    hwin
  have hyc := hS.converges.conjugateFlowConvergesWithinOnCompacts a₁ b₁
    (fun u hu => (hwin hu).1)
  obtain ⟨ns, hns, hBn⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨κ, hκ, Nx, hNx, hxstrict⟩ := hxc.exists_subsequence_ae_strict hns
  obtain ⟨ψ, hψ, Ny, hNy, hystrict⟩ := hyc.exists_subsequence_ae_strict (hns.comp hκ)
  obtain ⟨s, hs, hsbad⟩ := exists_mem_Ioo_notMem_of_volume_eq_zero
    (measure_union_null hNx hNy) hab₁
  have hsc : s ∈ Icc a₁ b₁ := Ioo_subset_Icc_self hs
  have hsA : s ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ Icc a₁ b₁ := ⟨(hwin hsc).1.1, hsc⟩
  obtain ⟨hxmem, hxW⟩ := hxstrict s ⟨⟨hwin hsc, hsA⟩, fun h => hsbad (Or.inl h)⟩
  obtain ⟨hymem, hyW⟩ := hystrict s ⟨⟨(hwin hsc).1, hsA⟩, fun h => hsbad (Or.inr h)⟩
  have hepos : (0 : ℝ≥0∞) < e := by exact_mod_cast he
  obtain ⟨k, ⟨hxk, hyk⟩, hxek, hyek⟩ := (((hψ.tendsto_atTop.eventually hxmem).and hymem).and
    ((hψ.tendsto_atTop.eventually (hxW e hepos)).and (hyW e hepos))).exists
  apply hBn (κ (ψ k))
  intro hT ht hb
  set m := ns (κ (ψ k)) with hm
  set W := X (φ (m + M)) with hW
  have hsm : s < ((Z (some m)).time : ℝ) := hxk.1.2
  have htma : a < ((Z (some m)).time : ℝ) := (Z (some m)).time.2.1.2.1
  have htm0 : ((Z (some m)).time : ℝ) < 0 := (Z (some m)).time.2.1.2.2
  have hsS : s ∈ Icc W.shiftStart 0 := hxk.1.1.2
  have htmS : ((Z (some m)).time : ℝ) ∈ Icc W.shiftStart 0 := (Z (some m)).time.2.2
  have hsτ : s < τ := hsc.2.trans_lt hb₁τ
  have hs0 : s < 0 := hsτ.trans ht0
  have hlow : W.T - ((⟨-a, by linarith⟩ : ℝ≥0) : ℝ) ≤ W.T + s := by
    simp only
    linarith [hs.1]
  have hTs : W.T + s ∈ W.D.carrier := W.interval.out hb hT ⟨hlow, by linarith⟩
  let O := metricFlowOfRicciFlowOn W.interval W.flow W.kernel
  have h₁ : (⟨_, hb⟩ : W.D.carrier) ≤ ⟨_, hTs⟩ := hlow
  have h₂ : (⟨_, hTs⟩ : W.D.carrier) ≤ ⟨_, hT⟩ := show W.T + s ≤ W.T by linarith
  have h₃ : (⟨_, hTs⟩ : W.D.carrier) ≤ ⟨_, ht⟩ :=
    show W.T + s ≤ W.T + ((Z (some m)).time : ℝ) by linarith
  refine ⟨h₁.trans h₃, by simp only [NNReal.coe_zero, add_zero]; linarith, ?_⟩
  refine (O.wassersteinOnePrimal_kernel_mono_of_terminal_times ⟨_, hb⟩ ⟨_, hTs⟩ ⟨_, hT⟩ ⟨_, ht⟩
    h₁ h₂ h₃ W.p _).trans_lt ?_
  refine (W.original_wassersteinOnePrimal_le_slab hsS htmS hsm.le (Z (some m)).point hTs ht hT
    h₂ h₃).trans_lt ?_
  have hsR : s ∈ R.times := (hwin hsc).1.2
  have hsτ' : (⟨s, hsR⟩ : R.times) ≤ ⟨τ, (Z none).time.2.2⟩ := hsτ.le
  have hl := hA₀ s hsR hsc.2 hsτ'
  have he₁ := hyek hyk.1 (hwin hsc).1 hyk.2
  have he₂ := hxek hxk.1 (hwin hsc) hxk.2
  refine lt_of_le_of_lt ?_ hbudget
  exact (MetricFlow.wassersteinOnePrimal_le_add_map_costs_slices
    (badRowWindow X φ R M a (some m)).flow (badRowWindow X φ R M a none).flow
    ⟨s, hyk.1⟩ ⟨s, (hwin hsc).1⟩ _ _ (R.conjugate.probability ⟨s, hsR⟩)
    (R.flow.kernelProbability ⟨s, hsR⟩ ⟨τ, (Z none).time.2.2⟩ hsτ' (Z none).point)
    (((badRowWindowCorrespondence X φ R C M a).restrictTime inter_subset_left).isometry_embedding
      (some m) ⟨s, hyk.2.1⟩)
    (((badRowWindowCorrespondence X φ R C M a).restrictTime inter_subset_left).isometry_embedding
      none ⟨s, hyk.2.2⟩)).trans (add_le_add hl.le (add_le_add he₁ he₂))

end RicciFlow.Bamler.Structure
