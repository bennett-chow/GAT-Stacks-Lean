/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.FreezeRadius
import DifferentialGeometry.Analysis.Schauder.Holder.CompactRegularity

/-! # Local Hölder fields, finite products, and compactly supported extensions -/

noncomputable section
open Set Filter Metric
open scoped Topology NNReal ContDiff
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Schauder

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] {α : ℝ≥0} {U : Set X}

def LocallyHolderOn (α : ℝ≥0) (f : X → F) (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ s ∈ 𝓝 x, ∃ C : ℝ≥0, HolderOnWith C α f s

theorem LocallyHolderOn.mono {f : X → F} (h : LocallyHolderOn α f U) {V : Set X}
    (hVU : V ⊆ U) : LocallyHolderOn α f V := fun x hx => h x (hVU hx)

theorem LocallyHolderOn.congr {f g : X → F} (hU : IsOpen U) (h : LocallyHolderOn α f U)
    (hfg : EqOn f g U) : LocallyHolderOn α g U := by
  intro x hx
  obtain ⟨s, hs, C, hC⟩ := h x hx
  refine ⟨s ∩ U, inter_mem hs (hU.mem_nhds hx), C, ?_⟩
  intro a ha b hb
  rw [← hfg ha.2, ← hfg hb.2]
  exact hC a ha.1 b hb.1

theorem LocallyHolderOn.continuousOn {f : X → F} (h : LocallyHolderOn α f U) (hα : 0 < α) :
    ContinuousOn f U := by
  intro x hx
  obtain ⟨s, hs, C, hC⟩ := h x hx
  exact ((hC.continuousOn hα).continuousAt hs).continuousWithinAt

theorem locallyHolderOn_const (a : F) : LocallyHolderOn α (fun _ : X => a) U :=
  fun _ _ => ⟨univ, univ_mem, 0, (HolderWith.const).holderOnWith _⟩

theorem LocallyHolderOn.add {f g : X → F} (hf : LocallyHolderOn α f U)
    (hg : LocallyHolderOn α g U) : LocallyHolderOn α (fun x => f x + g x) U := by
  intro x hx
  obtain ⟨s, hs, C, hC⟩ := hf x hx
  obtain ⟨t, ht, D, hD⟩ := hg x hx
  refine ⟨s ∩ t, inter_mem hs ht, C + D, HolderWith.restrict_iff.mp ?_⟩
  exact holderWith_add (HolderWith.restrict_iff.mpr (hC.mono inter_subset_left))
    (HolderWith.restrict_iff.mpr (hD.mono inter_subset_right))

theorem LocallyHolderOn.neg {f : X → F} (hf : LocallyHolderOn α f U) :
    LocallyHolderOn α (fun x => -f x) U := by
  intro x hx
  obtain ⟨s, hs, C, hC⟩ := hf x hx
  exact ⟨s, hs, C, fun y hy z hz => by simpa only [edist_neg_neg] using hC y hy z hz⟩

theorem LocallyHolderOn.sub {f g : X → F} (hf : LocallyHolderOn α f U)
    (hg : LocallyHolderOn α g U) : LocallyHolderOn α (fun x => f x - g x) U := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem locallyHolderOn_sum {ι : Type*} [Fintype ι] {f : ι → X → F}
    (h : ∀ i, LocallyHolderOn α (f i) U) : LocallyHolderOn α (fun x => ∑ i, f i x) U := by
  classical
  have hh (s : Finset ι) : LocallyHolderOn α (fun x => ∑ i ∈ s, f i x) U := by
    induction s using Finset.induction_on with
    | empty => simpa using (locallyHolderOn_const (α := α) (U := U) (0 : F))
    | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
  exact hh _

theorem LocallyHolderOn.clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {f : X → F} (hf : LocallyHolderOn α f U) (L : F →L[ℝ] G) :
    LocallyHolderOn α (fun x => L (f x)) U := by
  intro x hx
  obtain ⟨s, hs, C, hC⟩ := hf x hx
  refine ⟨s, hs, ‖L‖₊ * C, holderOnWith_iff_dist_bound_real.mpr fun y hy z hz => ?_⟩
  exact (L.lipschitzWith.dist_le_mul _ _).trans (by
    simpa only [NNReal.coe_mul, coe_nnnorm, mul_assoc] using
      mul_le_mul_of_nonneg_left (hC.dist_le hy hz) L.opNorm_nonneg)

theorem LocallyHolderOn.exists_ball {f : X → F} (hf : LocallyHolderOn α f U)
    {x : X} (hx : x ∈ U) : ∃ r : ℝ, 0 < r ∧ ∃ C, HolderOnWith C α f (closedBall x r) := by
  obtain ⟨s, hs, C, hC⟩ := hf x hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨r / 2, by positivity, C, hC.mono ((closedBall_subset_ball (by linarith)).trans hsub)⟩

theorem LocallyHolderOn.smul [NormedSpace ℝ F] {a : X → ℝ} {f : X → F}
    (hα : 0 < α) (ha : LocallyHolderOn α a U) (hf : LocallyHolderOn α f U) :
    LocallyHolderOn α (fun x => a x • f x) U := by
  intro x hx
  obtain ⟨s, hs, C, hC⟩ := ha x hx
  obtain ⟨t, ht, D, hD⟩ := hf x hx
  have hca := (hC.continuousOn hα).continuousAt hs
  have hcf := (hD.continuousOn hα).continuousAt ht
  have hA := hca.norm.eventually_lt_const (by linarith : ‖a x‖ < ‖a x‖ + 1)
  have hF := hcf.norm.eventually_lt_const (by linarith : ‖f x‖ < ‖f x‖ + 1)
  let q := (s ∩ t) ∩ {y | ‖a y‖ < ‖a x‖ + 1 ∧ ‖f y‖ < ‖f x‖ + 1}
  refine ⟨q, inter_mem (inter_mem hs ht) (hA.and hF),
    (‖a x‖₊ + 1) * D + (‖f x‖₊ + 1) * C, HolderWith.restrict_iff.mp ?_⟩
  apply holderWith_smul_of_norm_le (M := ‖a x‖₊ + 1) (N := ‖f x‖₊ + 1)
    (HolderWith.restrict_iff.mpr (hC.mono fun _ h => h.1.1))
    (HolderWith.restrict_iff.mpr (hD.mono fun _ h => h.1.2))
  · exact fun y => y.property.2.1.le
  · exact fun y => y.property.2.2.le

end DifferentialGeometry.HarmonicRadius
