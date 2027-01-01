/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitzAlgebra
import CheegerColdingNaber.MeasureTheory.PointwiseLipschitzEnergy
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Topology.Sequences

/-! The strong form of the relaxed 2-slope in AGS (2013), Definition 4.2, p.979.
The pairs use canonical L2 spaces and actual Lipschitz representatives. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Actual Lipschitz functions and L2 majorants of their pointwise upper slopes. -/
def lipschitzSlopeGraph (μ : Measure X) : Set (Lp ℝ 2 μ × Lp ℝ 2 μ) :=
  {p | ∃ F : X → ℝ, ∃ A : ℝ≥0, LipschitzWith A F ∧ F =ᵐ[μ] p.1 ∧
    ∀ᵐ x ∂μ, (pointwiseLipschitz F x).toReal ≤ p.2 x}

/-- Relaxed 2-slope, in the strong graph-closure formulation. -/
def IsRelaxedSlope (μ : Measure X) (f g : Lp ℝ 2 μ) : Prop :=
  (f, g) ∈ closure (lipschitzSlopeGraph μ)

/-- The relaxed graph is closed in the product L2 topology. -/
theorem isClosed_relaxedSlope_graph (μ : Measure X) :
    IsClosed {p : Lp ℝ 2 μ × Lp ℝ 2 μ | IsRelaxedSlope μ p.1 p.2} :=
  isClosed_closure

/-- Strong relaxation is equivalent to actual Lipschitz recovery functions and
strongly convergent L2 upper majorants. -/
theorem isRelaxedSlope_iff_exists_sequence (μ : Measure X) (f g : Lp ℝ 2 μ) :
    IsRelaxedSlope μ f g ↔
      ∃ u v : ℕ → Lp ℝ 2 μ, ∃ F : ℕ → X → ℝ, ∃ A : ℕ → ℝ≥0,
        (∀ i, LipschitzWith (A i) (F i)) ∧ (∀ i, F i =ᵐ[μ] u i) ∧
        (∀ i, ∀ᵐ x ∂μ, (pointwiseLipschitz (F i) x).toReal ≤ v i x) ∧
        Tendsto u atTop (𝓝 f) ∧ Tendsto v atTop (𝓝 g) := by
  classical
  constructor
  · intro h
    obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp h
    choose F A hF hfu hFv using hw
    exact ⟨fun i => (w i).1, fun i => (w i).2, F, A, hF, hfu, hFv,
      (continuous_fst.tendsto (f, g)).comp ht, (continuous_snd.tendsto (f, g)).comp ht⟩
  · rintro ⟨u, v, F, A, hF, hfu, hFv, hu, hv⟩
    exact mem_closure_iff_seq_limit.mpr
      ⟨fun i => (u i, v i), fun i => ⟨F i, A i, hF i, hfu i, hFv i⟩,
        hu.prodMk_nhds hv⟩

/-- The actual upper-slope epigraph is convex in the two canonical L2 variables. -/
theorem convex_lipschitzSlopeGraph (μ : Measure X) :
    Convex ℝ (lipschitzSlopeGraph μ) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨F, A, hF, huF, huG⟩ := hu
  obtain ⟨G, B, hG, hvF, hvG⟩ := hv
  have hLip := ((lipschitzWith_smul a).comp hF).add ((lipschitzWith_smul b).comp hG)
  refine ⟨fun x => a * F x + b * G x, _, hLip, ?_, ?_⟩
  · filter_upwards [huF, hvF, Lp.coeFn_add (a • u.1) (b • v.1),
      Lp.coeFn_smul a u.1, Lp.coeFn_smul b v.1] with x h1 h2 h3 h4 h5
    change a * F x + b * G x = (a • u.1 + b • v.1) x
    simp only [h3, Pi.add_apply, h4, h5, Pi.smul_apply, smul_eq_mul, h1, h2]
  · filter_upwards [huG, hvG, Lp.coeFn_add (a • u.2) (b • v.2),
      Lp.coeFn_smul a u.2, Lp.coeFn_smul b v.2] with x h1 h2 h3 h4 h5
    change (pointwiseLipschitz (fun x => a * F x + b * G x) x).toReal ≤
      (a • u.2 + b • v.2) x
    have hFinF : pointwiseLipschitz (fun x => a * F x) x ≠ ⊤ :=
      ne_of_lt (((((lipschitzWith_smul a).comp hF).pointwiseLipschitz_le x)).trans_lt
        ENNReal.coe_lt_top)
    have hFinG : pointwiseLipschitz (fun x => b * G x) x ≠ ⊤ :=
      ne_of_lt (((((lipschitzWith_smul b).comp hG).pointwiseLipschitz_le x)).trans_lt
        ENNReal.coe_lt_top)
    have hs := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFinF, hFinG⟩)
      (pointwiseLipschitz_add_le (fun x => a * F x) (fun x => b * G x) x)
    rw [ENNReal.toReal_add hFinF hFinG, pointwiseLipschitz_const_mul,
      pointwiseLipschitz_const_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg a), ENNReal.toReal_ofReal (abs_nonneg b),
      abs_of_nonneg ha, abs_of_nonneg hb] at hs
    simp only [h3, Pi.add_apply, h4, h5, Pi.smul_apply, smul_eq_mul]
    exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left h1 ha)
      (mul_le_mul_of_nonneg_left h2 hb))

/-- Relaxed slopes of a fixed function form a closed convex set. -/
theorem isClosed_convex_relaxedSlopes (μ : Measure X) (f : Lp ℝ 2 μ) :
    IsClosed {g | IsRelaxedSlope μ f g} ∧ Convex ℝ {g | IsRelaxedSlope μ f g} := by
  constructor
  · exact isClosed_closure.preimage (continuous_const.prodMk continuous_id)
  · intro g hg h hh a b ha hb hab
    have hc := (convex_lipschitzSlopeGraph μ).closure hg hh ha hb hab
    change (f, a • g + b • h) ∈ closure (lipschitzSlopeGraph μ)
    simpa only [Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab, one_smul] using hc

/-- Every relaxed slope is nonnegative almost everywhere. -/
theorem IsRelaxedSlope.ae_nonneg {μ : Measure X} {f g : Lp ℝ 2 μ}
    (h : IsRelaxedSlope μ f g) : ∀ᵐ x ∂μ, 0 ≤ g x := by
  obtain ⟨u, v, F, A, hF, hfu, hFv, hu, hv⟩ :=
    (isRelaxedSlope_iff_exists_sequence μ f g).mp h
  obtain ⟨s, _, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hpos (i : ℕ) : ∀ᵐ x ∂μ, 0 ≤ v i x :=
    (hFv i).mono fun x hx => ENNReal.toReal_nonneg.trans hx
  filter_upwards [ae_all_iff.mpr hpos, hs] with x hx ht
  exact ge_of_tendsto ht (Eventually.of_forall fun i => hx (s i))

/-- Increasing a relaxed slope almost everywhere preserves relaxation. This
also identifies the strong majorant formulation with the version allowing a
strong limiting majorant below the proposed slope. -/
theorem IsRelaxedSlope.mono {μ : Measure X} {f g h : Lp ℝ 2 μ}
    (hfg : IsRelaxedSlope μ f g) (hgh : ∀ᵐ x ∂μ, g x ≤ h x) :
    IsRelaxedSlope μ f h := by
  obtain ⟨u, v, F, A, hF, hfu, hFv, hu, hv⟩ :=
    (isRelaxedSlope_iff_exists_sequence μ f g).mp hfg
  apply (isRelaxedSlope_iff_exists_sequence μ f h).mpr
  refine ⟨u, fun i => v i + (h - g), F, A, hF, hfu, ?_, hu, ?_⟩
  · intro i
    filter_upwards [hFv i, hgh, Lp.coeFn_add (v i) (h - g), Lp.coeFn_sub h g]
      with x h1 h2 h3 h4
    simp only [h3, Pi.add_apply, h4, Pi.sub_apply]
    linarith
  · convert hv.add_const (h - g) using 1
    abel_nf

/-- The strong graph formulation agrees with allowing the strong limiting
majorant to lie below the proposed relaxed slope. -/
theorem isRelaxedSlope_iff_exists_le (μ : Measure X) (f g : Lp ℝ 2 μ) :
    IsRelaxedSlope μ f g ↔ ∃ h, IsRelaxedSlope μ f h ∧ ∀ᵐ x ∂μ, h x ≤ g x := by
  constructor
  · intro h
    exact ⟨g, h, Eventually.of_forall fun _ => le_rfl⟩
  · rintro ⟨h, hh, hle⟩
    exact hh.mono hle

/-- Every nonempty relaxed-slope fiber has a unique L2 norm minimizer. -/
theorem existsUnique_minimal_relaxedSlope (μ : Measure X) (f : Lp ℝ 2 μ)
    (hne : ∃ g, IsRelaxedSlope μ f g) :
    ∃! g, IsRelaxedSlope μ f g ∧ ∀ h, IsRelaxedSlope μ f h → ‖g‖ ≤ ‖h‖ := by
  let K := {g | IsRelaxedSlope μ f g}
  obtain ⟨hclosed, hconvex⟩ := isClosed_convex_relaxedSlopes μ f
  obtain ⟨g, hg, hgmin⟩ := exists_norm_eq_iInf_of_complete_convex
    hne hclosed.isComplete hconvex (0 : Lp ℝ 2 μ)
  have hgineq (h : Lp ℝ 2 μ) (hh : IsRelaxedSlope μ f h) : ‖g‖ ≤ ‖h‖ := by
    have hh' := ciInf_le (f := fun w : K => ‖(0 : Lp ℝ 2 μ) - w‖)
      ⟨0, Set.forall_mem_range.mpr fun w => norm_nonneg _⟩ (⟨h, hh⟩ : K)
    simpa only [zero_sub, norm_neg] using hgmin.le.trans hh'
  refine ⟨g, ⟨hg, hgineq⟩, ?_⟩
  rintro h ⟨hh, hhmin⟩
  have heqnorm := le_antisymm (hhmin g hg) (hgineq h hh)
  have hhminEq : ‖(0 : Lp ℝ 2 μ) - h‖ = ‖(0 : Lp ℝ 2 μ) - g‖ := by
    simpa only [zero_sub, norm_neg] using heqnorm
  have hhmin' := hhminEq.trans hgmin
  have hgtest := (norm_eq_iInf_iff_real_inner_le_zero hconvex hg).mp hgmin h hh
  have hhtest := (norm_eq_iInf_iff_real_inner_le_zero hconvex hh).mp hhmin' g hg
  simp only [zero_sub, inner_neg_left, inner_sub_right,
    real_inner_self_eq_norm_sq] at hgtest hhtest
  have hs := norm_sub_sq_real h g
  have hc : inner ℝ g h = inner ℝ h g := real_inner_comm _ _
  rw [hc] at hgtest
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [sq_nonneg ‖h - g‖, norm_nonneg (h - g)]

/-- A Lipschitz L2 function and any L2 upper bound of its actual slope already
belong to the relaxed graph. -/
theorem isRelaxedSlope_of_lipschitz {μ : Measure X} {F : X → ℝ} {A : ℝ≥0}
    (hF : LipschitzWith A F) (hmem : MemLp F 2 μ) (g : Lp ℝ 2 μ)
    (hg : ∀ᵐ x ∂μ, (pointwiseLipschitz F x).toReal ≤ g x) :
    IsRelaxedSlope μ (hmem.toLp F) g :=
  subset_closure ⟨F, A, hF, hmem.coeFn_toLp.symm, hg⟩

/-- On a finite Borel metric measure space, the actual upper slope of a
Lipschitz map has its canonical L2 representative. -/
theorem _root_.LipschitzWith.memLp_pointwiseLipschitz_toReal
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : X → ℝ} {A : ℝ≥0} (hF : LipschitzWith A F) :
    MemLp (fun x => (pointwiseLipschitz F x).toReal) 2 μ := by
  apply MemLp.of_bound hF.measurable_pointwiseLipschitz_toReal.aestronglyMeasurable A
  filter_upwards with x
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact hF.pointwiseLipschitz_toReal_le x

/-- Lipschitz L2 functions on a finite metric measure space have an actual
unique minimal relaxed slope; its norm is at most that of the upper slope. -/
theorem existsUnique_minimal_relaxedSlope_of_lipschitz
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : X → ℝ} {A : ℝ≥0} (hF : LipschitzWith A F) (hmem : MemLp F 2 μ) :
    ∃! g : Lp ℝ 2 μ, IsRelaxedSlope μ (hmem.toLp F) g ∧
      ∀ h, IsRelaxedSlope μ (hmem.toLp F) h → ‖g‖ ≤ ‖h‖ := by
  let hσ := hF.memLp_pointwiseLipschitz_toReal (μ := μ)
  let σ := hσ.toLp (fun x => (pointwiseLipschitz F x).toReal)
  apply existsUnique_minimal_relaxedSlope
  refine ⟨σ, isRelaxedSlope_of_lipschitz hF hmem σ ?_⟩
  exact hσ.coeFn_toLp.symm.le

end MeasureTheory
