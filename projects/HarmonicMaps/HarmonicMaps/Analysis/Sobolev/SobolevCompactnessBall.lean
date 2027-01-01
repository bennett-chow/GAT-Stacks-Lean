/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.SobolevCompactness
import HarmonicMaps.MeasureTheory.Affine
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Sobolev compactness on arbitrary Euclidean balls

Affine change of variables extends the actual H¹ compactness theorem from the
unit ball to every positive-radius ball. Strong L² convergence, almost-everywhere
convergence, and closed target constraints are transported with the measures.
-/
open MeasureTheory Filter Set
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)
variable {us : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- H¹ bounds on any positive-radius ball give strong L² and a.e. subsequence
convergence to a map in the same prescribed closed target. -/
theorem exists_subsequence_tendstoL2_ball
    (b : E) {r : ℝ} (hr : 0 < r)
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) (Metric.ball b r))
    {A Λ : ℝ} (hA : ∀ i, (∫ x in Metric.ball b r, ‖us i x‖ ^ 2) ≤ A)
    (hΛ : ∀ i, (∫ x in Metric.ball b r, weakEnergyDensity (hus i) x) ≤ Λ)
    {K : Set T} (hK : IsClosed K)
    (himage : ∀ i, ∀ᵐ x ∂volume.restrict (Metric.ball b r), us i x ∈ K) :
    ∃ (s : ℕ → ℕ) (v : E → T), StrictMono s ∧
      MemLp v 2 (volume.restrict (Metric.ball b r)) ∧
      Tendsto (fun i => eLpNorm (fun x => us (s i) x - v x) 2
        (volume.restrict (Metric.ball b r))) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball b r),
        Tendsto (fun i => us (s i) x) atTop (𝓝 (v x))) ∧
      ∀ᵐ x ∂volume.restrict (Metric.ball b r), v x ∈ K := by
  let S : E → E := fun x => b + r • x
  let Tinv : E → E := fun x => -(r⁻¹ • b) + r⁻¹ • x
  have hST (x : E) : S (Tinv x) = x := by
    simp only [S, Tinv, smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  have hpre : S ⁻¹' Metric.ball b r = Metric.ball (0 : E) 1 := by
    simpa only [smul_zero, add_zero, mul_one] using
      Metric.preimage_add_smul_ball b (0 : E) hr 1
  have hpreT : Tinv ⁻¹' Metric.ball (0 : E) 1 = Metric.ball b r := by
    rw [← hpre]
    ext x
    simp only [mem_preimage, hST]
  let hs (i : ℕ) (a : Fin n) :
      MemW1pWitness 2 (fun x => us i (S x) a) (Metric.ball (0 : E) 1) :=
    MemW1pWitness.restrict Metric.isOpen_ball (by rw [hpre])
      ((hus i a).compAddSmul b hr.ne')
  let J : ℝ := |(r ^ d)⁻¹|
  have hchange (f : E → ℝ) :
      (∫ x in Metric.ball (0 : E) 1, f (S x)) = J * ∫ x in Metric.ball b r, f x := by
    rw [← hpre]
    exact (integral_comp_add_smul volume f b hr.ne' (Metric.ball b r)).trans
      (by simp only [finrank_euclideanSpace_fin, smul_eq_mul, J])
  have hAs (i : ℕ) : (∫ x in Metric.ball (0 : E) 1, ‖us i (S x)‖ ^ 2) ≤ J * A := by
    rw [hchange (fun x => ‖us i x‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (hA i) (abs_nonneg _)
  have hEs (i : ℕ) : (∫ x in Metric.ball (0 : E) 1, weakEnergyDensity (hs i) x) ≤
      r ^ 2 * J * Λ := by
    have he (x : E) : weakEnergyDensity (hs i) x =
        r ^ 2 * weakEnergyDensity (hus i) (S x) :=
      weakEnergyDensity_compAddSmul (hus i) b hr.ne' x
    simp only [he, integral_const_mul]
    rw [hchange (weakEnergyDensity (hus i)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hΛ i) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hKs (i : ℕ) : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : E) 1), us i (S x) ∈ K := by
    rw [← hpre]
    exact (quasiMeasurePreserving_add_smul_restrict volume b hr.ne' (Metric.ball b r)).ae
      (himage i)
  obtain ⟨s, w, _, hsmono, hwm, hwlim, hwae, hwK, _⟩ :=
    exists_subsequence_weakH1_unitBall hs hAs hEs hK hKs
  let v : E → T := fun x => w (Tinv x)
  have hvm : MemLp v 2 (volume.restrict (Metric.ball b r)) := by
    rw [← hpreT]
    exact hwm.comp_add_smul (-(r⁻¹ • b)) (inv_ne_zero hr.ne')
  have hT : Measure.QuasiMeasurePreserving Tinv (volume.restrict (Metric.ball b r))
      (volume.restrict (Metric.ball (0 : E) 1)) := by
    rw [← hpreT]
    exact quasiMeasurePreserving_add_smul_restrict volume (-(r⁻¹ • b))
      (inv_ne_zero hr.ne') (Metric.ball (0 : E) 1)
  refine ⟨s, v, hsmono, hvm, ?_, ?_, hT.ae hwK⟩
  · let C : ℝ≥0∞ := ENNReal.ofReal |((r⁻¹) ^ d)⁻¹| ^ (1 / (2 : ℝ≥0∞)).toReal
    have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      ENNReal.ofReal_ne_top
    have hh := ENNReal.Tendsto.const_mul hwlim (Or.inr hC)
    have heq (i : ℕ) :
        eLpNorm (fun x => us (s i) x - v x) 2 (volume.restrict (Metric.ball b r)) =
          C * eLpNorm (fun x => us (s i) (S x) - w x) 2
            (volume.restrict (Metric.ball (0 : E) 1)) := by
      have hm : MemLp (fun x => us (s i) (S x)) 2
          (volume.restrict (Metric.ball (0 : E) 1)) :=
        MemLp.of_eval_piLp (fun a => (hs (s i) a).memLp)
      have he := eLpNorm_comp_add_smul volume (p := 2) (hm.sub hwm).aestronglyMeasurable
        (-(r⁻¹ • b)) (inv_ne_zero hr.ne')
      change eLpNorm (fun x => us (s i) (S (Tinv x)) - w (Tinv x)) 2
        (volume.restrict (Tinv ⁻¹' Metric.ball (0 : E) 1)) = _ at he
      simpa only [hpreT, hST, finrank_euclideanSpace_fin, C, v] using! he
    simpa only [← heq, mul_zero] using! hh
  · filter_upwards [hT.ae hwae] with x hx
    simpa only [hST] using hx

/-- Joint compactness on an arbitrary ball, with a genuine Sobolev limit and
the full nonnegative energy defect. -/
theorem exists_subsequence_energy_defect_ball
    (b : E) {r : ℝ} (hr : 0 < r)
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) (Metric.ball b r))
    {A Λ : ℝ} (hA : ∀ i, (∫ x in Metric.ball b r, ‖us i x‖ ^ 2) ≤ A)
    (hΛ : ∀ i, (∫ x in Metric.ball b r, weakEnergyDensity (hus i) x) ≤ Λ)
    {K : Set T} (hK : IsClosed K)
    (himage : ∀ i, ∀ᵐ x ∂volume.restrict (Metric.ball b r), us i x ∈ K) :
    ∃ (s : ℕ → ℕ) (v : E → T)
      (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) (Metric.ball b r)) (μ ν : FiniteMeasure E),
      StrictMono s ∧ MemLp v 2 (volume.restrict (Metric.ball b r)) ∧
      Tendsto (fun i => eLpNorm (fun x => us (s i) x - v x) 2
        (volume.restrict (Metric.ball b r))) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball b r),
        Tendsto (fun i => us (s i) x) atTop (𝓝 (v x))) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball b r), v x ∈ K) ∧
      (∀ a (F : Lp E 2 (volume.restrict (Metric.ball b r)) →L[ℝ] ℝ),
        Tendsto (fun i => F (gradLpOfWitness (hus (s i) a))) atTop
          (𝓝 (F (gradLpOfWitness (hv a))))) ∧
      Tendsto (fun i => weakEnergyMeasure (hus (s i))) atTop (𝓝 μ) ∧
      μ = weakEnergyMeasure hv + ν ∧ (μ : Measure E).real univ ≤ Λ ∧
      μ (Metric.closedBall b r)ᶜ = 0 := by
  obtain ⟨s, v, hs, hvm, hlim, hae, hvK⟩ :=
    exists_subsequence_tendstoL2_ball b hr hus hA hΛ hK himage
  obtain ⟨t, hv, ht, hw⟩ := exists_subsequence_weakGradients_of_tendstoL2
    (fun i => hus (s i)) hvm (fun i => hΛ (s i)) hlim
  obtain ⟨μ, hμΛ, hμsupp, q, hq, hμ⟩ := exists_subsequence_tendsto_weakEnergyMeasure
    (fun i => hus (s (t i))) Metric.isBounded_ball (fun i => hΛ (s (t i)))
  have hw' (a : Fin n) (F : Lp E 2 (volume.restrict (Metric.ball b r)) →L[ℝ] ℝ) :
      Tendsto (fun i => F (gradLpOfWitness (hus ((s ∘ t ∘ q) i) a))) atTop
        (𝓝 (F (gradLpOfWitness (hv a)))) := (hw a F).comp hq.tendsto_atTop
  obtain ⟨ν, hν⟩ := exists_energy_defect_measure (fun i => hus ((s ∘ t ∘ q) i)) hv hw' hμ
  refine ⟨s ∘ t ∘ q, v, hv, μ, ν, hs.comp (ht.comp hq), hvm,
    (hlim.comp ht.tendsto_atTop).comp hq.tendsto_atTop, ?_, hvK, hw', hμ, hν, hμΛ, ?_⟩
  · filter_upwards [hae] with x hx
    exact (hx.comp ht.tendsto_atTop).comp hq.tendsto_atTop
  · simpa only [closure_ball b hr.ne'] using hμsupp
end DeGiorgi

end

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
noncomputable section

private theorem norm_bounded_of_weak_limit_hilbert {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (z : ℕ → Y) (v : Y)
    (h : ∀ F : Y →L[ℝ] ℝ, Tendsto (fun i => F (z i)) atTop (𝓝 (F v))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖z i‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun i => innerSL ℝ (z i)) fun w => by
    have ht : Tendsto (fun i => inner ℝ (z i) w) atTop (𝓝 (inner ℝ v w)) := by
      simpa only [innerSL_apply_apply, real_inner_comm] using h (innerSL ℝ w)
    simpa only [innerSL_apply_apply, forall_mem_range] using
      (isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ ht))
  have hb (i : ℕ) : ‖z i‖ ≤ C := by
    simpa only [innerSL_apply_norm] using hC i
  exact ⟨C, (norm_nonneg (z 0)).trans (hb 0), hb⟩

private theorem integral_norm_sq_eq_norm_toLp_sq
    {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {f : X → Y} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [hx, real_inner_self_eq_norm_sq]

namespace DeGiorgi
variable {d n : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- An already specified weak H¹ limit on a ball remains in the same closed
target almost everywhere. In particular, a nonconvex target is permitted. -/
theorem ae_mem_closed_of_weakH1_limit_ball
    {us : ℕ → E → T} {v : E → T} (b : E) {r : ℝ} (hr : 0 < r)
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) (ball b r))
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) (ball b r))
    (hvalue : ∀ F : Lp T 2 (volume.restrict (ball b r)) →L[ℝ] ℝ,
      Tendsto (fun i => F ((MemLp.of_eval_piLp (fun a => (hus i a).memLp)).toLp
        (us i))) atTop (𝓝 (F ((MemLp.of_eval_piLp (fun a => (hv a).memLp)).toLp v))))
    (hgrad : ∀ a (F : Lp E 2 (volume.restrict (ball b r)) →L[ℝ] ℝ),
      Tendsto (fun i => F (gradLpOfWitness (hus i a))) atTop
        (𝓝 (F (gradLpOfWitness (hv a)))))
    {K : Set T} (hK : IsClosed K)
    (himage : ∀ i, ∀ᵐ x ∂volume.restrict (ball b r), us i x ∈ K) :
    ∀ᵐ x ∂volume.restrict (ball b r), v x ∈ K := by
  classical
  let hm (i : ℕ) := MemLp.of_eval_piLp (fun a => (hus i a).memLp)
  let hvm := MemLp.of_eval_piLp (fun a => (hv a).memLp)
  obtain ⟨C, hC, hbound⟩ := norm_bounded_of_weak_limit_hilbert
    (fun i => (hm i).toLp (us i)) (hvm.toLp v) hvalue
  have hbounds (a : Fin n) := norm_bounded_of_weak_limit_hilbert
    (fun i => gradLpOfWitness (hus i a)) (gradLpOfWitness (hv a)) (hgrad a)
  choose D hD hDbound using hbounds
  have hA (i : ℕ) : (∫ x in ball b r, ‖us i x‖ ^ 2) ≤ C ^ 2 := by
    rw [integral_norm_sq_eq_norm_toLp_sq (hm i)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound i) 2
  have henergy (i : ℕ) : (∫ x in ball b r, weakEnergyDensity (hus i) x) ≤
      ∑ a, D a ^ 2 := by
    simp only [weakEnergyDensity_eq_sum_norm_weakGrad]
    rw [integral_finsetSum _ (fun a _ => (hus i a).weakGrad_memLp.norm.integrable_sq)]
    apply Finset.sum_le_sum
    intro a _
    rw [integral_norm_sq_eq_norm_toLp_sq (hus i a).weakGrad_memLp]
    exact pow_le_pow_left₀ (norm_nonneg _) (hDbound a i) 2
  obtain ⟨s, w, hs, hwm, hstrong, _hae, hwK⟩ :=
    exists_subsequence_tendstoL2_ball b hr hus hA henergy hK himage
  have hstrongLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := atTop)
    (fun i => us (s i)) (fun i => hm (s i)) w hwm).mpr hstrong
  have heq : hvm.toLp v = hwm.toLp w := by
    apply ext_inner_right ℝ
    intro z
    have hweak := (hvalue (innerSL ℝ z)).comp hs.tendsto_atTop
    have hstr := ((innerSL ℝ z).continuous.tendsto _).comp hstrongLp
    have hsame := tendsto_nhds_unique hweak hstr
    simpa only [innerSL_apply_apply, real_inner_comm] using hsame
  have hae : v =ᵐ[volume.restrict (ball b r)] w := by
    have hh := Lp.ext_iff.mp heq
    exact hvm.coeFn_toLp.symm.trans (hh.trans hwm.coeFn_toLp)
  filter_upwards [hae, hwK] with x hx hxK
  exact hx.symm ▸ hxK

end DeGiorgi
end
