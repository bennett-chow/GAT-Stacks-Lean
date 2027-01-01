/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeReverseFunctional

/-! # Strong variation of the generator on each fixed slice -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The difference quotients use the actual spatial functions. An L²
majorant on the one fixed interval suffices for their strong convergence. -/
def nativeGeneratorVariationContract : Prop :=
  ∀ (t c : ℝ), t < c → ∀ (f w : ℝ → X → ℝ) (A : X → ℝ),
    MemLp A 2 μ → MemLp (f t) 2 μ → AEStronglyMeasurable (w t) μ →
    (∀ r ∈ Icc t c, AEStronglyMeasurable (f r) μ ∧
      ∀ x, HasDerivWithinAt (fun y => f y x) (w r x) (Icc t c) r ∧ |w r x| ≤ A x) →
    ∃ (D : ℝ → Lp ℝ 2 μ) (W : Lp ℝ 2 μ),
      (∀ r ∈ Icc t c, (D r : X → ℝ) =ᵐ[μ] f r) ∧ (W : X → ℝ) =ᵐ[μ] w t ∧
      ContinuousOn D (Icc t c) ∧
      Tendsto (fun r => (r - t)⁻¹ • (D r - D t)) (𝓝[>] t) (𝓝 W) ∧
      ∀ r ∈ Icc t c, ‖D r - D t‖ ≤ Real.sqrt (∫ x, A x ^ 2 ∂μ) * (r - t)

open private path_distance from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatReferenceLimit

private lemma strong_limit {l : Filter ℝ} [l.IsCountablyGenerated]
    {u : ℝ → Lp ℝ 2 μ} {v : Lp ℝ 2 μ} {f : ℝ → X → ℝ} {g B : X → ℝ}
    (hb : MemLp B 2 μ) (hv : (v : X → ℝ) =ᵐ[μ] g)
    (hu : ∀ᶠ r in l, (u r : X → ℝ) =ᵐ[μ] f r ∧ ∀ x, |f r x - g x| ≤ B x)
    (hl : ∀ x, Tendsto (fun r => f r x) l (𝓝 (g x))) :
    Tendsto u l (𝓝 v) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hi : Tendsto (fun r => ∫ x, (f r x - g x) ^ 2 ∂μ) l (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => B x ^ 2)
      ?_ ?_ ((memLp_two_iff_integrable_sq hb.aestronglyMeasurable).1 hb)
      (ae_of_all _ fun x => ?_)
    · filter_upwards [hu] with r hr
      have hm := ((Lp.memLp (u r)).ae_eq hr.1).aestronglyMeasurable.sub
        ((Lp.memLp v).ae_eq hv).aestronglyMeasurable
      simp only [sq]
      exact hm.mul hm
    · filter_upwards [hu] with r hr
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr ((hr.2 x).trans (le_abs_self _))
    simpa only [sub_self, zero_pow (by decide : 2 ≠ 0)] using ((hl x).sub_const (g x)).pow 2
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hi
  rw [Real.sqrt_zero] at hs
  apply hs.congr'
  filter_upwards [hu] with r hr
  change Real.sqrt (∫ x, (f r x - g x) ^ 2 ∂μ) = _
  rw [← path_distance hr.1 hv, Real.sqrt_sq dist_nonneg]

/-- Pointwise frozen-generator differentiation implies strong right
differentiation. No common choice of exceptional sets for L² coercions is needed. -/
theorem native_generator_variation : nativeGeneratorVariationContract μ := by
  classical
  intro t c htc f w A ha hf hw hd
  have ht : t ∈ Icc t c := ⟨le_rfl, htc.le⟩
  have hb (r : ℝ) (hr : r ∈ Icc t c) (x : X) :
      |f r x - f t x| ≤ A x * (r - t) := by
    rw [← Real.norm_eq_abs]
    exact norm_image_sub_le_of_norm_deriv_le_segment' (fun y hy => ((hd y hy).2 x).1)
      (fun y hy => by rw [Real.norm_eq_abs]; exact ((hd y (Ico_subset_Icc_self hy)).2 x).2)
      r hr
  have hfr (r : ℝ) (hr : r ∈ Icc t c) : MemLp (f r) 2 μ := by
    have hm : MemLp (f r - f t) 2 μ :=
      (ha.mul_const (r - t)).mono' ((hd r hr).1.sub hf.aestronglyMeasurable)
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb r hr x)
    simpa only [sub_add_cancel] using hm.add hf
  have hwr : MemLp (w t) 2 μ :=
    ha.mono' hw (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact ((hd t ht).2 x).2)
  choose! D hD using fun r hr =>
    (show ∃ d : Lp ℝ 2 μ, (d : X → ℝ) =ᵐ[μ] f r from
      ⟨(hfr r hr).toLp _, (hfr r hr).coeFn_toLp⟩)
  refine ⟨D, hwr.toLp _, hD, hwr.coeFn_toLp, ?_, ?_, ?_⟩
  · intro y hy
    have hb' (r : ℝ) (hr : r ∈ Icc t c) (x : X) :
        |f r x - f t x| ≤ A x * (c - t) :=
      (hb r hr x).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 t)
        ((abs_nonneg _).trans ((hd t ht).2 x).2))
    have hm := ha.mul_const (c - t)
    refine strong_limit μ (f := f) (hm.add hm) (hD y hy) ?_
      (fun x => ((hd y hy).2 x).1.continuousWithinAt)
    filter_upwards [self_mem_nhdsWithin] with r hr
    refine ⟨hD r hr, fun x => ?_⟩
    rw [← sub_sub_sub_cancel_right (f r x) (f y x) (f t x)]
    exact (abs_sub _ _).trans (add_le_add (hb' r hr x) (hb' y hy x))
  · let Q := fun r x => (r - t)⁻¹ * (f r x - f t x)
    refine strong_limit μ (f := Q) (ha.add ha) hwr.coeFn_toLp ?_ ?_
    · filter_upwards [Ioc_mem_nhdsGT htc] with r hr
      have hr' := Ioc_subset_Icc_self hr
      refine ⟨?_, fun x => (abs_sub _ _).trans (add_le_add ?_ ((hd t ht).2 x).2)⟩
      · filter_upwards [Lp.coeFn_smul (r - t)⁻¹ (D r - D t), Lp.coeFn_sub (D r) (D t),
          hD r hr', hD t ht] with x hs hd' hx hy
        rw [hs, Pi.smul_apply, hd', Pi.sub_apply, hx, hy]
        rfl
      have hp : 0 < r - t := sub_pos.mpr hr.1
      unfold Q
      rw [abs_mul, abs_inv, abs_of_pos hp, inv_mul_le_iff₀ hp, mul_comm]
      exact hb r hr' x
    intro x
    have hs : HasDerivWithinAt (fun y => f y x) (w t x) (Ioi t) t :=
      ((hd t ht).2 x).1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT htc)
    simpa only [slope_fun_def, vsub_eq_sub, smul_eq_mul, Q] using
      (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t from lt_irrefl t)).mp hs
  intro r hr
  have hn : ‖ha.toLp A‖ = Real.sqrt (∫ x, A x ^ 2 ∂μ) := by
    have hz : ((0 : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] fun _ => 0 := Lp.coeFn_zero _ _ _
    simpa only [dist_zero_right, sub_zero, Real.sqrt_sq (norm_nonneg _)] using
      (congrArg Real.sqrt (path_distance ha.coeFn_toLp hz))
  rw [← hn, mul_comm, ← abs_of_nonneg (sub_nonneg.mpr hr.1), ← Real.norm_eq_abs,
    ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (D r) (D t), Lp.coeFn_smul (r - t) (ha.toLp A),
    hD r hr, hD t ht, ha.coeFn_toLp] with x hx hs hx' hy hax
  rw [hx, hs, Pi.sub_apply, Pi.smul_apply, hx', hy, hax, smul_eq_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_comm]
  exact (hb r hr x).trans (le_abs_self _)

end DifferentialGeometry.PDE.RicciFlow
end
