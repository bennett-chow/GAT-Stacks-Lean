/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRetainedHeatMass
import RicciFlow.Geometry.Flow.RicciFlow.NativeSmoothRowTesting

/-! # A uniform lower bound from a fixed intermediate row -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {U : Type*} [MeasurableSpace U]

/-- At one fixed gap the poles range over a compact space. Only
almost everywhere positivity and integral continuity of the densities
are required. The mass parameter may be zero. -/
def nativeUniformRowLowerContract (μ : Measure U) : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompactSpace X] (k : X → Lp ℝ 2 μ),
    (∀ z, ∀ᵐ x ∂μ, 0 < k z x) →
    ∀ L : ℝ, 0 ≤ L →
    (∀ z w, (∫ x, |k z x - k w x| ∂μ) ≤ L * dist z w) →
    ∀ C D : ℝ, 0 < C → 0 < D →
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℝ, 0 ≤ m → ∀ h : U → ℝ, Integrable h μ →
      (∀ x, h x ∈ Icc 0 (C * m)) → m ≤ D * (∫ x, h x ∂μ) →
      ∀ z, ε * m ≤ ∫ x, h x ∂nativeRowMeasure μ (k z)

private def loss (n : ℕ) (v : ℝ) := max (1 - ((n : ℝ) + 1) * v) 0

private lemma loss_int {μ : Measure U} [IsFiniteMeasure μ] (n : ℕ) (f : Lp ℝ 2 μ) :
    Integrable (fun x => loss n (f x)) μ := by
  have hi : Integrable f μ := (Lp.memLp _).integrable (by norm_num)
  exact ((integrable_const (1 : ℝ)).sub (hi.const_mul ((n : ℝ) + 1))).sup (integrable_const 0)

private lemma loss_vanish {μ : Measure U} [IsFiniteMeasure μ] (f : Lp ℝ 2 μ)
    (hp : ∀ᵐ x ∂μ, 0 < f x) :
    Tendsto (fun n => ∫ x, loss n (f x) ∂μ) atTop (𝓝 0) := by
  suffices Tendsto (fun n => ∫ x, loss n (f x) ∂μ) atTop (𝓝 (∫ _ : U, (0 : ℝ) ∂μ)) by
    simpa using this
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (loss_int n f).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
  · filter_upwards [hp] with x hx
    unfold loss
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (by positivity)) zero_le_one
  filter_upwards [hp] with x hx
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / f x)
  filter_upwards [eventually_ge_atTop N] with n hn
  have ht : 1 / f x < (n : ℝ) + 1 :=
    hN.trans_le ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
  exact (max_eq_right (sub_nonpos.mpr ((div_lt_iff₀ hx).mp ht).le)).symm

private lemma loss_uniform {μ : Measure U} [IsFiniteMeasure μ]
    {X : Type*} [MetricSpace X] [CompactSpace X] (k : X → Lp ℝ 2 μ)
    (hp : ∀ z, ∀ᵐ x ∂μ, 0 < k z x) (L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ z w, (∫ x, |k z x - k w x| ∂μ) ≤ L * dist z w) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ z, (∫ x, loss n (k z x) ∂μ) ≤ δ := by
  let Y (n : ℕ) (z : X) := ∫ x, loss n (k z x) ∂μ
  have hi (z : X) : Integrable (k z) μ := (Lp.memLp _).integrable (by norm_num)
  have hc (n : ℕ) : Continuous (Y n) := by
    have hh : LipschitzWith (((n : ℝ) + 1) * L).toNNReal (Y n) := by
      refine LipschitzWith.of_dist_le_mul fun z w => ?_
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, mul_assoc]
      unfold Y
      rw [← integral_sub (loss_int n _) (loss_int n _), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono ((loss_int n (k z)).sub (loss_int n (k w))).norm
        (((hi z).sub (hi w)).abs.const_mul ((n : ℝ) + 1)) ?_).trans ?_
      · intro x
        simp only [Pi.sub_apply, Real.norm_eq_abs, loss]
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        rw [sub_sub_sub_cancel_left, abs_sub_comm, ← mul_sub, abs_mul,
          abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hd z w) (by positivity)
    exact hh.continuous
  let V (n : ℕ) := {z | Y n z < δ}
  have ho (n : ℕ) : IsOpen (V n) := isOpen_lt (hc n) continuous_const
  have hv : Monotone V := by
    intro i j hij z hz
    refine lt_of_le_of_lt (integral_mono_ae (loss_int j (k z)) (loss_int i (k z)) ?_) hz
    filter_upwards [hp z] with x hx
    exact max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr hij) _) hx.le) _) le_rfl
  have hcover : (univ : Set X) ⊆ ⋃ i, V i := by
    intro z _
    exact mem_iUnion.mpr (((loss_vanish (k z) (hp z)).eventually (gt_mem_nhds hδ)).exists)
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover V ho hcover hv.directed_le
  exact ⟨n, fun z => le_of_lt (hn (mem_univ z))⟩

/-- A fixed fraction of the mass survives multiplication by every row.
The small-density loss is chosen before the test or the pole. -/
theorem native_uniform_row_lower (μ : Measure U) [IsFiniteMeasure μ] :
    nativeUniformRowLowerContract μ := by
  intro X _ _ k hp L hL hd C D hC hD
  obtain ⟨n, hn⟩ := loss_uniform k hp L hL hd (1 / (2 * D * C)) (by positivity)
  let p := (n : ℝ) + 1
  have hp' : 0 < p := by unfold p; positivity
  refine ⟨(2 * D * p)⁻¹, by positivity, ?_⟩
  intro m hm h hi hb hr z
  have hk : Integrable (k z) μ := (Lp.memLp _).integrable (by norm_num)
  have hi' : Integrable (fun x => k z x * h x) μ := by
    refine (hk.mul_const (C * m)).mono'
      ((Lp.aestronglyMeasurable (k z)).mul hi.aestronglyMeasurable) ?_
    filter_upwards [hp z] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.le (hb x).1)]
    exact mul_le_mul_of_nonneg_left (hb x).2 hx.le
  have hg : (∫ x, h x ∂μ) ≤ p * (∫ x, k z x * h x ∂μ) +
      C * m * ∫ x, loss n (k z x) ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi'.const_mul p) ((loss_int n _).const_mul (C * m))]
    refine integral_mono hi ((hi'.const_mul p).add ((loss_int n _).const_mul (C * m))) ?_
    intro x
    change h x ≤ p * (k z x * h x) + C * m * max (1 - p * k z x) 0
    have h₁ := mul_le_mul_of_nonneg_right (le_max_left (1 - p * k z x) 0) (hb x).1
    have h₂ := mul_le_mul_of_nonneg_right (hb x).2 (le_max_right (1 - p * k z x) 0)
    linarith only [h₁, h₂]
  have ht : ∀ᵐ x ∂μ, ENNReal.ofReal (k z x) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (∫ x, h x ∂nativeRowMeasure μ (k z)) = ∫ x, k z x * h x ∂μ := by
    refine (integral_withDensity_eq_integral_toReal_smul₀
      (Lp.aestronglyMeasurable _).aemeasurable.ennreal_ofReal ht h).trans (integral_congr_ae ?_)
    filter_upwards [hp z] with x hx
    rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul]
  rw [he, inv_mul_le_iff₀ (by positivity)]
  have hsmall := mul_le_mul_of_nonneg_left (hn z) (show 0 ≤ D * (C * m) by positivity)
  rw [show D * (C * m) * (1 / (2 * D * C)) = m / 2 by field_simp] at hsmall
  linarith only [hr, mul_le_mul_of_nonneg_left hg hD.le, hsmall]

end DifferentialGeometry.PDE.RicciFlow
end
