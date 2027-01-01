/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalRow
import Mathlib.MeasureTheory.Function.LpOrder

/-! # Changes of completed heat pole in the physical source space -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {U : Type*} [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]

/-- Both estimates hold for the same pair of physical classes. The first
uses the full integral of the absolute difference. -/
def nativeRowDifferenceContract (μ : Measure U) [IsFiniteMeasure μ] : Prop :=
  ∀ k l : Lp ℝ 2 μ, ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    (∀ f : U →ᵇ ℝ,
      let u := (∫ x, k x * f x ∂μ) - ∫ x, l x * f x ∂μ
      |u| ≤ A * ‖f‖ ∧ |u| ≤ B * ‖BoundedContinuousFunction.toLp 2 μ ℝ f‖) →
    (∫ x, |k x - l x| ∂μ) ≤ A ∧ ‖k - l‖ ≤ B

open private testMap test_inner test_dense from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalRow

variable {μ : Measure U} [IsFiniteMeasure μ]

private def clipHeat (v : Lp ℝ 2 μ) :=
  (v ⊔ testMap μ (-1)) ⊓ testMap μ 1

private lemma clip_value (v : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, clipHeat v x = min (max (v x) (-1)) 1 := by
  filter_upwards [Lp.coeFn_inf (v ⊔ testMap μ (-1)) (testMap μ 1),
    Lp.coeFn_sup v (testMap μ (-1)), BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (1 : U →ᵇ ℝ),
    BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (-1 : U →ᵇ ℝ)] with x hi hs ho hn
  change testMap μ 1 x = 1 at ho
  change testMap μ (-1) x = -1 at hn
  unfold clipHeat
  rw [hi, Pi.inf_apply, hs, Pi.sup_apply, ho, hn]

private lemma clip_test (f : U →ᵇ ℝ) :
    ∃ g : U →ᵇ ℝ, ‖g‖ ≤ 1 ∧ clipHeat (testMap μ f) = testMap μ g := by
  let g := (f ⊔ (-1)) ⊓ 1
  refine ⟨g, (BoundedContinuousFunction.norm_le zero_le_one).mpr ?_, ?_⟩
  · intro x
    change |min (max (f x) (-1)) 1| ≤ 1
    exact abs_le.mpr ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩
  apply Lp.ext
  filter_upwards [clip_value (testMap μ f), BoundedContinuousFunction.coeFn_toLp 2 μ ℝ f,
    BoundedContinuousFunction.coeFn_toLp 2 μ ℝ g] with x hx hf hg
  change testMap μ f x = f x at hf
  exact hx.trans (by rw [hf]; exact hg.symm)

private lemma sign_pair (k l : Lp ℝ 2 μ) :
    ∃ v : Lp ℝ 2 μ, ⟪k - l, clipHeat v⟫_ℝ = ∫ x, |k x - l x| ∂μ := by
  let f (x : U) : ℝ := if l x ≤ k x then 1 else -1
  have hm : Measurable f :=
    Measurable.ite (measurableSet_le (Lp.stronglyMeasurable l).measurable
      (Lp.stronglyMeasurable k).measurable) measurable_const measurable_const
  have hf : MemLp f 2 μ := MemLp.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun x => by unfold f; split <;> simp)
  refine ⟨hf.toLp f, ?_⟩
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [clip_value (hf.toLp f), hf.coeFn_toLp, Lp.coeFn_sub k l] with x hc hx hs
  rw [Real.inner_apply, hs, Pi.sub_apply, hc, hx]
  unfold f
  split
  next h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; norm_num
  next h => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; norm_num

variable [NormalSpace U]

/-- Dualize on the physical space. The sign test is obtained by clipping
before passing to the limit, and the Hilbert test may be zero. -/
theorem native_row_difference (μ : Measure U) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    nativeRowDifferenceContract μ := by
  intro k l A B ha hb h
  have ht (f : U →ᵇ ℝ) : |⟪k - l, testMap μ f⟫_ℝ| ≤ A * ‖f‖ ∧
      |⟪k - l, testMap μ f⟫_ℝ| ≤ B * ‖testMap μ f‖ := by
    rw [inner_sub_left, test_inner, test_inner]
    exact h f
  constructor
  · obtain ⟨v, hv⟩ := sign_pair k l
    rw [← hv]
    have hc : Continuous (clipHeat (μ := μ)) :=
      (continuous_id.sup continuous_const).inf continuous_const
    refine (test_dense μ).induction_on v
      (p := fun w => ⟪k - l, clipHeat w⟫_ℝ ≤ A)
      (isClosed_le (continuous_const.inner hc) continuous_const) ?_
    intro f
    obtain ⟨g, hg, he⟩ := clip_test (μ := μ) f
    rw [he]
    exact (le_abs_self _).trans ((ht g).1.trans (mul_le_of_le_one_right ha hg))
  have hh : ∀ v : Lp ℝ 2 μ, |⟪k - l, v⟫_ℝ| ≤ B * ‖v‖ := by
    intro v
    exact (test_dense μ).induction_on v (isClosed_le
      (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm))
      (fun f => (ht f).2)
  have he := hh (k - l)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at he
  rcases (norm_nonneg (k - l)).eq_or_lt with hz | hp
  · exact hz.symm.trans_le hb
  exact le_of_mul_le_mul_right he hp

end DifferentialGeometry.PDE.RicciFlow
end
