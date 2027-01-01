/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeUniformRowLower

/-! # From continuous test domination to a pointwise row bound -/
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
variable {U : Type*} [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]

/-- Recover the estimate at every point of the given representative.
The measure is finite and gives positive mass to all nonempty opens. -/
def nativePointwiseRowLowerContract (μ : Measure U) : Prop :=
  ∀ (k : Lp ℝ 2 μ) (ρ : U → ℝ), Continuous ρ → ρ =ᵐ[μ] k → (∀ x, 0 < ρ x) →
    ∀ ε : ℝ, 0 < ε →
      (∀ f : U →ᵇ ℝ, (∀ x, 0 ≤ f x) →
        ε * (∫ x, f x ∂μ) ≤ ∫ x, f x ∂nativeRowMeasure μ k) →
      ∀ x, ε ≤ ρ x

open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

/-- Testing the positive part of the deficit proves the bound on the
original representative without choosing any new null-set versions. -/
theorem native_pointwise_row_lower (μ : Measure U) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    nativePointwiseRowLowerContract μ := by
  intro k ρ hc he hp ε hε ht
  have hmax : Continuous (fun x => max (ε - ρ x) 0) :=
    (continuous_const.sub hc).max continuous_const
  have hb (x : U) : ‖max (ε - ρ x) 0‖ ≤ ε := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (hp x).le) hε.le
  let f := BoundedContinuousFunction.ofNormedAddCommGroup _ hmax ε hb
  have hf (x : U) : 0 ≤ f x := le_max_right (ε - ρ x) 0
  have hi : Integrable f μ :=
    (integrable_const ε).mono' f.continuous.aestronglyMeasurable (ae_of_all _ hb)
  have hρ : Integrable ρ μ := ((Lp.memLp k).integrable (by norm_num)).congr he.symm
  have hj : Integrable (fun x => ρ x * f x) μ := by
    refine (hρ.mul_const ε).mono'
      (hc.aestronglyMeasurable.mul f.continuous.aestronglyMeasurable) (ae_of_all _ ?_)
    intro x
    rw [norm_mul, Real.norm_eq_abs (ρ x), abs_of_pos (hp x)]
    exact mul_le_mul_of_nonneg_left (hb x) (hp x).le
  let g := fun x => ε * f x - ρ x * f x
  have hgi : Integrable g μ := (hi.const_mul ε).sub hj
  have hge (x : U) : g x = (f x) ^ 2 := by
    unfold g
    rw [← sub_mul, sq]
    by_cases hv : ε - ρ x ≤ 0
    · have hzero : f x = 0 := max_eq_right hv
      rw [hzero, mul_zero, mul_zero]
    have hpos : f x = ε - ρ x := max_eq_left (le_of_not_ge hv)
    rw [hpos]
  have hgn : 0 ≤ᵐ[μ] g := ae_of_all _ fun x => (sq_nonneg (f x)).trans_eq (hge x).symm
  have hz : (∫ x, g x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hgn)
    have hh := ht f hf
    rw [(fisher_reweight μ k he hp f).2] at hh
    unfold g
    rw [integral_sub (hi.const_mul ε) hj, integral_const_mul]
    exact sub_nonpos.mpr hh
  have hg : g = (fun _ => (0 : ℝ)) := μ.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg_ae hgn hgi).mp hz)
    ((continuous_const.mul f.continuous).sub (hc.mul f.continuous)) continuous_const
  intro x
  have hzero : f x = 0 := sq_eq_zero_iff.mp ((hge x).symm.trans (congrFun hg x))
  exact sub_nonpos.mp ((le_max_left (ε - ρ x) 0).trans_eq hzero)

end DifferentialGeometry.PDE.RicciFlow
end
