/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartBalance
import RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization

/-! # Conservative product weak equation -/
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
variable {n : ℕ}
local notation "Z" => EuclideanSpace ℝ (Fin n)

/-- Fubini and the spatial chain rule for a weak equation tested in iterated form.
Each tested flux column is integrable on the physical chart cylinder. -/
def nativeConservativeProductContract (O : Set Z) : Prop :=
  IsOpen O → IsCompact (closure O) → ∀ d : ℝ,
    let τ := timeMeasure d
    let σ := τ.prod (volume.restrict O)
    ∀ (ρ : ℝ × Z → ℝ) (A : Fin n → Fin n → ℝ × Z → ℝ),
      ContinuousOn ρ (Icc 0 d ×ˢ closure O) →
      (∀ i j, ContinuousOn (A i j) (Icc 0 d ×ˢ closure O)) →
      ∀ (U : Lp ℝ 2 σ) (D : Fin n → Lp ℝ 2 σ) (φ : ℝ × Z → ℝ),
        ContDiff ℝ ∞ φ →
        (∫ r, ((∫ y in O, ρ (r, y) * U (r, y) * fderiv ℝ φ (r, y) (1, 0)) -
          (∫ y in O, ∑ i, ∑ j, A i j (r, y) * D i (r, y) *
            fderiv ℝ (fun z => φ (r, z)) y (EuclideanSpace.single j 1))) ∂τ) = 0 →
        let B := fun p => ρ p * U p * fderiv ℝ φ p (1, 0)
        let C := fun j p => (∑ i, A i j p * D i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
        Integrable B σ ∧ (∀ j, Integrable (C j) σ) ∧
          (∫ p, B p ∂σ) = ∑ j, ∫ p, C j p ∂σ

open private spatial_fderiv_eq from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation

/-- Bound each product before separating the flux columns or exchanging integrals. -/
theorem native_conservative_product (O : Set Z) : nativeConservativeProductContract O := by
  intro ho hc d τ σ ρ A hρ hA U D φ hp he B C
  have : Fact ((volume : Measure Z) O < (⊤ : ℝ≥0∞)) :=
    ⟨(measure_mono subset_closure).trans_lt hc.measure_lt_top⟩
  have htop (f : ℝ × Z → ℝ) (hf : ContinuousOn f (Icc 0 d ×ˢ closure O)) :
      MemLp f ∞ σ := by
    change MemLp f ∞ ((volume.restrict (Icc 0 d)).prod (volume.restrict O))
    rw [Measure.prod_restrict]
    exact hf.memLp_top_of_subset_isCompact (isCompact_Icc.prod hc)
      (measurableSet_Icc.prod ho.measurableSet) (prod_mono Subset.rfl subset_closure)
  have hd (v : ℝ × Z) : MemLp (fun p => fderiv ℝ φ p v) ∞ σ :=
    htop _ ((hp.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have hb : Integrable B σ :=
    (((htop _ hρ).fun_mul (r := 2) (Lp.memLp U)).fun_mul (r := 2) (hd (1, 0))).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hcol (j : Fin n) : Integrable (C j) σ := by
    dsimp only [C]
    simp_rw [Finset.sum_mul]
    apply integrable_finsetSum
    intro i _
    exact (((htop _ (hA i j)).fun_mul (r := 2) (Lp.memLp (D i))).fun_mul (r := 2)
      (hd (0, EuclideanSpace.single j 1))).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let Q := fun p => ∑ j, C j p
  have hq : Integrable Q σ := integrable_finsetSum _ (fun j _ => hcol j)
  have hQ (r : ℝ) (y : Z) : Q (r, y) = ∑ i, ∑ j, A i j (r, y) * D i (r, y) *
      fderiv ℝ (fun z => φ (r, z)) y (EuclideanSpace.single j 1) := by
    dsimp only [Q, C]
    simp_rw [spatial_fderiv_eq hp, Finset.sum_mul]
    rw [Finset.sum_comm]
  refine ⟨hb, hcol, ?_⟩
  rw [← integral_finsetSum _ (fun j _ => hcol j)]
  change (∫ p, B p ∂σ) = ∫ p, Q p ∂σ
  rw [← sub_eq_zero, ← integral_sub hb hq, integral_prod (fun p => B p - Q p) (hb.sub hq)]
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [hb.prod_right_ae, hq.prod_right_ae] with r hbr hqr
  rw [integral_sub (f := fun y => B (r, y)) (g := fun y => Q (r, y)) hbr hqr]
  simp only [hQ, B]

end DifferentialGeometry.PDE.RicciFlow
end
