/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.IntervalScalarSolitonL1
import RicciFlow.Bamler.Entropy.ZeroDimensionEnergy

/-! # Scalar soliton L1 error for arbitrary reference values in every dimension

The actual zero-dimensional error equals the absolute reference value.
The interval estimate retains the existing explicit modulus and threshold.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- The actual zero-dimensional scalar defect has exact error `|W|` for every reference. -/
theorem integral_abs_scalar_defect_eq_abs_of_finrank_eq_zero_on_interval
    (hn : Module.finrank ℝ E = 0)
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hslab : Icc (T - τ₀) T ⊆ D.carrier) (p : M) (W : ℝ) :
    (∫ x, |perelmanDifferentialBracket (S.base.metric (T - τ₀)) τ₀
      (kernelPotential S.base.metric K (T - τ₀) T p) x - W|
      ∂conjugateKernelMeasure S.base.metric K T p (T - τ₀)) = |W| := by
  have htT : T - τ₀ < T := sub_lt_self T hτ₀
  have hk := hK (T - τ₀) T htT hslab
  have hf : kernelPotential S.base.metric K (T - τ₀) T p = fun _ => 0 :=
    funext (kernelPotential_eq_zero_of_finrank_eq_zero hn hk le_rfl htT le_rfl p)
  rw [hk.conjugateKernelMeasure_eq_dirac_of_finrank_eq_zero hn le_rfl htT.le le_rfl,
    integral_dirac, hf]
  simp only [perelmanDifferentialBracket, laplacian_const,
    normGradSqFun_eq_zero_of_finrank_eq_zero hn,
    metricScalarAt_eq_zero_of_finrank_eq_zero (S.base.metric (T - τ₀)) hn, hn,
    Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_sub, abs_neg]

/-- Nearly constant W entropy controls the original scalar defect in every dimension. -/
theorem integral_abs_scalar_defect_le_of_W_near_constant_on_interval_all_dimensions
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T τ₀ Y W δ : ℝ} (hτ₀ : 0 < τ₀)
    (hslab : Icc (T - τ₀) T ⊆ D.carrier) (p : M)
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4)) (hW : W ∈ Icc (-Y) 0)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - τ₀) T p)
    (hnear : ∀ τ ∈ Icc (δ * τ₀) τ₀,
      |densityWEntropy (S.base.metric (T - τ)) τ (fun x => K p T x (T - τ)) - W| ≤ δ) :
    (∫ x, |perelmanDifferentialBracket (S.base.metric (T - τ₀)) τ₀
      (kernelPotential S.base.metric K (T - τ₀) T p) x - W|
      ∂conjugateKernelMeasure S.base.metric K T p (T - τ₀)) ≤
        scalarSolitonL1Error (Module.finrank ℝ E) Y δ := by
  by_cases hn : Module.finrank ℝ E = 0
  · rw [integral_abs_scalar_defect_eq_abs_of_finrank_eq_zero_on_interval hn S hK hτ₀ hslab p W]
    have htT : T - τ₀ < T := sub_lt_self T hτ₀
    have hk := hK (T - τ₀) T htT hslab
    have hd1 : δ ≤ 1 := hδ.2.trans (by norm_num)
    have hmem : τ₀ ∈ Icc (δ * τ₀) τ₀ :=
      ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd1 hτ₀.le, le_rfl⟩
    have hW0 := pointedWEntropy_eq_zero_of_finrank_eq_zero hn hk le_rfl htT le_rfl p
    rw [sub_sub_cancel] at hW0
    have hw := hnear τ₀ hmem
    rw [hW0, zero_sub, abs_neg] at hw
    have hs : 0 ≤ 2 * Real.sqrt δ *
        Real.sqrt (scalarDefectSquareTimeConstant (Module.finrank ℝ E) Y + 2 * Y ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg δ)) (Real.sqrt_nonneg _)
    dsimp only [scalarSolitonL1Error]
    linarith only [hw, hδ.1, hs]
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact integral_abs_scalar_defect_le_of_W_near_constant_on_interval S hinterval hregular
      hflow hK hτ₀ hslab p hδ hW hN hnear

end RicciFlow.Bamler.Structure
