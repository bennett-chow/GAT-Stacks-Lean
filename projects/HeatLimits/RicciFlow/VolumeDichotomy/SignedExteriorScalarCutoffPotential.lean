/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorScalarCutoffBasic

/-! # Only potential - gradient costs are integrated before scalar absorption

This estimate has no ramp - slope field. The two θ - bearing scalar costs in
exteriorScalarCutoffTest_slope_gradient_bound may therefore be canceled
pointwise on the active set before any global integration.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The potential majorant has uniform cost KH C plus the precise outer
error KH r_l(T), where r_l(T) tends to zero at every fixed temperature. -/
theorem actual_exterior_potential_gradient_cost
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (hLW : LiWangMomentStatement g f) {m : ℝ} (hm : 0 < m)
    (hfloor : ∀ x, m ≤ metricScalarAt g x) (F : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ≥ (4:ℝ),
      let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
      let G := gaussianWeight (f : M → ℝ) T
      let r := fun l => ∫ x,
        Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x) * G x ∂μ
      Tendsto r atTop (𝓝 0) ∧ ∀ l : ℕ, ∀ H K : ℝ, 0 ≤ H → 0 ≤ K →
        Integrable (fun x => K * H * (Real.sqrt (normGradSqFun g
          (signedPotentialCutoff f F) x) + Real.sqrt
            (normGradSqFun g (scalarTailExteriorCutoff f l) x)) * G x) μ ∧
        (∫ x, K * H * (Real.sqrt (normGradSqFun g (signedPotentialCutoff f F) x)+
          Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x)) * G x ∂μ) ≤
            K * H * (C + r l) := by
  obtain ⟨C,hC,hinner⟩ := signedPotentialCutoff_gradient_uniform_integral hn hdim F
  refine ⟨C,hC,?_⟩
  intro T hT μ G r
  obtain ⟨houter,hlim⟩ := scalarTailExteriorCutoff_gradient_integral_tendsto_zero hn hLW
    hm hfloor (by linarith : (1:ℝ) ≤ T)
  refine ⟨hlim,?_⟩
  intro l H K hH hK
  let I := fun x => Real.sqrt (normGradSqFun g (signedPotentialCutoff f F) x) * G x
  let O := fun x => Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x) * G x
  have hi : Integrable I μ := (hinner T hT).1
  have ho : Integrable O μ := houter l
  have he : (fun x => K * H * (Real.sqrt (normGradSqFun g (signedPotentialCutoff f F) x)+
      Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x)) * G x) =
      fun x => (K * H) * (I x + O x) := by
    funext x
    dsimp only [I,O]
    ring
  rw [he]
  have hsum : Integrable (fun x => I x + O x) μ := hi.add ho
  refine ⟨hsum.const_mul (K * H),?_⟩
  rw [integral_const_mul,integral_add hi ho]
  exact mul_le_mul_of_nonneg_left (add_le_add (hinner T hT).2 le_rfl)
    (mul_nonneg hK hH)

/-- After removing the outer cutoff, the integrated potential majorant is
bounded by KH(C + 1), with C fixed before T and every spectral regularizer. -/
theorem actual_exterior_potential_gradient_cost_eventually
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (hLW : LiWangMomentStatement g f) {m : ℝ} (hm : 0 < m)
    (hfloor : ∀ x, m ≤ metricScalarAt g x) (F : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ≥ (4:ℝ), ∀ H K : ℝ, 0 ≤ H → 0 ≤ K →
      let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
      let G := gaussianWeight (f : M → ℝ) T
      ∀ᶠ l : ℕ in atTop,
        (∫ x, K * H * (Real.sqrt (normGradSqFun g (signedPotentialCutoff f F) x)+
          Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x)) * G x ∂μ) ≤
            K * H * (C + 1) := by
  obtain ⟨C,hC,hbound⟩ := actual_exterior_potential_gradient_cost hn hdim hLW hm hfloor F
  refine ⟨C,hC,?_⟩
  intro T hT H K hH hK μ G
  obtain ⟨hlim,he⟩ := hbound T hT
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with l hl
  exact ((he l H K hH hK).2).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl.le) (mul_nonneg hK hH))

end RicciFlow.VolumeDichotomy
