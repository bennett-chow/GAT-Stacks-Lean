import Continuation.SignatureChartProbe.Equation
import Continuation.SignatureScalarProduct.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import Smoothability.Topology.InteriorChartDerivative

/-! The inverse metric flux of the genuine compact chart test. -/
noncomputable section
open Bundle Filter Set TopologicalSpace Smoothability DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology Matrix Distributions

namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- An open set inside the target of the given extended chart parametrizes interior points. -/
theorem chartTest_interior (a : M) {Ω : Opens E} (ht : (Ω : Set E) ⊆ (extChartAt I a).target)
    {y : E} (hy : y ∈ Ω) : I.IsInteriorPoint ((extChartAt I a).symm y) := by
  let χ := extChartAt I a
  have hxc : χ.symm y ∈ (chartAt H a).source := by
    simpa only [χ, extChartAt_source] using χ.map_target (ht hy)
  apply (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H a) hxc).mpr
  change χ (χ.symm y) ∈ interior χ.target
  rw [χ.right_inv (ht hy)]
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Ω.isOpen.mem_nhds hy) ht)

/-- The coordinate component of the original metric gradient is the inverse Gram matrix
applied to the ordinary coordinate differential of this same compact test. -/
theorem chartTestPullback_gradient_coeff (g : SmoothRiemannianMetric I M) (a : M) {Ω : Opens E}
    (ht : (Ω : Set E) ⊆ (extChartAt I a).target) (φ : 𝓓(Ω, ℝ)) {y : E} (hy : y ∈ Ω)
    (i : Fin (Module.finrank ℝ E)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let x := (extChartAt I a).symm y
    let b := Module.finBasis ℝ E
    (trivializationAt E (TangentSpace I) a).localFrameCoeff I b i x
      (gradientFun g (chartTestPullback a ht φ) x) =
      ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I) a x i j *
        fderiv ℝ (φ : E → ℝ) y (b j) := by
  classical
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let χ := extChartAt I a
  let x := χ.symm y
  let e := trivializationAt E (TangentSpace I) a
  let b := Module.finBasis ℝ E
  let ψ := chartTestPullback a ht φ
  have hx : x ∈ (chartAt H a).source := by
    simpa only [χ, extChartAt_source] using χ.map_target (ht hy)
  have hb : x ∈ e.baseSet := by simpa only [e, TangentBundle.trivializationAt_baseSet] using hx
  have hf : MDifferentiableAt I 𝓘(ℝ) ψ x := ψ.contMDiff.mdifferentiableAt (by simp)
  have hcoord (j : Fin (Module.finrank ℝ E)) :
      mvfderiv I ψ x (Riemannian.Tensor.chartLocalFrame (I := I) a j x) =
        fderiv ℝ (φ : E → ℝ) y (b j) := by
    have hh := mvfderiv_localFrame_eq_fderiv_chart b a x hb (chartTest_interior a ht hy) ψ hf j
    have hc : χ x = y := χ.right_inv (ht hy)
    have heq : (ψ ∘ χ.symm) =ᶠ[𝓝 y] (φ : E → ℝ) := by
      filter_upwards [Ω.isOpen.mem_nhds hy] with z hz
      exact (chartTestPullback_spec a ht φ).2 z hz
    change mvfderiv I ψ x (e.localFrame b j x) = fderiv ℝ (ψ ∘ χ.symm) (χ x) (b j) at hh
    rw [hc, heq.fderiv_eq] at hh
    exact hh
  have hgrad : gradientFun g ψ x = Riemannian.Tensor.rieszDual (I := I) x (mvfderiv I ψ x) := by
    apply Riemannian.Tensor.eq_rieszDual_iff_inner_eq.mpr
    exact inner_gradientFun g ψ x
  change e.localFrameCoeff I b i x (gradientFun g ψ x) = _
  rw [hgrad, Riemannian.Tensor.rieszDual_eq_sum_chartLocalFrame a hx]
  have hframe (j : Fin (Module.finrank ℝ E)) : e.localFrameCoeff I b i x
      (Riemannian.Tensor.chartLocalFrame (I := I) a j x) = if i = j then 1 else 0 :=
    localFrameCoeff_localFrame (I := I) (e := e) b hb i j
  simp only [map_sum, map_smul, smul_eq_mul, hframe, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I) a x i j *
      mvfderiv I ψ x (Riemannian.Tensor.chartLocalFrame (I := I) a j x) = _
  simp only [hcoord]
  rfl

end DifferentialGeometry.Geometry.Operator
