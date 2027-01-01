import RicciFlow.VolumeDichotomy.ScalarTailSupport
import RicciFlow.VolumeDichotomy.ScalarTailError
import RicciFlow.VolumeDichotomy.ScalarTailSoliton

/-! # Growth of the true cutoff contraction on the transition -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The cutoff contraction is polynomially bounded everywhere. On the transition it is
bounded by a multiple of S², and its gradient vanishes off the transition. -/
theorem exists_scalar_cutoff_with_contraction_bound
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (hpos : ∀ x, 0 < metricScalarAt g x) {A : ℝ} (hA : 0 < A)
    (hq : ∀ x, metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) ∨ metricScalarAt g x ≤ 4 →
      |scalarLaplacianRatio g x| ≤ A ∧ |scalarGradientRatio g x| ≤ A ∧ |scalarRicciRatio g x| ≤ A) :
    ∃ ξ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∃ K : ℝ, 0 < K ∧
      (∀ x, ξ x = scalarTailCutoff (metricScalarAt g x / Real.sqrt (1 + f x))) ∧
      ∀ x, |g.inner x (gradientFun g ξ x) (gradientFun g (metricScalarAt g) x)| ≤
        K * (1 + f x)^3 := by
  let S : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  let V : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ContMDiffMap.const 1 + f
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hf := normalizedGradientRicciSoliton_potential_nonneg hn
  have hV (x : M) : 0 < V x := by change 0 < 1 + f x; linarith [hf x]
  obtain ⟨ξ, D, hD, hξ, hder⟩ := exists_normalized_shrinker_scalar_tail_cutoff hn hdim
    (fun x => (hpos x).le) (by positivity : 0 ≤ A + 1) (by positivity : 0 ≤ A + 1)
  have he : ξ = scalarTailCutoffMap S V hV := ContMDiffMap.ext fun x =>
    (hξ x).trans (scalarTailCutoffMap_eq S V hV x).symm
  refine ⟨ξ, D*(A+1), by positivity, hξ, ?_⟩
  intro x
  have hs : 0 < S x := hpos x
  have hv : 1 ≤ 1 + f x := by linarith [hf x]
  by_cases hh : Real.sqrt (V x) ≤ S x ∧ S x ≤ 2 * Real.sqrt (V x)
  · have hrat := hq x (Or.inl hh.2)
    have hg := (div_le_iff₀ (pow_pos hs 3)).mp
      ((le_abs_self (scalarGradientRatio g x)).trans hrat.2.1)
    have hG : Real.sqrt (normGradSqFun g (metricScalarAt g) x) ≤
        (A+1) * S x * Real.sqrt (S x) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have hb : A ≤ (A+1)^2 := by nlinarith [sq_nonneg A]
      have hc := mul_le_mul_of_nonneg_right hb (pow_nonneg hs.le 3)
      rw [mul_pow, mul_pow, Real.sq_sqrt hs.le]
      linarith only [hg, hc]
    have hS1 : 1 ≤ S x := (Real.le_sqrt_of_sq_le
      (by norm_num; exact hv : (1:ℝ)^2 ≤ V x)).trans hh.1
    have hr : |2 * normSq0S g x 2 (metricRicciAt g x)| ≤ A * S x^2 := by
      apply (div_le_iff₀ (sq_pos_of_pos hs)).mp
      rw [← abs_of_nonneg (sq_nonneg (S x)), ← abs_div, mul_div_assoc]
      exact hrat.2.2
    have hl : |weightedLaplacian g f S x| ≤ (A+1)*S x^2 := by
      rw [gradientRicciSoliton_weightedLaplacian_scalar hn.2.1, one_mul]
      have hab := abs_sub (metricScalarAt g x) (2 * normSq0S g x 2 (metricRicciAt g x))
      rw [abs_of_pos (hpos x)] at hab
      change |S x - _| ≤ S x + _ at hab
      change |S x - _| ≤ _
      nlinarith [mul_nonneg (sub_nonneg.mpr hS1) hs.le]
    have hcut := (hder x hh.1 hh.2 hG hl).1
    have hCS := Riemannian.abs_inner_le_sqrt_mul_sqrt g x (gradientFun g ξ x) (gradientFun g S x)
    have hprod := mul_le_mul hcut hG (Real.sqrt_nonneg _) (by positivity)
    have heq : D * Real.sqrt (S x) * ((A+1) * S x * Real.sqrt (S x)) =
        D*(A+1)*S x^2 := by
      calc
        _ = D*(A+1)*S x*(Real.sqrt (S x))^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hs.le]; ring
    have hSf : S x ≤ 1 + f x := by
      have hid := hn.2.2 x
      change S x + _ = _ at hid
      linarith [normGradSqFun_nonneg g f x]
    exact hCS.trans (hprod.trans (heq.le.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hs.le hSf 2).trans (pow_le_pow_right₀ hv (by decide : 2 ≤ 3)))
      (by positivity))))
  · have hzero := (scalarTailCutoffMap_derivatives_zero_outside_transition g f S V hV x hh).1
    rw [he, hzero]
    simp only [map_zero, zero_apply, abs_zero]
    positivity

end RicciFlow.VolumeDichotomy
