/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSolitonGaugeHeatOperator
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # The inverse-age generator on a fixed chart of the soliton metric -/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev ι := Fin (Module.finrank ℝ V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M] [T2Space M]

omit [T2Space M] in
/-- Multiplying the spatial part of the soliton operator by a positive smooth
inverse age preserves the hypotheses of the cubic-deletion theorem. The sign
of the gradient term can be chosen for either physical time or backward age. -/
theorem fixed_soliton_age_coefficients (g : SmoothRiemannianMetric (𝓡 4) M)
    (f : C^∞⟮𝓡 4, M; ℝ⟯) (α : M) {J : Set ℝ} (op : IsOpen J)
    (w : ℝ → ℝ) (sw : ContDiffOn ℝ ∞ w J) (pw : ∀ t ∈ J, 0 < w t) (sign : ℝ) :
    let Ω := J ×ˢ (extChartAt (𝓡 4) α).target
    let A (z : ℝ × V) : Matrix ι ι ℝ := w z.1 • fun i j => chartInvGramOnE g α i j z.2
    let β (z : ℝ × V) (i : ι) := w z.1 * (-chartLaplacianDrift g α i z.2 +
      sign * chartCoeffOnE α (gradG g f) i z.2)
    (∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) ∧ ∀ z ∈ Ω, (A z).PosDef := by
  intro Ω A β
  obtain ⟨ma,mb,pos⟩ := metric_chart_heat_coefficients (fun _ => g) op
    (g.contMDiff.comp contMDiff_snd).contMDiffOn α
  have weight : ContDiffOn ℝ ∞ (fun z : ℝ × V => w z.1) Ω :=
    sw.comp contDiffOn_fst fun _ h => h.1
  refine ⟨fun i j => weight.mul (ma i j),fun i => weight.mul ((mb i).add ?_),?_⟩
  · exact soliton_chart_drift_coefficients g f α (fun _ => sign) contDiffOn_const i
  · exact fun z hz => (pos z hz).smul (pw z.1 hz.1)

/-- The residual in fixed coordinates is the physical derivative minus the
weighted spatial generator. This also identifies the equation at a point
where regularity was recovered by removal. -/
theorem fixed_soliton_age_residual (g : SmoothRiemannianMetric (𝓡 4) M)
    (f : C^∞⟮𝓡 4, M; ℝ⟯) (w : ℝ → ℝ) (sign : ℝ) (c : M → ℝ) (u : ℝ → M → ℝ)
    (α : M) (t : ℝ) (y : V) (hy : y ∈ (extChartAt (𝓡 4) α).target)
    {U : Set M} (op : IsOpen U) (inside : (extChartAt (𝓡 4) α).symm y ∈ U)
    (slice : ContMDiffOn (𝓡 4) 𝓘(ℝ) 2 (u t) U) :
    let x := (extChartAt (𝓡 4) α).symm y
    let ψ (z : ℝ × V) := scalarOnE (I := 𝓡 4) α (u z.1) z.2
    let A (z : ℝ × V) : Matrix ι ι ℝ := w z.1 • fun i j => chartInvGramOnE g α i j z.2
    let β (z : ℝ × V) (i : ι) := w z.1 * (-chartLaplacianDrift g α i z.2 +
      sign * chartCoeffOnE α (gradG g f) i z.2)
    ContDiffAt ℝ ∞ ψ (t,y) →
    chartParabolicResidual A β (fun z => w z.1 * scalarOnE (I := 𝓡 4) α c z.2) ψ (t,y) =
      deriv (fun s => u s x) t - w t * (laplacian (LeviCivita g) g (u t) x -
        sign * g.inner x (gradientFun g (u t) x) (gradientFun g f x) - c x * u t x) := by
  intro x ψ A β sm
  have fixed := soliton_chart_heat_residual_with_gradient_drift (fun _ => g) g f u
    (fun _ => c) (fun _ => sign) α t y hy op inside slice sm
  have first := (sm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  have temporal : fderiv ℝ ψ (t,y) (1,0) = deriv (fun s => u s x) t := first.deriv.symm
  have drift : tangentSectionAction (gradG g f) (u t) x =
      g.inner x (gradientFun g (u t) x) (gradientFun g f x) := by
    rw [inner_gradientFun]
    rfl
  rw [drift] at fixed
  have coef (i j : ι) : A (t,y) i j = w t * chartInvGramOnE g α i j y := rfl
  simp only [chartParabolicResidual,coef,β,mul_assoc,
    ← Finset.mul_sum] at fixed ⊢
  dsimp only [x,ψ,scalarOnE] at fixed temporal ⊢
  linear_combination w t * fixed + (1 - w t) * temporal

/-- An intrinsic heat equation with inverse-age multiplier becomes the literal
Euclidean parabolic equation used in the removal theorem. The zeroth-order
coefficient and the drift carry the same inverse age as the Laplacian. -/
theorem fixed_soliton_age_residual_eq_zero (g : SmoothRiemannianMetric (𝓡 4) M)
    (f : C^∞⟮𝓡 4, M; ℝ⟯) (w : ℝ → ℝ) (sign : ℝ) (c : M → ℝ) (u : ℝ → M → ℝ)
    (α : M) (t : ℝ) (y : V) (hy : y ∈ (extChartAt (𝓡 4) α).target)
    {U : Set M} (op : IsOpen U) (inside : (extChartAt (𝓡 4) α).symm y ∈ U)
    (slice : ContMDiffOn (𝓡 4) 𝓘(ℝ) 2 (u t) U) :
    let x := (extChartAt (𝓡 4) α).symm y
    let ψ (z : ℝ × V) := scalarOnE (I := 𝓡 4) α (u z.1) z.2
    let A (z : ℝ × V) : Matrix ι ι ℝ := w z.1 • fun i j => chartInvGramOnE g α i j z.2
    let β (z : ℝ × V) (i : ι) := w z.1 * (-chartLaplacianDrift g α i z.2 +
      sign * chartCoeffOnE α (gradG g f) i z.2)
    ContDiffAt ℝ ∞ ψ (t,y) →
    HasDerivAt (fun s => u s x) (w t * (laplacian (LeviCivita g) g (u t) x -
      sign * g.inner x (gradientFun g (u t) x) (gradientFun g f x) - c x * u t x)) t →
    chartParabolicResidual A β (fun z => w z.1 * scalarOnE (I := 𝓡 4) α c z.2) ψ (t,y) = 0 := by
  intro x ψ A β sm rate
  rw [fixed_soliton_age_residual g f w sign c u α t y hy op inside slice sm,rate.deriv,sub_self]

end RicciFlow.VolumeDichotomy
