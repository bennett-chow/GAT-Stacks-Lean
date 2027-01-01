/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.ImmersedLevelGauss
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.ImmersedLevelJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.DeviationJets

/-! # Ambient curvature bounds for the numerators of the intrinsic Gauss recurrence -/

noncomputable section
open Set Filter Function Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold Topology NNReal
namespace BryantBlueprint.SphericalEnd
open NormalEndChart BryantLaw
local notation "I₄" => 𝓡 4
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {Z : Type*} {locus : Filter Z} {p : Z → M} {scale : Z → ℝ≥0}
local notation "Field" => Tensor0SField (I := I₄) (M := M) (n := ∞)
variable {k d : ℕ}

private theorem ScaledTensorJets.add {A B : Field k}
    (hA : ScaledTensorJets g locus p scale A d) (hB : ScaledTensorJets g locus p scale B d) :
    ScaledTensorJets g locus p scale (A+B) d := by
  simpa using hA.sub (hB.smul (-1))

private theorem dual_derivative (hs : gradientRicciSoliton g (-f) 0) :
    metricNabla0S g (metricDualOneForm g (gradG g f)) = metricRicci g := by
  apply DFunLike.ext _ _ fun x => tensor0SSpace_ext (I := I₄) 2 x fun vs => ?_
  have hv : vs = vec2 (I := I₄) (vs 0) (vs 1) := by funext i; fin_cases i <;> rfl
  rw [hv, metricNabla_metricDualOneForm,
    show metricRicci g x (vec2 (vs 0) (vs 1)) = ricciTensor g x (vs 0) (vs 1) from
      metricRicciAt_apply_eq_ricciTensor ..,
    ← hessian_outward_potential g f hs, hessFun_eq_cov_grad g f.contMDiff]
  rfl

private theorem ScaledTensorJets.potentialDual (hs : gradientRicciSoliton g (-f) 0)
    (hr : ScaledTensorJets g locus p scale (metricRicci g) 2)
    (hsmall : ∀ᶠ z in locus, scale z ≤ 1)
    {G : ℝ} (hG : 0 ≤ G) (hb : ∀ᶠ z in locus, normGradSqFun g f (p z) ≤ G) :
    ScaledTensorJets g locus p scale (metricDualOneForm g (gradG g f)) 0 := by
  let A := metricDualOneForm g (gradG g f)
  apply scaledTensorJets_of_single
  intro j
  cases j with
  | zero =>
    refine ⟨√(4*G), Real.sqrt_nonneg _, hb.mono fun z hz => ?_⟩
    let x := p z
    obtain ⟨e, he⟩ := BryantComparison.exists_frame g x finrank_euclideanSpace_fin
    have hi (i : Fin 4) : (g.inner x (gradFun g f x) (e i))^2 ≤ G := by
      have hh := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x (gradFun g f x) (e i)
      rw [he] at hh
      simp only [ite_true, mul_one] at hh
      exact hh.trans hz
    have hn := normSq0S_le_card_of_component_bound g x 1 e
      (metricInverseInBasis_of_orthonormal g e he) (A x) (√G) (Real.sqrt_nonneg _) (fun s => by
        rw [component0S_apply]
        have hslot : (fun i => e (s i)) = fun _ : Fin 1 => e (s 0) := by
          funext i; fin_cases i; rfl
        rw [hslot]
        change |g.inner x (gradFun g f x) (e (s 0))| ≤ √G
        exact (Real.abs_le_sqrt (hi (s 0))))
    change √(normSq0S g x 1 (A x)) ≤ _
    exact (Real.sqrt_le_sqrt hn).trans_eq (by simp [Real.sq_sqrt hG])
  | succ j =>
    obtain ⟨K, hK, h⟩ := hr j
    refine ⟨K, hK, ?_⟩
    filter_upwards [h, hsmall] with z hz hz₁
    rw [← covariantJetSize_derivative, dual_derivative hs]
    exact (hz j le_rfl).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (scale z).coe_nonneg (by exact_mod_cast hz₁) (by omega)) hK)

private theorem ScaledTensorJets.covNumerator (E : ℝ) (m : ℕ) {A : Field k}
    (hA : ScaledTensorJets g locus p scale A d)
    (hr : ScaledTensorJets g locus p scale (metricRicci g) 2)
    (hR : ScaledTensorJets g locus p scale (scalarCurvatureTensor g) 2)
    (hX : ScaledTensorJets g locus p scale (metricDualOneForm g (gradG g f)) 0)
    (hs : ∀ᶠ z in locus, scale z ≤ 1) :
    ScaledTensorJets g locus p scale (levelCovNumerator g f E m A) (d+1) := by
  have h₁ := hA.covStep
  have h₂ := ((hR.product h₁).permute (finCongr (Nat.zero_add (k+1)))).of_le_weight
    (show d+1 ≤ 2+(d+1) by omega) hs
  have h₃ := (((hR.covStep.product hA).permute (finCongr (Nat.add_comm 1 k))).of_le_weight
    (show d+1 ≤ (2+1)+d by omega) hs).smul (-(m : ℝ))
  apply ScaledTensorJets.add _ (h₁.smul (E-1))
  apply ScaledTensorJets.sub ((h₁.sub h₂).sub h₃)
  apply ScaledTensorJets.finset_sum
  intro i _
  apply ScaledTensorJets.of_le_weight (d := 2+(0+d)) _ (by omega) hs
  unfold levelNormalInsertion
  apply ScaledTensorJets.metricTrace
  apply ScaledTensorJets.permute
  exact hr.product (hX.product hA)

private theorem ScaledTensorJets.gaussNumerator (E : ℝ)
    (h : ScaledTensorJets g locus p scale (metricRm04 g) 2)
    (hs : ∀ᶠ z in locus, scale z ≤ 1) :
    ScaledTensorJets g locus p scale (levelGaussNumerator g E) 2 := by
  have hr := h.ricci_of_curvature
  have hR := hr.scalar_of_ricci
  have hb := hr.product hr
  unfold levelGaussNumerator
  apply ScaledTensorJets.sub
  · apply ScaledTensorJets.add ((h.smul E).sub ((hR.product h).of_le_weight (by decide) hs))
    exact (hb.permute _).of_le_weight (by decide) hs
  · exact (hb.permute _).of_le_weight (by decide) hs

/-- A bound on ambient curvature jets and a bound on the speed of the steady
potential give the natural two-plus-order scaling of every intrinsic numerator. -/
theorem ScaledTensorJets.levelCurvature (hs : gradientRicciSoliton g (-f) 0) (E : ℝ)
    (h : ScaledTensorJets g locus p scale (metricRm04 g) 2)
    (hscale : ∀ᶠ z in locus, scale z ≤ 1)
    {G : ℝ} (hG : 0 ≤ G) (hb : ∀ᶠ z in locus, normGradSqFun g f (p z) ≤ G) (j : ℕ) :
    ScaledTensorJets g locus p scale (levelCurvatureNumerator g f E j) (2+j) := by
  have hr := h.ricci_of_curvature
  have hd := hr.potentialDual hs hscale hG hb
  induction j with
  | zero => exact h.gaussNumerator E hscale
  | succ j h => exact h.covNumerator E _ hr hr.scalar_of_ricci hd hscale

end BryantBlueprint.SphericalEnd
