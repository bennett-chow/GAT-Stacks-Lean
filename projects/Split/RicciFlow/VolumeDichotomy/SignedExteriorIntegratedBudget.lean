/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedJointGaussianErrors
import RicciFlow.VolumeDichotomy.SignedExteriorScalarCutoffPotential
import RicciFlow.VolumeDichotomy.SignedJointDivergenceAtlas
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasData
import RicciFlow.VolumeDichotomy.SignedAxialGlobalOriginal

import RicciFlow.VolumeDichotomy.ScalarTailMoments

/-! # Original-shrinker constants for compact signed-ray on a spectral patch -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform integrated budget for the potential gradient, the physical residual
error and the Gaussian ray error. The coefficient is fixed before temperature,
regularization, cutoff and joint atlas. Only the regularizer coefficient depends
on temperature, through the actual Gaussian band mass. -/
theorem signed_exterior_integrated_error_budget
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (hLW : LiWangMomentStatement g f) {a : ℝ} (ha : 0 < a)
    (hfloor : ∀ x, a ≤ metricScalarAt g x) (F : ℝ)
    {K H W B C R : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∀ T ≥ (4:ℝ),
      let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
      let band := {x | metricScalarAt g x ≤ 4}
      let G := gaussianWeight (f : M → ℝ) T
      ∃ Rε : ℝ, ∀ᶠ l : ℕ in atTop, ∀ ε ≥ (0:ℝ),
        ∀ m om : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, HasCompactSupport (m : M → ℝ) →
        (∀ x, 0 ≤ m x) → (∀ x, m x ≤ H) → (∀ x ∈ Function.support (m : M → ℝ), |om x| ≤ W) →
        Function.support (m : M → ℝ) ⊆ band →
        let pot := fun x => K * H * (Real.sqrt (normGradSqFun g (signedPotentialCutoff f F) x) +
          Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x)) * G x
        let err := fun x => m x * B * (signedBandError (f x) + ε) * G x
        let ray := fun x => |m x * om x| * (C * signedBandError (f x) + T⁻¹ * R) * G x
        Integrable (fun x => pot x + err x) μ ∧
          (∫ x, pot x + err x ∂μ) + (∫ x, ray x ∂μ) ≤
            D + D * (∫ x in band, ((1+f x)^(-(1/2:ℝ))+T⁻¹)*G x ∂μ) + Rε * ε := by
  obtain ⟨P,hP,hcost⟩ := actual_exterior_potential_gradient_cost hn hdim hLW ha hfloor F
  let A := (B+W*(C+R))*H
  let D := 1+K*H*(P+1)+A
  have hA : 0 ≤ A := mul_nonneg (add_nonneg hB (mul_nonneg hW (add_nonneg hC hR))) hH
  have hpot₀ : 0 ≤ K*H*(P+1) := mul_nonneg (mul_nonneg hK hH) (by linarith)
  refine ⟨D,by dsimp only [D]; linarith only [hA,hpot₀],?_⟩
  intro T hT μ band G
  refine ⟨A * (∫ x in band, G x ∂μ),?_⟩
  obtain ⟨hlim,hall⟩ := hcost T hT
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with l hl
  intro ε hε m om hm hm₀ hmH hom hband pot err ray
  obtain ⟨ipot,hpot₀'⟩ := hall l H K hH hK
  have hpot := hpot₀'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl.le)
    (mul_nonneg hK hH))
  change Integrable pot μ at ipot
  change (∫ x, pot x ∂μ) ≤ K*H*(P+1) at hpot
  let e := fun x => signedBandError (f x)
  have hf := normalizedGradientRicciSoliton_potential_nonneg hn
  have he : Continuous e := (Real.continuous_sqrt.comp
    (continuous_const.add f.contMDiff.continuous)).inv₀ (fun x => (Real.sqrt_pos.mpr
      (show 0 < 1 + f x by linarith only [hf x])).ne')
  have hG : Continuous G := (gaussianSmoothWeight f T).contMDiff.continuous
  have herr := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (((m.contMDiff.continuous.mul continuous_const).mul (he.add continuous_const)).mul hG)
    (show HasCompactSupport err from hm.mul_right.mul_right.mul_right)
  have hray := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (((m.contMDiff.continuous.mul om.contMDiff.continuous).abs.mul
      ((continuous_const.mul he).add continuous_const)).mul hG)
    (show HasCompactSupport ray from hm.mul_right.abs.mul_right.mul_right)
  change Integrable err μ at herr
  change Integrable ray μ at hray
  refine ⟨ipot.add herr,?_⟩
  have hcomb := signed_joint_compact_gaussian_errors hn hLW ha hfloor m om hm hm₀
    (show 1 ≤ T by linarith only [hT]) hε hR hC hB hW hmH hom hband
  have heq : (fun x => (m x*B*(e x+ε)+|m x*om x| * (C*e x+T⁻¹*R))*G x) =
      fun x => err x + ray x := by funext x; exact add_mul _ _ _
  let I₀ := ∫ x in band, ((1+f x)^(-(1/2:ℝ))+T⁻¹)*G x ∂μ
  change (∫ x, (m x*B*(e x+ε)+|m x*om x| * (C*e x+T⁻¹*R))*G x ∂μ) ≤
    A*I₀+(A*(∫ x in band, G x ∂μ))*ε at hcomb
  rw [heq,integral_add herr hray] at hcomb
  have hb₀ : 0 ≤ I₀ := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (add_nonneg (Real.rpow_nonneg (by linarith only [hf x]) _)
      (inv_nonneg.mpr (by linarith only [hT]))) (Real.exp_pos _).le
  have hAD : A ≤ D := by dsimp only [D]; linarith only [hpot₀]
  have hpD : K*H*(P+1) ≤ D := by dsimp only [D]; linarith only [hA]
  rw [integral_add ipot herr]
  change (∫ x, err x ∂μ)+(∫ x, ray x ∂μ) ≤ A*I₀+(A*(∫ x in band, G x ∂μ))*ε at hcomb
  change _ ≤ D+D*I₀+_
  linarith only [hcomb,hpot,hpD,mul_le_mul_of_nonneg_right hAD hb₀]

end RicciFlow.VolumeDichotomy
