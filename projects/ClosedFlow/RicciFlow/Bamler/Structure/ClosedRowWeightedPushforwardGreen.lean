/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialGreen
import RicciFlow.Geometry.Operator.Hessian.GramAdjugateCoefficient
import RicciFlow.Geometry.Operator.FiniteRegularity

/-! # Weighted integration by parts against the conjugate kernel

Bamler III (arXiv:2009.03243v2), Proposition 17.3; good-fiber note, the
integration by parts against `X_j = (1 + S)⁻² Σ_a (adj G)_{ja} ∇ y_a`.
For smooth `φ, h, u` and the actual conjugate kernel measure `ν` with
potential `f`,
`∫ φ ⟨∇h, ∇u⟩ dν = ∫ h (φ (⟨∇f, ∇u⟩ - Δu) - ⟨∇φ, ∇u⟩) dν`.
With `φ` the adjugate coefficients, the integrand on the right is bounded by
a universal multiple of `1 + |∇² u| + |∇² v| + |∇ f|` whenever `|h| ≤ 1`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Weighted first Green identity for the actual conjugate kernel measure. -/
theorem integral_mul_inner_gradient_conjugateKernel
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (p : M) {φ h u : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    (∫ x, φ x * gramPair (g s) h u x ∂conjugateKernelMeasure g K T p s) =
      ∫ x, h x * (φ x * (gramPair (g s) (kernelPotential g K s T p) u x -
        laplacian (LeviCivita (g s)) (g s) u x) - gramPair (g s) φ u x)
        ∂conjugateKernelMeasure g K T p s := by
  let ρ := fun x => K p T x s
  let f := kernelPotential g K s T p
  let μ := riemannianVolumeMeasure I M (g s)
  have : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  have hρ : ContMDiff I 𝓘(ℝ) ∞ ρ :=
    (hK.smooth.contMDiff_spatial has hsT hTb).comp (contMDiff_const.prodMk contMDiff_id)
  have hpos : ∀ x, 0 < ρ x := hK.positive s T has hsT hTb p
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := kernelPotential_contMDiff hK has hsT hTb p
  have hd : perelmanDensity (Module.finrank ℝ E) (T - s) f = ρ := by
    have hh := density_potential (Module.finrank ℝ E) ρ (sub_pos.mpr hsT) hpos
    rw [perelmanPotential_eq_kernelPotential hK has hsT hTb p] at hh
    exact hh
  have hgradρ (x : M) : gradientFun (g s) ρ x = -ρ x • gradientFun (g s) f x := by
    simpa only [hd] using density_grad (g s) (Module.finrank ℝ E) (T - s) f x
  let F := fun x => ρ x * (φ x * h x)
  have hφh : ContMDiff I 𝓘(ℝ) ∞ (fun x => φ x * h x) := hφ.mul hh
  have hF : ContMDiff I 𝓘(ℝ) ∞ F := hρ.mul hφh
  have hgreen := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
    (g s) hF hu (HasCompactSupport.of_compactSpace _)
  change (∫ x, gramPair (g s) F u x ∂μ) = -(∫ x, F x * ΔG (g s) ⟨u, hu⟩ x ∂μ) at hgreen
  have hpt (x : M) : gramPair (g s) F u x = ρ x * (φ x * gramPair (g s) h u x) -
      ρ x * (h x * (φ x * gramPair (g s) f u x - gramPair (g s) φ u x)) := by
    have hgF : gradientFun (g s) F x = ρ x • (φ x • gradientFun (g s) h x +
        h x • gradientFun (g s) φ x) + (φ x * h x) • gradientFun (g s) ρ x := by
      change gradientFun (g s) (fun z => ρ z * (φ z * h z)) x = _
      rw [gradientFun_mul (g s) (hρ.mdifferentiableAt (by simp))
        (hφh.mdifferentiableAt (by simp)),
        gradientFun_mul (g s) (hφ.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp))]
    simp only [gramPair]
    rw [hgF, hgradρ]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  have hcont (q : M → ℝ) (hq : ContMDiff I 𝓘(ℝ) ∞ q) :
      Continuous (gramPair (g s) q u) := (gramPair_contMDiff (g s) hq hu).continuous
  have hlap : Continuous (laplacian (LeviCivita (g s)) (g s) u) :=
    laplacian_continuous_of_contMDiff_two (g s) (hu.of_le (by decide))
  have hint (q : M → ℝ) (hq : Continuous q) : Integrable q μ :=
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA : Integrable (fun x => ρ x * (h x * (φ x * gramPair (g s) f u x -
      gramPair (g s) φ u x))) μ :=
    hint _ (hρ.continuous.mul (hh.continuous.mul
      ((hφ.continuous.mul (hcont f hf)).sub (hcont φ hφ))))
  have hB : Integrable (fun x => F x * ΔG (g s) ⟨u, hu⟩ x) μ :=
    hint _ (hF.continuous.mul (hlap.congr fun x => laplacian_levi_eq (g s) hu x))
  have hB' : Integrable (fun x => -(F x * ΔG (g s) ⟨u, hu⟩ x)) μ := hB.neg
  have hmain : (∫ x, ρ x * (φ x * gramPair (g s) h u x) ∂μ) =
      ∫ x, ρ x * (h x * (φ x * (gramPair (g s) f u x -
        laplacian (LeviCivita (g s)) (g s) u x) - gramPair (g s) φ u x)) ∂μ := by
    have hsplit : (fun x => ρ x * (φ x * gramPair (g s) h u x)) =
        fun x => gramPair (g s) F u x +
          ρ x * (h x * (φ x * gramPair (g s) f u x - gramPair (g s) φ u x)) := by
      funext x
      rw [hpt]
      ring
    have hsplit' : (fun x => ρ x * (h x * (φ x * (gramPair (g s) f u x -
        laplacian (LeviCivita (g s)) (g s) u x) - gramPair (g s) φ u x))) =
        fun x => -(F x * ΔG (g s) ⟨u, hu⟩ x) +
          ρ x * (h x * (φ x * gramPair (g s) f u x - gramPair (g s) φ u x)) := by
      funext x
      rw [laplacian_levi_eq (g s) hu x]
      simp only [F]
      ring
    rw [hsplit, hsplit', integral_add (hint _ (hcont F hF)) hA, integral_add hB' hA, hgreen,
      integral_neg]
  have hchange (χ : M → ℝ) :
      (∫ x, χ x ∂conjugateKernelMeasure g K T p s) = ∫ x, ρ x * χ x ∂μ := by
    rw [conjugateKernelMeasure_of_lt g K hsT,
      integral_withDensity_eq_integral_toReal_smul hρ.continuous.measurable.ennreal_ofReal
        (by simp)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul]
  rw [hchange, hchange]
  exact hmain

end RicciFlow.Bamler.Structure
