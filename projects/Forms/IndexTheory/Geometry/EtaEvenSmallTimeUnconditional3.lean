import IndexTheory.Analysis.OddSignatureC1Vanishing3
import IndexTheory.Analysis.RadialTransportThirdJet
import IndexTheory.Geometry.EtaEvenSmallTime3

/-!
# Unconditional small-time consequences of `c₁ = 0`

With the third radial jet (`RadialTransportThirdJet`) the `c₁` trace identity holds without
hypotheses, so the signed heat trace of the canonical spectrum of the even odd signature operator
is `O(t^{1/2})`, the continued eta function is holomorphic at `0`, the defining integral
converges absolutely and the APS half-cylinder boundary term tends to `-η̄_even`.
-/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure IndexTheory.SpectralEta
open scoped Manifold ContDiff Topology

namespace IndexTheory

section C1Unconditional
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

/-- **`c₁ = 0`** for the odd signature heat trace on an oriented Riemannian three-manifold:
for every point `p`, every basis `b` of two-covectors at `p` and every family of global two-forms
`β i` with the germs of the first radial heat coefficients `U₁ (b i)`,
`Σ_i b.coord i ((d⋆β_i)(p)) = 0`. -/
theorem sum_coord_dStar3_radialHeatCoefficient_one3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    ∀ p : M,
      ∀ (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))) ℝ
        (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))
      (β : Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)) → DifferentialForm I M 2),
      (∀ i, ∀ᶠ y in 𝓝 p, β i y = radialHeatCoefficientSection g p 1 (b i) y) →
      ∑ i, b.coord i (Analysis.dStar3 g o (β i) p) = 0 :=
  sum_coord_dStar3_radialHeatCoefficient_one3_of_thirdJet g o
    (fun p X e he => covariantDerivative_laplacian_leadingRadial_structure g p (k := 2) e he X)

end C1Unconditional

section SmallTimeUnconditional
open Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- **Small-time bound with eigenbasis (OSO), unconditional.** -/
theorem exists_evenSignatureOperator3_eigenbasis_signedHeatTrace_isBigO
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (evenFormL2 g))
      (φ : ι → DifferentialForm I M 0 × DifferentialForm I M 2) (lam : ι → ℝ),
      (∀ i, evenFormToL2 g (φ i) = b i) ∧
      (∀ i, evenSignatureOperator3 g o (φ i) = lam i • φ i) ∧
      (∀ L : ℝ, {i | |lam i| ≤ L}.Finite) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ i, lam i = 0 ∨ c ≤ |lam i|) ∧
      (∃ σ : ℝ, 0 < σ ∧ Summable fun i => |lam i| ^ (-σ)) ∧
      signedHeatTrace lam =O[𝓝[>] 0] (fun t : ℝ => t ^ ((1 : ℝ) / 2)) :=
  exists_evenSignatureOperator3_eigenbasis_signedHeatTrace_isBigO_of_c1 g o
    (sum_coord_dStar3_radialHeatCoefficient_one3 g o)

/-- **Small-time bound:** the signed heat trace of the canonical spectrum of `B` is
`O(t^{1/2})` as `t → 0⁺`. -/
theorem signedHeatTrace_evenSigEigenvalue_isBigO (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    signedHeatTrace (evenSigEigenvalue g o) =O[𝓝[>] 0] (fun t : ℝ => t ^ ((1 : ℝ) / 2)) :=
  signedHeatTrace_evenSigEigenvalue_isBigO_of_c1 g o
    (sum_coord_dStar3_radialHeatCoefficient_one3 g o)

/-- **The continued eta function of `B` is holomorphic at `0`.** -/
theorem differentiableAt_etaEvenMellin_zero (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    DifferentiableAt ℂ (spectralEtaMellin (evenSigEigenvalue g o)) 0 :=
  differentiableAt_etaEvenMellin_zero_of_c1 g o (sum_coord_dStar3_radialHeatCoefficient_one3 g o)

/-- The integral defining `etaEven` converges absolutely. -/
theorem integrableOn_etaEven_integrand (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    IntegrableOn (fun t : ℝ => ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      signedHeatTrace (evenSigEigenvalue g o) t) (Ioi 0) :=
  integrableOn_etaEven_integrand_of_c1 g o (sum_coord_dStar3_radialHeatCoefficient_one3 g o)

/-- **B06 boundary term:** on the half-cylinder with the APS condition,
`∫ tr[K_t − K_t^adj] → −η̄_even(Y)` as `t → 0⁺`. -/
theorem tendsto_integral_apsCylinderTraceDensity' (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    Tendsto (fun t => ((∫ p, apsCylinderTraceDensity g o t p ∂halfCylinderMeasure g : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-reducedEtaEven g o)) :=
  tendsto_integral_apsCylinderTraceDensity_of_c1 g o (sum_coord_dStar3_radialHeatCoefficient_one3 g o)

end SmallTimeUnconditional

end IndexTheory
