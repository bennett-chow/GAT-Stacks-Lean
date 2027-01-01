import IndexTheory.Analysis.OddSignatureSmallTimeBound3
import IndexTheory.Geometry.APSCylinderHeatTrace

/-!
# The eta invariant of the odd signature operator as an analytic value

Given the vanishing of the subleading heat coefficient (an explicit hypothesis `hc₁`), the signed
heat trace of the canonical spectrum of the odd signature operator is `O(t^{1/2})` as `t → 0⁺`, so
the continued eta function is holomorphic at `0`, `etaEven` is its value there, the defining
integral converges absolutely, and the APS half-cylinder boundary term tends to
`-reducedEtaEven`.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry

namespace IndexTheory

section EtaEvenSmallTime
open Set Filter MeasureTheory Analysis IndexTheory.SpectralEta
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- **Small-time bound on the canonical spectrum, assuming the `c₁` identity.** The signed heat
trace `Σ λ e^{-tλ²}` of the canonical spectrum of the even odd signature operator `B` of a closed
oriented Riemannian three-manifold is `O(t^{1/2})` as `t → 0⁺`, provided the `c₁` trace identity
(hypothesis `hc₁`, the form proved in `OddSignatureSmallTimeBound3`) holds. -/
theorem signedHeatTrace_evenSigEigenvalue_isBigO_of_c1
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (hc₁ : ∀ p : M,
      ∀ (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))) ℝ
        (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))
      (β : Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)) → DifferentialForm I M 2),
      (∀ i, ∀ᶠ y in 𝓝 p, β i y = radialHeatCoefficientSection g p 1 (b i) y) →
      ∑ i, b.coord i (dStar3 g o (β i) p) = 0) :
    signedHeatTrace (evenSigEigenvalue g o) =O[𝓝[>] 0] (fun t : ℝ => t ^ ((1 : ℝ) / 2)) := by
  obtain ⟨ι, b, φ, lam, h1, h2, -, -, -, hO⟩ :=
    exists_evenSignatureOperator3_eigenbasis_signedHeatTrace_isBigO_of_c1 g o hc₁
  obtain ⟨e, he⟩ := exists_equiv_evenSigEigenvalue g o b φ lam ⟨h1, h2⟩
  have hfun : signedHeatTrace (evenSigEigenvalue g o) = signedHeatTrace lam := by
    funext t
    unfold signedHeatTrace
    rw [← e.tsum_eq]
    simp only [he]
  rw [hfun]
  exact hO

/-- The same bound in the form `O(t^{-b})` used by the eta library, with `b = -1/2`. -/
theorem signedHeatTrace_evenSigEigenvalue_isBigO_rpow_neg_of_c1
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (hc₁ : ∀ p : M,
      ∀ (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))) ℝ
        (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))
      (β : Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)) → DifferentialForm I M 2),
      (∀ i, ∀ᶠ y in 𝓝 p, β i y = radialHeatCoefficientSection g p 1 (b i) y) →
      ∑ i, b.coord i (dStar3 g o (β i) p) = 0) :
    signedHeatTrace (evenSigEigenvalue g o) =O[𝓝[>] 0] (· ^ (-(-(1 : ℝ) / 2))) := by
  have h := signedHeatTrace_evenSigEigenvalue_isBigO_of_c1 g o hc₁
  have he : (fun t : ℝ => t ^ (-(-(1 : ℝ) / 2))) = fun t : ℝ => t ^ ((1 : ℝ) / 2) := by
    funext t
    congr 1
    ring
  rw [he]
  exact h

/-- **The eta function of `B_ev` is regular at `0`** (assuming `c₁`): the meromorphic
continuation `spectralEtaMellin` of `Σ sign(λ) |λ|^{-s}` is holomorphic at `s = 0`, so `etaEven` is
the value at `0` of the analytically continued eta function. -/
theorem differentiableAt_etaEvenMellin_zero_of_c1
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (hc₁ : ∀ p : M,
      ∀ (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))) ℝ
        (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))
      (β : Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)) → DifferentialForm I M 2),
      (∀ i, ∀ᶠ y in 𝓝 p, β i y = radialHeatCoefficientSection g p 1 (b i) y) →
      ∑ i, b.coord i (dStar3 g o (β i) p) = 0) :
    DifferentiableAt ℂ (spectralEtaMellin (evenSigEigenvalue g o)) 0 := by
  obtain ⟨-, -, -, ⟨c, hc, hgap⟩, ⟨σ, -, hσ⟩⟩ := evenSigEigenvalue_spec g o
  exact differentiableAt_spectralEtaMellin_zero _ hc hgap hσ
    (signedHeatTrace_evenSigEigenvalue_isBigO_rpow_neg_of_c1 g o hc₁) (by norm_num)

/-- The integral `∫₀^∞ t^{-1/2} Σ λ e^{-tλ²} dt` defining `etaEven` converges absolutely
(assuming `c₁`). -/
theorem integrableOn_etaEven_integrand_of_c1
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (hc₁ : ∀ p : M,
      ∀ (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))) ℝ
        (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))
      (β : Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)) → DifferentialForm I M 2),
      (∀ i, ∀ᶠ y in 𝓝 p, β i y = radialHeatCoefficientSection g p 1 (b i) y) →
      ∑ i, b.coord i (dStar3 g o (β i) p) = 0) :
    IntegrableOn (fun t : ℝ => ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      signedHeatTrace (evenSigEigenvalue g o) t) (Ioi 0) := by
  obtain ⟨-, -, -, ⟨c, hc, hgap⟩, ⟨σ, -, hσ⟩⟩ := evenSigEigenvalue_spec g o
  exact integrableOn_spectralEtaZero_integrand _ hc hgap hσ
    (signedHeatTrace_evenSigEigenvalue_isBigO_rpow_neg_of_c1 g o hc₁) (by norm_num)

/-- **B06 boundary term (assuming `c₁`).** On the half-cylinder `[0, ∞) × Y` with the APS
condition, `∫ tr[K_t − K_t^adj] → −η̄_even(Y)` as `t → 0⁺`, with no remaining small-time
hypothesis on the spectrum. -/
theorem tendsto_integral_apsCylinderTraceDensity_of_c1
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (hc₁ : ∀ p : M,
      ∀ (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))) ℝ
        (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))
      (β : Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)) → DifferentialForm I M 2),
      (∀ i, ∀ᶠ y in 𝓝 p, β i y = radialHeatCoefficientSection g p 1 (b i) y) →
      ∑ i, b.coord i (dStar3 g o (β i) p) = 0) :
    Tendsto (fun t => ((∫ p, apsCylinderTraceDensity g o t p ∂halfCylinderMeasure g : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-reducedEtaEven g o)) :=
  tendsto_integral_apsCylinderTraceDensity g o
    (signedHeatTrace_evenSigEigenvalue_isBigO_rpow_neg_of_c1 g o hc₁) (by norm_num)

end EtaEvenSmallTime

end IndexTheory
