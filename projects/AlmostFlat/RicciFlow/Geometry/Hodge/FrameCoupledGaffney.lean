/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCovariantPairing
import RicciFlow.Geometry.Hodge.FrameBilinearFamily
/-!
# Actual coupled residual energy identity

The genuine covariant energy of a two-form/scalar pair equals the ordinary
coupled first-order pairing, up to explicit geometric zeroth-order operator
errors and the frame torsion remainder. Exact/coexact orthogonality cancels
both integrated cross terms, for arbitrary smooth tests. Thus a common nonlinear
weight can be used without estimating delta R and d s separately.

All integrals are justified for the actual smooth parallel frame on the compact
manifold. No PDE, torsion derivative or quantitative estimate is assumed.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
variable (g : SmoothRiemannianMetric I M)
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (hD : ∀ i x, D (X i) x = 0)

private theorem ordinary_integrable (R β : DifferentialForm I M 2) :
    Integrable (ordinaryFormPairingDensity g R β) (riemannianVolumeMeasure I M g) :=
  (integrable_normalizedMetric_inner g (exteriorDerivative R) (exteriorDerivative β)).add
    (integrable_normalizedMetric_inner g (codifferential g R) (codifferential g β))

include hframe horth hD in
private theorem single_pairing (R β : DifferentialForm I M 2) (s ζ : DifferentialForm I M 0) :
    (∫ x, covariantFormPairingDensity g D X R β x + covariantFormPairingDensity g D X s ζ x
      ∂riemannianVolumeMeasure I M g) =
    l2Pairing g 3 (exteriorDerivative R) (exteriorDerivative β) +
      l2Pairing g 1 (codifferential g R + exteriorDerivative s)
        (codifferential g β + exteriorDerivative ζ) -
    ∫ x, ordinaryFormPairingDensity g R β x - primeFormPairingDensity g D X R β x +
      formFirstOrderRemainderDensity g X R β x ∂riemannianVolumeMeasure I M g := by
  have hCR := integrable_covariantFormPairingDensity g D X hframe horth hD R β
  have hCs := integrable_covariantFormPairingDensity g D X hframe horth hD s ζ
  have hP := integrable_primeFormPairingDensity g D X hframe horth hD R β
  have hO := ordinary_integrable g R β
  have hB := integrable_formFirstOrderRemainderDensity g X R β
  have hp := integral_primePairing_eq_covariant_add_remainder g D X hframe horth hD R β
  have ho : (∫ x, ordinaryFormPairingDensity g R β x ∂riemannianVolumeMeasure I M g) =
      l2Pairing g 3 (exteriorDerivative R) (exteriorDerivative β) +
        l2Pairing g 1 (codifferential g R) (codifferential g β) := by
    rw [l2Pairing_apply, l2Pairing_apply, ← integral_add
      (integrable_normalizedMetric_inner g _ _) (integrable_normalizedMetric_inner g _ _)]
    rfl
  have hs : (∫ x, covariantFormPairingDensity g D X s ζ x ∂riemannianVolumeMeasure I M g) =
      l2Pairing g 1 (exteriorDerivative s) (exteriorDerivative ζ) := by
    simp only [covariantFormPairingDensity_zero g D X hframe horth hD, l2Pairing_apply]
  have he := integral_add (hO.sub hP) hB
  change (∫ x, ordinaryFormPairingDensity g R β x - primeFormPairingDensity g D X R β x +
    formFirstOrderRemainderDensity g X R β x ∂riemannianVolumeMeasure I M g) = _ at he
  simp only [Pi.sub_apply] at he
  have hd := integral_sub hO hP
  change (∫ x, ordinaryFormPairingDensity g R β x - primeFormPairingDensity g D X R β x
    ∂riemannianVolumeMeasure I M g) = _ at hd
  rw [integral_add hCR hCs, he, hd, ho, hs,
    l2Pairing_codifferential_add_exteriorDerivative]
  change _ = (∫ x, covariantFormPairingDensity g D X R β x
    ∂riemannianVolumeMeasure I M g) + _ at hp
  linarith

include hframe horth hD in
/-- The actual coupled first-order energy identity, with no derivative on the torsion error. -/
theorem integral_coupled_covariant_pairing
    (R β : σ → DifferentialForm I M 2) (s ζ : σ → DifferentialForm I M 0) :
    (∫ x, ∑ a, (covariantFormPairingDensity g D X (R a) (β a) x +
      covariantFormPairingDensity g D X (s a) (ζ a) x) ∂riemannianVolumeMeasure I M g) =
    (∑ a, (l2Pairing g 3 (exteriorDerivative (R a)) (exteriorDerivative (β a)) +
      l2Pairing g 1 (codifferential g (R a) + exteriorDerivative (s a))
        (codifferential g (β a) + exteriorDerivative (ζ a)))) -
    ∫ x, ∑ a, (ordinaryFormPairingDensity g (R a) (β a) x -
      primeFormPairingDensity g D X (R a) (β a) x +
      formFirstOrderRemainderDensity g X (R a) (β a) x) ∂riemannianVolumeMeasure I M g := by
  have hleft := integral_finsetSum Finset.univ (fun a _ =>
    (integrable_covariantFormPairingDensity g D X hframe horth hD (R a) (β a)).add
      (integrable_covariantFormPairingDensity g D X hframe horth hD (s a) (ζ a)))
  simp only [Pi.add_apply] at hleft
  rw [hleft]
  have hright := integral_finsetSum Finset.univ (fun a _ =>
    ((ordinary_integrable g (R a) (β a)).sub
      (integrable_primeFormPairingDensity g D X hframe horth hD (R a) (β a))).add
      (integrable_formFirstOrderRemainderDensity g X (R a) (β a)))
  simp only [Pi.add_apply, Pi.sub_apply] at hright
  rw [hright]
  simp_rw [single_pairing g D X hframe horth hD]
  rw [Finset.sum_sub_distrib]
end DifferentialGeometry.Geometry.Hodge.Frame
