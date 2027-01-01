import Continuation.SignatureGaussianIteration.Monomial
import Continuation.DiracGaussianResidual.Residual
import Continuation.SignatureResidualIteration.Rescaling
import Continuation.SignatureJointBounds.MetricRegularity
import Continuation.SignatureCurvaturePotential.All

/-! Sharp compact-family graph bounds for a transported original Gaussian residual. -/
noncomputable section
open Bundle Set TauCeti.Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- When the actual coefficients solve the covariant transport recurrence, each finite
power of the original residual has the sharp Gaussian time exponent. Compactness and joint
smoothness supply the bound; the caller supplies no residual or operator estimate. -/
theorem exists_compact_bound_iterate_twoFormHeatOperator_residual_of_transport
    (g : SmoothRiemannianMetric I M)
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    {a : ℕ → P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (N : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2 (a k z.1 z.2)) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U) (r : ℕ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ z ∈ U, g.inner z.2 (mgradient I (e z.1) z.2) (mgradient I (e z.1) z.2) =
      2 * e z.1 z.2) →
    (∀ z ∈ U, ∀ k ≤ N,
      ((LeviCivita g).alternating 2) (a k z.1) z.2 (mgradient I (e z.1) z.2) +
        ((k : ℝ) + (laplaceBeltrami I (e z.1) z.2 - Module.finrank ℝ E) / 2) •
          a k z.1 z.2 =
        match k with
        | 0 => 0
        | j + 1 => rawBundleConnLap g ((LeviCivita g).alternating 2) (a j z.1) z.2 -
          metricTwoFormCurvaturePotential g z.2 (a j z.1 z.2)) →
    let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
      (metricTwoFormCurvaturePotential g) x (ψ x)
    let Q := fun p u => bundleGaussianPolynomial (Module.finrank ℝ E) (e p)
      (fun k => a k p) N u
    let R := fun p x => deriv (fun u => Q p u x) (τ p) - L (Q p (τ p)) x
    ∃ A ≥ 0, ∀ z ∈ C, 0 < τ z.1 → ∀ j ≤ r,
      let v := ((L^[j]) (R z.1)) z.2
      (twoFormMetricData g z.2).inner v v ≤ A *
        τ z.1 ^ (2 * N - (Module.finrank ℝ E : ℝ) - 4 * j) * Real.exp (-e z.1 z.2 / τ z.1) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro heik htrans
  let cov := (LeviCivita g).alternating 2
  let K := metricTwoFormCurvaturePotential g
  let L := fun ψ x => rawBundleConnLap g cov ψ x - K x (ψ x)
  let Q := fun p u => bundleGaussianPolynomial (Module.finrank ℝ E) (e p)
    (fun k => a k p) N u
  let R := fun p x => deriv (fun u => Q p u x) (τ p) - L (Q p (τ p)) x
  let σ := fun p x => L (a N p) x
  have hσ := contMDiffOn_bundleLaplacian_sub_potential_partial g cov K K.contMDiff
    hU (ha N le_rfl)
  obtain ⟨A, hA, hbound⟩ := exists_compact_bound_iterate_twoFormHeatOperator_gaussian_monomial
    g hU he hτ (σ := σ) hσ hC hCU r heik
  refine ⟨A, hA, fun z hz ht j hj => ?_⟩
  let D : Set M := {x | (z.1, x) ∈ U}
  have hD : IsOpen D := hU.preimage (continuous_const.prodMk continuous_id)
  have heD : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (e z.1) D :=
    he.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hσD : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) x (σ z.1 x)) D :=
    hσ.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  let c := (4 * Real.pi * τ z.1) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let w := fun x => -(c * τ z.1 ^ N) •
    (Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)
  have hG := Real.contDiff_exp.contMDiff.comp_contMDiffOn
    (heD.neg.div_const (2 * τ z.1))
  have hw : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) x (w x)) D :=
    contMDiffOn_const.smul_totalSpace (hG.smul_totalSpace hσD)
  have hwR : ∀ x ∈ D, w x = R z.1 x := by
    intro x hx
    have haD (k : ℕ) (hk : k ≤ N) : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
        (fun y => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
          (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) y (a k z.1 y)) x := by
      have h := (ha k hk).comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun _ hy => hy : MapsTo (fun y => (z.1, y)) D U)
      exact (h.contMDiffAt (hD.mem_nhds hx)).of_le (by simp)
    have h := bundleGaussianPolynomial_residual_of_transport g cov K (Module.finrank ℝ E)
      (e z.1) (fun k => a k z.1) N
      ((heD.contMDiffAt (hD.mem_nhds hx)).of_le (by simp)) haD
      (heik (z.1, x) hx) (htrans (z.1, x) hx) ht
    change w x = R z.1 x
    rw [show R z.1 x = _ from h]
    dsimp only [w, c, σ, L, cov, K]
    rw [smul_smul]
    congr 1
    ring
  have hlocal := bundleLaplacian_sub_potential_iterate_congr_of_eqOn g cov K K.contMDiff
    hD hw hwR j (hCU hz)
  change (twoFormMetricData g z.2).inner (((L^[j]) (R z.1)) z.2)
    (((L^[j]) (R z.1)) z.2) ≤ _
  rw [← hlocal]
  exact hbound N z hz ht j hj

end IndexTheory
