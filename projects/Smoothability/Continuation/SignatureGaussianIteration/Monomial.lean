import Continuation.SignatureGaussianIteration.CompactBounds
import Continuation.SignatureJointBounds.MetricRegularity
import Continuation.SignatureCurvaturePotential.All

/-! Uniform Gaussian bounds for finite powers of the original two-form heat operator. -/
noncomputable section
open Bundle Set TauCeti.Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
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

private theorem gaussian_scale_sq (d : ℝ) (N j : ℕ) {t : ℝ} (ht : 0 < t) :
    (-((4 * Real.pi * t) ^ (-d / 2) * t ^ N)) ^ 2 / t ^ (4 * j) =
      (4 * Real.pi) ^ (-d) * t ^ (2 * N - d - 4 * j) := by
  have hbase : ((4 * Real.pi * t) ^ (-d / 2)) ^ 2 =
      (4 * Real.pi) ^ (-d) * t ^ (-d) := by
    rw [← Real.rpow_mul_natCast (by positivity),
      show -d / 2 * (2 : ℕ) = -d by ring, Real.mul_rpow (by positivity) ht.le]
  rw [neg_sq, mul_pow, hbase, ← pow_mul]
  calc
    _ = (4 * Real.pi) ^ (-d) * (t ^ (-d) * t ^ (N * 2) / t ^ (4 * j)) := by ring
    _ = _ := by
      rw [← Real.rpow_natCast t (N * 2), ← Real.rpow_natCast t (4 * j),
        ← Real.rpow_add ht, ← Real.rpow_sub ht]
      congr 2
      push_cast
      ring

/-- The original Gaussian monomial has a single compact-family bound for all initial time
powers and each prescribed finite collection of heat-operator powers, with exact dimensional
scaling. Negative time exponents are allowed; no artificial order lower bound is imposed. -/
theorem exists_compact_bound_iterate_twoFormHeatOperator_gaussian_monomial
    (g : SmoothRiemannianMetric I M)
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    {σ : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2 (σ z.1 z.2)) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U) (r : ℕ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ z ∈ U, g.inner z.2 (mgradient I (e z.1) z.2) (mgradient I (e z.1) z.2) =
      2 * e z.1 z.2) →
    let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
      (metricTwoFormCurvaturePotential g) x (ψ x)
    ∃ A ≥ 0, ∀ N : ℕ, ∀ z ∈ C, 0 < τ z.1 → ∀ j ≤ r,
      let v := ((L^[j]) (fun x =>
        -((4 * Real.pi * τ z.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) * τ z.1 ^ N) •
          (Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x))) z.2
      (twoFormMetricData g z.2).inner v v ≤ A *
        τ z.1 ^ (2 * N - (Module.finrank ℝ E : ℝ) - 4 * j) * Real.exp (-e z.1 z.2 / τ z.1) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro heik
  obtain ⟨B, hB, hbound⟩ := exists_compact_gaussian_bound_iterate_twoFormHeatOperator
    g hU he hτ hσ hC hCU r heik
  refine ⟨(4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * B,
    mul_nonneg (Real.rpow_nonneg (by positivity) _) hB, fun N z hz ht j hj => ?_⟩
  let cov := (LeviCivita g).alternating 2
  let K := metricTwoFormCurvaturePotential g
  let L := fun ψ x => rawBundleConnLap g cov ψ x - K x (ψ x)
  let V : Set M := {x | (z.1, x) ∈ U}
  have hV : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
  have heV : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (e z.1) V :=
    he.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hsV : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) x (σ z.1 x)) V :=
    hσ.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hG : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x => Real.exp (-e z.1 x / (2 * τ z.1))) V :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn (heV.neg.div_const (2 * τ z.1))
  let c := -((4 * Real.pi * τ z.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) * τ z.1 ^ N)
  let v := ((L^[j]) (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2
  have hsc := bundleLaplacian_sub_potential_iterate_const_smul g cov K K.contMDiff
    hV (hG.smul_totalSpace hsV) c j (hCU hz)
  have hsmul (a : ℝ) : (twoFormMetricData g z.2).inner (a • v) (a • v) =
      a ^ 2 * (twoFormMetricData g z.2).inner v v := by
    simp only [MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hb := hbound z hz ht.ne' j hj
  change (twoFormMetricData g z.2).inner (τ z.1 ^ (2 * j) • v)
    (τ z.1 ^ (2 * j) • v) ≤ _ at hb
  rw [hsmul, ← pow_mul, show (2 * j) * 2 = 4 * j by omega] at hb
  have hn : (twoFormMetricData g z.2).inner v v ≤
      B * Real.exp (-e z.1 z.2 / τ z.1) / τ z.1 ^ (4 * j) :=
    (le_div_iff₀ (pow_pos ht (4 * j))).mpr (by simpa only [mul_comm] using hb)
  have h := mul_le_mul_of_nonneg_left hn (sq_nonneg c)
  change (twoFormMetricData g z.2).inner _ _ ≤ _
  rw [hsc, hsmul]
  calc
    c ^ 2 * (twoFormMetricData g z.2).inner v v ≤
        c ^ 2 * (B * Real.exp (-e z.1 z.2 / τ z.1) / τ z.1 ^ (4 * j)) := h
    _ = (c ^ 2 / τ z.1 ^ (4 * j)) * B * Real.exp (-e z.1 z.2 / τ z.1) := by ring
    _ = _ := by
      dsimp only [c]
      rw [gaussian_scale_sq _ _ _ ht]
      ring

end IndexTheory
