import Continuation.SignatureResidualIteration.OffDiagonal

/-! Uniform-time off-diagonal estimates for the original two-form residual. -/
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

/-- The complete finite Gaussian residual and any prescribed finite range of original
heat-operator powers decay at every real time order on compact positive-phase families.
This applies in every finite dimension and needs no coefficient transport recurrence. -/
theorem exists_compact_time_bound_iterate_twoFormHeatOperator_residual_offDiagonal
    (g : SmoothRiemannianMetric I M)
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    {a : ℕ → P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (N : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2 (a k z.1 z.2)) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (hpos : ∀ z ∈ C, 0 < e z.1 z.2) (r : ℕ) (b T₀ : ℝ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ z ∈ U, g.inner z.2 (mgradient I (e z.1) z.2) (mgradient I (e z.1) z.2) =
      2 * e z.1 z.2) →
    let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
      (metricTwoFormCurvaturePotential g) x (ψ x)
    let Q := fun p u => bundleGaussianPolynomial (Module.finrank ℝ E) (e p)
      (fun k => a k p) N u
    let R := fun p t x => deriv (fun u => Q p u x) t - L (Q p t) x
    ∃ A ≥ 0, ∀ z ∈ C, ∀ t ∈ Ioc 0 T₀, ∀ j ≤ r,
      let v := ((L^[j]) (R z.1 t)) z.2
      (twoFormMetricData g z.2).inner v v ≤ A * t ^ b := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro heik
  let U' : Set ((P × ℝ) × M) := {z | (z.1.1, z.2) ∈ U}
  let F : (P × M) × ℝ → (P × ℝ) × M := fun z => ((z.1.1, z.2), z.1.2)
  let C' := F '' (C ×ˢ Icc 0 T₀)
  have hU' : IsOpen U' := hU.preimage (continuous_fst.fst.prodMk continuous_snd)
  have hC' : IsCompact C' := (hC.prod isCompact_Icc).image
    ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)
  have hsub : C' ⊆ U' := by
    rintro _ ⟨z, hz, rfl⟩
    exact hCU hz.1
  have he' : ContMDiffOn ((IP.prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z => e z.1.1 z.2) U' :=
    he.comp (contMDiff_fst.fst.prodMk contMDiff_snd).contMDiffOn (fun _ hz => hz)
  have ht' : ContMDiffOn ((IP.prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z => z.1.2) U' := contMDiff_fst.snd.contMDiffOn
  have ha' (k : ℕ) (hk : k ≤ N) :
      ContMDiffOn ((IP.prod 𝓘(ℝ, ℝ)).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
          (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2 (a k z.1.1 z.2)) U' :=
    (ha k hk).comp (contMDiff_fst.fst.prodMk contMDiff_snd).contMDiffOn (fun _ hz => hz)
  obtain ⟨A, hA, hbound⟩ := exists_compact_bound_iterate_twoFormHeatOperator_residual_offDiagonal
    g hU' (e := fun p => e p.1) (τ := Prod.snd) he' ht'
    (a := fun k p => a k p.1) N ha' hC' hsub
    (by rintro _ ⟨z, hz, rfl⟩; exact hpos z.1 hz.1) r b T₀
    (fun z hz => heik (z.1.1, z.2) hz)
  refine ⟨A, hA, fun z hz t ht j hj => ?_⟩
  exact hbound ((z.1, t), z.2) ⟨(z, t), ⟨hz, ht.1.le, ht.2⟩, rfl⟩ ht j hj

end IndexTheory
