import Continuation.SignatureJointBounds.MetricRegularity
import Continuation.SignatureJointHeatTransport.Source
import Continuation.SignatureCurvaturePotential.All

/-! Compact-family bounds in the original two-form metric for the original heat source. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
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

/-- A jointly smooth two-form family has a uniformly bounded original heat source on every
compact subset of its open parameter-and-point domain, in the original tensor metric. -/
theorem exists_compact_bound_twoForm_heat_source (g : SmoothRiemannianMetric I M)
    {U : Set (P × M)} (hU : IsOpen U)
    {σ : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ A ≥ 0, ∀ z ∈ C,
      let v := rawBundleConnLap g ((LeviCivita g).alternating 2) (σ z.1) z.2 -
        metricTwoFormCurvaturePotential g z.2 (σ z.1 z.2)
      (twoFormMetricData g z.2).inner v v ≤ A := by
  have hΔ := contMDiffOn_rawBundleConnLap_partial g ((LeviCivita g).alternating 2)
    inferInstance hU hσ
  have hK : ContMDiff (IP.prod I)
      (I.prod 𝓘(ℝ, (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : P × M => (⟨z.2, metricTwoFormCurvaturePotential g z.2⟩ :
        TotalSpace ((E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun x => (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
            TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) :=
    (metricTwoFormCurvaturePotential g).contMDiff.comp contMDiff_snd
  have hpot := hK.contMDiffOn.clm_bundle_apply (F₂ := E [⋀^Fin 2]→L[ℝ] ℝ)
    (E₂ := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) hσ
  have hsource := hΔ.add_bundle ((contMDiffOn_const (c := (-1 : ℝ))).smul_totalSpace hpot)
  have hi := contMDiffOn_inner0S_bundle g hsource.alternating_bundle_toMultilinear
    hsource.alternating_bundle_toMultilinear
  obtain ⟨A, hA⟩ := hC.exists_bound_of_continuousOn (hi.continuousOn.mono hCU)
  refine ⟨max A 0, le_max_right _ _, fun z hz => ?_⟩
  have h := (Real.le_norm_self _).trans (hA z hz)
  change inner0S g z.2 2 _ _ ≤ _
  apply le_trans ?_ (le_max_left A 0)
  simpa only [twoFormTensorLinearAt_apply, twoFormTensorAt, neg_one_smul,
    sub_eq_add_neg] using h

end IndexTheory
