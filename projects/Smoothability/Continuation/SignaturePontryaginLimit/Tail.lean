import Continuation.SignaturePontryaginLimit.ExteriorBasis
import Continuation.SignatureResidualGraphDuhamel.MetricParameter
import Continuation.SignatureUniformCenters.CompactUniform
import Continuation.SignatureJointCoefficients.Coefficients
import Continuation.SignatureInputMetric.FrameComparison

/-! Compact metric bounds for the actual radial diagonal coefficients on bounded input fibers. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

omit [I.Boundaryless] [T2Space M] in
private theorem exists_bound_diagonal_energy (g : SmoothRiemannianMetric I M) {D : Set (M × M)}
    (C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (hC : ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
        (⟨z.2, C z.1.1 z.1.2 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))) {z | (z.1.1, z.2) ∈ D})
    {K : Set M} (hK : IsCompact K) (hKD : ∀ p ∈ K, (p, p) ∈ D) (r : ℝ) :
    ∃ A : ℝ, ∀ p ∈ K, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ r →
      (twoFormMetricData g p).inner (C p a p) (C p a p) ≤ A := by
  have hG := (contMDiffOn_metricExteriorInnerAt_partial
    (IP := I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) g
    (α := fun (ζ : M × (E [⋀^Fin 2]→L[ℝ] ℝ)) x => C ζ.1 ζ.2 x)
    (β := fun (ζ : M × (E [⋀^Fin 2]→L[ℝ] ℝ)) x => C ζ.1 ζ.2 x) hC hC).continuousOn
  have hmap : ContinuousOn (fun ζ : M × (E [⋀^Fin 2]→L[ℝ] ℝ) => (ζ, ζ.1))
      (K ×ˢ Metric.closedBall (0 : E [⋀^Fin 2]→L[ℝ] ℝ) r) :=
    (continuous_id.prodMk continuous_fst).continuousOn
  have hcomp := hG.comp hmap (fun ζ hζ => hKD ζ.1 hζ.1)
  obtain ⟨B, hB⟩ := (hK.prod (isCompact_closedBall (0 : E [⋀^Fin 2]→L[ℝ] ℝ) r))
    |>.exists_bound_of_continuousOn hcomp
  refine ⟨2 * B, fun p hp a ha => ?_⟩
  rw [ordered_twoForm_inner_exterior]
  exact mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans
    (hB (p, a) ⟨hp, mem_closedBall_zero_iff.mpr ha⟩)) (by norm_num)

/-- Every fixed original radial coefficient has uniformly bounded diagonal output energy
over all centers and every input of ordered energy bounded by the given real number. -/
theorem exists_uniform_diagonal_radial_energy_bound [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (j : ℕ) (R : ℝ) :
    ∃ A ≥ 0, ∀ x : M, ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (twoFormMetricData g x).inner a a ≤ R →
      (twoFormMetricData g x).inner (radialHeatCoefficientSection g x j a x)
        (radialHeatCoefficientSection g x j a x) ≤ A := by
  let P := fun (A : ℝ) (x : M) => ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
    (twoFormMetricData g x).inner a a ≤ R →
    (twoFormMetricData g x).inner (radialHeatCoefficientSection g x j a x)
      (radialHeatCoefficientSection g x j a x) ≤ A
  apply exists_uniform_nonneg_of_eventually_monotone P
  · exact fun _ _ _ hAB h a ha => (h a ha).trans hAB
  intro b
  let e := trivializationAt E (TangentSpace I) b
  let f := trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
    (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) b
  obtain ⟨S, hS, hb, hSef, _, _, χ, _, _, _, _, _, _, _, _, hdiag, _, _, _, T, _, _, hC, heq⟩ :=
    exists_joint_radial_twoForm_heat_coefficients g e f
      (mem_baseSet_trivializationAt _ _ b) (mem_baseSet_trivializationAt _ _ b)
  obtain ⟨K, hKn, hKc, hKS⟩ := exists_mem_nhds_isClosed_subset (hS.mem_nhds hb)
  have hKf : K ⊆ f.baseSet := fun _ hx => (hSef (hKS hx)).2
  obtain ⟨r, _, hr⟩ := exists_compact_twoForm_sublevel_chart_bound g f hKc.isCompact hKf R
  let Φ := fun x : M => fun v : E => expMap g x (e.symmL ℝ x v)
  let C := fun x a q => bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
    (metricTwoFormCurvaturePotential g) (Φ x) (fun y => (χ.symm (x, y)).2)
    (DifferentialGeometry.Integral.Measure.normalizedParamDensity g (Φ x)) (T x) a j q
  obtain ⟨A, hA⟩ := exists_bound_diagonal_energy g C (hC j) hKc.isCompact
    (fun x hx => (hdiag x (hKS hx)).1) r
  refine ⟨max A 0, le_max_right _ _, ?_⟩
  filter_upwards [hKn] with x hx
  intro a ha
  let v := f.continuousLinearMapAt ℝ x a
  have he := (heq x (hKS hx) v j).self_of_nhds
  rw [show f.symmL ℝ x v = a from f.symmL_continuousLinearMapAt (hKf hx) a] at he
  have hz := hA x hx v (hr x hx a ha)
  dsimp only [C, Φ] at hz
  rw [he] at hz
  exact hz.trans (le_max_left _ _)

end IndexTheory
