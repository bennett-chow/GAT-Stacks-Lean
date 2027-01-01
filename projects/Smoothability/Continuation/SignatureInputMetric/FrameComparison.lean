import Continuation.SignatureInputMetric.QuadraticBound
import Continuation.SignatureJointBounds.MetricRegularity
import Continuation.SignatureCurvatureOperator.Endomorphism
import Continuation.SignatureCurvaturePotential.InnerRegularity
import Continuation.SignatureJointHeatTransport.Source
import Mathlib.Analysis.Real.Sqrt

/-! Uniform comparison with the actual tensor metric in a genuine two-form bundle chart. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The original two-form tensor metric uniformly controls the model norm in every genuine
smooth bundle chart over a compact subset of its base domain. -/
theorem exists_compact_twoForm_chart_metric_lower_bound (g : SmoothRiemannianMetric I M)
    (f : Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {C : Set M} (hC : IsCompact C) (hCf : C ⊆ f.baseSet) :
    ∃ b > 0, ∀ x ∈ C, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ,
      b * ‖a‖ ^ 2 ≤ (twoFormMetricData g x).inner (f.symmL ℝ x a) (f.symmL ℝ x a) := by
  let q := fun x a => (twoFormMetricData g x).inner (f.symmL ℝ x a) (f.symmL ℝ x a)
  apply exists_uniform_quadratic_norm_lower_bound hC q
  · have hf : ContMDiffOn (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
        (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z : M × (E [⋀^Fin 2]→L[ℝ] ℝ) =>
          TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
            (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
            z.1 (f.symmL ℝ z.1 z.2)) f.target := by
      apply f.contMDiffOn_symm.congr
      intro z hz
      rw [← f.mk_symm (f.mem_target.mp hz), ← f.symmL_apply (R := ℝ) (f.mem_target.mp hz)]
    have hi := contMDiffOn_inner0S_bundle g hf.alternating_bundle_toMultilinear
      hf.alternating_bundle_toMultilinear
    exact hi.continuousOn.mono (fun z hz => f.mem_target.mpr (hCf hz.1))
  · intro x hx a ha
    apply (twoFormMetricData g x).inner_pos_of_ne_zero
    intro h
    have he := f.continuousLinearMapAt_symmL (R := ℝ) (hCf hx) a
    rw [h, map_zero] at he
    exact ha he.symm
  · intro x _ r a
    simp only [q, map_smul, MetricFiberData.inner, LinearMap.smul_apply,
      smul_eq_mul]
    ring

/-- Unit inputs for the original two-form tensor metric lie in one fixed model ball over
any compact subset of a genuine smooth bundle chart. The chart map and metric are unchanged. -/
theorem exists_compact_twoForm_unit_chart_bound (g : SmoothRiemannianMetric I M)
    (f : Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {C : Set M} (hC : IsCompact C) (hCf : C ⊆ f.baseSet) :
    ∃ R > 0, ∀ x ∈ C, ∀ v : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (twoFormMetricData g x).inner v v ≤ 1 → ‖f.continuousLinearMapAt ℝ x v‖ ≤ R := by
  obtain ⟨b, hb, h⟩ := exists_compact_twoForm_chart_metric_lower_bound g f hC hCf
  refine ⟨Real.sqrt (1 / b), Real.sqrt_pos.2 (one_div_pos.mpr hb), ?_⟩
  intro x hx v hv
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hb).mpr
  have he := h x hx (f.continuousLinearMapAt ℝ x v)
  rw [f.symmL_continuousLinearMapAt (hCf hx)] at he
  calc
    _ ≤ (twoFormMetricData g x).inner v v := by simpa only [mul_comm] using he
    _ ≤ 1 := hv

/-- Every real sublevel of the original tensor metric has a uniform coordinate bound on
a compact subset of a genuine two-form bundle chart, including empty negative sublevels. -/
theorem exists_compact_twoForm_sublevel_chart_bound (g : SmoothRiemannianMetric I M)
    (f : Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {C : Set M} (hC : IsCompact C) (hCf : C ⊆ f.baseSet)
    (r : ℝ) :
    ∃ R ≥ 0, ∀ x ∈ C, ∀ v : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (twoFormMetricData g x).inner v v ≤ r → ‖f.continuousLinearMapAt ℝ x v‖ ≤ R := by
  obtain ⟨b, hb, h⟩ := exists_compact_twoForm_chart_metric_lower_bound g f hC hCf
  refine ⟨Real.sqrt (max r 0 / b), Real.sqrt_nonneg _, ?_⟩
  intro x hx v hv
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hb).mpr
  have he := h x hx (f.continuousLinearMapAt ℝ x v)
  rw [f.symmL_continuousLinearMapAt (hCf hx)] at he
  calc
    _ ≤ (twoFormMetricData g x).inner v v := by simpa only [mul_comm] using he
    _ ≤ r := hv
    _ ≤ max r 0 := le_max_left _ _

end IndexTheory
