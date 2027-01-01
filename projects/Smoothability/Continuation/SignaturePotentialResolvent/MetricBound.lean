import Continuation.SignatureInputMetric.CompactDisk
import Continuation.SignatureCurvatureAction.SmoothAction

/-! Uniform bounds for smooth endomorphisms in the actual two-form tensor metric. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private local instance twoFormFiberFiniteDimensional (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- Compactness bounds every smooth two-form bundle endomorphism in the original ordered
metric, with one constant for all base points and all actual fiber inputs. -/
theorem exists_uniform_twoFormMetric_endomorphism_bound (g : SmoothRiemannianMetric I M)
    (A : ContMDiffSection I ((E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ) ∞
      (fun x : M => (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)) :
    ∃ C ≥ 0, ∀ (x : M) (v : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      (twoFormMetricData g x).inner (A x v) (A x v) ≤ C * (twoFormMetricData g x).inner v v := by
  let F := E [⋀^Fin 2]→L[ℝ] ℝ
  let V := fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ
  let q := fun z : TotalSpace F V => (twoFormMetricData g z.proj).inner z.2 z.2
  have hq : Continuous q := continuous_twoFormMetric_self_totalSpace g
  have hEnd : Continuous (fun z : TotalSpace F V =>
      TotalSpace.mk' (F →L[ℝ] F) (E := fun x => V x →L[ℝ] V x) z.proj (A z.proj)) :=
    A.contMDiff.continuous.comp (FiberBundle.continuous_proj F V)
  have he : Continuous (fun z : TotalSpace F V =>
      TotalSpace.mk' F (E := V) z.proj (A z.proj z.2)) :=
    Continuous.clm_bundle_apply (𝕜 := ℝ) (F₁ := F) (F₂ := F) (E₁ := V) (E₂ := V)
      (b := fun z : TotalSpace F V => z.proj) hEnd continuous_id
  have henergy : Continuous (fun z : TotalSpace F V =>
      (twoFormMetricData g z.proj).inner (A z.proj z.2) (A z.proj z.2)) := hq.comp he
  obtain ⟨C, hC⟩ := ((isCompact_twoFormMetric_sublevel g 1).image henergy).bddAbove
  have hscale (x : M) (c : ℝ) (v : V x) :
      (twoFormMetricData g x).inner (c • v) (c • v) =
        c ^ 2 * (twoFormMetricData g x).inner v v := by
    simp only [MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x v
  by_cases hv : v = 0
  · subst v
    simp only [map_zero, MetricFiberData.inner, mul_zero]
    exact le_rfl
  · let a := Real.sqrt ((twoFormMetricData g x).inner v v)
    have ha : 0 < a := Real.sqrt_pos.2 ((twoFormMetricData g x).inner_pos_of_ne_zero hv)
    have hasq : a ^ 2 = (twoFormMetricData g x).inner v v :=
      Real.sq_sqrt ((twoFormMetricData g x).inner_nonneg v)
    let w : V x := a⁻¹ • v
    have hw : (twoFormMetricData g x).inner w w ≤ 1 := by
      rw [hscale, ← hasq]
      simp only [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 ha.ne')]
      exact le_rfl
    have hb0 : (twoFormMetricData g x).inner (A x w) (A x w) ≤ C :=
      hC ⟨TotalSpace.mk' F (E := V) x w, hw, rfl⟩
    have hb := hb0.trans (le_max_left C 0)
    have hrecover : a • w = v := by
      simp only [w, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    have h := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
    rw [← hscale, ← map_smul, hrecover, hasq] at h
    simpa only [mul_comm] using h

end IndexTheory
