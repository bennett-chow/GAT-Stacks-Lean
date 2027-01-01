import Continuation.SignatureRadialSection.SpatialSection

/-! Original spatial transport linear map and inverse, with both inverse laws. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open Exponential NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

theorem radialTransportSection_linear_add
    (g : SmoothRiemannianMetric I M) (p : M)
    (u w : TangentSpace I p) (y : M) :
    radialTransportSection g p (u + w) y =
      radialTransportSection g p u y + radialTransportSection g p w y := by
  classical
  by_cases hy : y ∈ radialTransportSectionDomain (I := I) g p
  · rw [radialTransportSection]
    have hcond : y ∈ (normalChartAt (I := I) g p).source ∧
        ‖normalChartAt (I := I) g p y‖ < radialRadius (I := I) g p := by
      simpa [radialTransportSectionDomain] using hy
    simp_rw [radialTransportSection, dite_eq_left hcond]
    exact radialParallelTransportSection_add (I := I) g p hcond.2 u w (t := 1)
      ⟨by norm_num, by norm_num⟩
  · have hnot : ¬(y ∈ (normalChartAt (I := I) g p).source ∧
        ‖normalChartAt (I := I) g p y‖ < radialRadius (I := I) g p) := by
      simpa [radialTransportSectionDomain] using hy
    simp_rw [radialTransportSection, dite_eq_right hnot]
    simp

theorem radialTransportSection_linear_smul
    (g : SmoothRiemannianMetric I M) (p : M)
    (c : ℝ) (u : TangentSpace I p) (y : M) :
    radialTransportSection g p (c • u) y = c • radialTransportSection g p u y := by
  classical
  by_cases hy : y ∈ radialTransportSectionDomain (I := I) g p
  · rw [radialTransportSection]
    have hcond : y ∈ (normalChartAt (I := I) g p).source ∧
        ‖normalChartAt (I := I) g p y‖ < radialRadius (I := I) g p := by
      simpa [radialTransportSectionDomain] using hy
    simp_rw [radialTransportSection, dite_eq_left hcond]
    exact radialParallelTransportSection_smul (I := I) g p hcond.2 c u (t := 1)
      ⟨by norm_num, by norm_num⟩
  · have hnot : ¬(y ∈ (normalChartAt (I := I) g p).source ∧
        ‖normalChartAt (I := I) g p y‖ < radialRadius (I := I) g p) := by
      simpa [radialTransportSectionDomain] using hy
    simp_rw [radialTransportSection, dite_eq_right hnot]
    simp

theorem radialTransportSection_injective
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p) :
    Function.Injective (fun v : TangentSpace I p => radialTransportSection g p v y) := by
  classical
  have hcond : y ∈ (normalChartAt g p).source ∧
      ‖normalChartAt g p y‖ < radialRadius g p := hy
  let v : TangentSpace I p := (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm
    (normalChartAt g p y)
  have hv : @norm E _ v < radialRadius g p := hcond.2
  have hi := (radialParallelTransportSection_bijective g p hv
    (t := 1) ⟨by norm_num, by norm_num⟩).1
  intro u w h
  apply hi
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) (expMap g p ((1 : ℝ) • v))).injective
  have h' := congrArg (tangentSpaceModelContinuousLinearEquiv (I := I) y) h
  simpa only [radialTransportSection, dite_eq_left hcond,
    ContinuousLinearEquiv.apply_symm_apply] using h' 

private local instance tangentSpaceFiniteDimensional (x : M) :
    FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)

noncomputable def radialTransportLinearMapAt (g : SmoothRiemannianMetric I M) (p y : M) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I y :=
  { toFun := fun v => radialTransportSection g p v y
    map_add' := by
      intro a b
      exact radialTransportSection_linear_add (I := I) g p a b y
    map_smul' := by
      intro a b
      exact radialTransportSection_linear_smul (I := I) g p a b y }

theorem radialTransportLinearMapAt_surjective
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    Function.Surjective (radialTransportLinearMapAt g p y) := by
  have hT := radialTransportSection_injective (I := I) g p y hy
  with_unfolding_all
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℝ) (V := E) (V₂ := E) rfl).mp hT

noncomputable def radialTransportInverseAt
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    TangentSpace I y →L[ℝ] TangentSpace I p :=
  let T : TangentSpace I p →ₗ[ℝ] TangentSpace I y := radialTransportLinearMapAt g p y
  let hT : Function.Injective T := by
    intro a b hab
    change radialTransportSection (I := I) g p a y =
      radialTransportSection (I := I) g p b y at hab
    exact radialTransportSection_injective (I := I) g p y hy hab
  let hsurj : Function.Surjective T :=
    radialTransportLinearMapAt_surjective (I := I) g p y hy
  let e : TangentSpace I p ≃ₗ[ℝ] TangentSpace I y := LinearEquiv.ofBijective T ⟨hT, hsurj⟩
  (e.symm.toContinuousLinearEquiv).toContinuousLinearMap

@[simp] theorem radialTransportInverseAt_apply
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) (v : TangentSpace I y) :
    radialTransportInverseAt g p y hy v =
      (LinearEquiv.ofBijective (radialTransportLinearMapAt g p y)
        (by
          have hT : Function.Injective (radialTransportLinearMapAt g p y) := by
            intro a b hab
            exact radialTransportSection_injective (I := I) g p y hy hab
          have hsurj : Function.Surjective (radialTransportLinearMapAt g p y) :=
            radialTransportLinearMapAt_surjective (I := I) g p y hy
          exact ⟨hT, hsurj⟩)).symm v := by
  rfl

theorem radialTransportInverseAt_left_inverse
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) (v : TangentSpace I p) :
    radialTransportInverseAt g p y hy (radialTransportLinearMapAt g p y v) = v := by
  rw [radialTransportInverseAt_apply]
  exact (LinearEquiv.ofBijective (radialTransportLinearMapAt g p y) (by
    have hT : Function.Injective (radialTransportLinearMapAt g p y) := by
      intro a b hab
      exact radialTransportSection_injective (I := I) g p y hy hab
    have hsurj : Function.Surjective (radialTransportLinearMapAt g p y) :=
      radialTransportLinearMapAt_surjective (I := I) g p y hy
    exact ⟨hT, hsurj⟩)).symm_apply_apply v

/-- The original inverse is also a right inverse on the original radial domain. -/
theorem radialTransportInverseAt_right_inverse
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p) (v : TangentSpace I y) :
    radialTransportLinearMapAt g p y (radialTransportInverseAt g p y hy v) = v := by
  obtain ⟨w, rfl⟩ := radialTransportLinearMapAt_surjective g p y hy v
  rw [radialTransportInverseAt_left_inverse]

end DifferentialGeometry.Geometry.Riemannian.Variation
