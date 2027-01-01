import Continuation.SignatureChartTransport.RadialSection

/-! The original radial choice is actual invertible parallel transport on its retained interval. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

private theorem radialSection_native_at (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : @norm E _ v < radialRadius g p)
    (η : TangentSpace I p) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 2) :
    MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun s => (⟨expMap g p (s • v), radialParallelTransportSection g p hv η s⟩ :
        TangentBundle I M)) (Icc (-1 : ℝ) 2) t ∧
      (LeviCivita g).derivAlongWithin (fun s => expMap g p (s • v))
        (radialParallelTransportSection g p hv η) (Icc (-1 : ℝ) 2) t = 0 := by
  have hx := radialCurve_mem_chartAt_source_of_lt_radialRadius g p hv ht
  have hy : extChartAt I p (expMap g p (t • v)) ∈
      interior ((extChartAt I p).target : Set E) := by
    rw [(isOpen_extChartAt_target p).interior_eq]
    exact (extChartAt I p).map_source (by simpa only [extChartAt_source] using hx)
  have hγ := (radialCurve_contMDiffAt2 g p (v : E) t
    (norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p hv ht)).mdifferentiableAt
      (by norm_num : (2 : ℕ∞ω) ≠ 0)
  apply mdifferentiableWithinAt_and_parallel_of_fixed_chart_ode g p
    (γ := fun s => expMap g p (s • v)) (t := t) hx hy hγ
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 2) t ht)
  have heq : chartRepAt (I := I) (fun s => expMap g p (s • v))
      (radialParallelTransportSection g p hv η) 0 =
        fun s => (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ
          (expMap g p (s • v)) (radialParallelTransportSection g p hv η s) := by
    funext s
    simp only [chartRepAt_apply, radialCurve_zero]
  have h := radialParallelTransportSection_ode g p hv η ht
  rw [heq] at h
  exact h

/-- The chosen radial section is differentiable within the whole closed interval. -/
theorem radialParallelTransportSection_mdifferentiableOn
    (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : @norm E _ v < radialRadius g p) (η : TangentSpace I p) :
    MDifferentiableOn 𝓘(ℝ) I.tangent
      (fun s => (⟨expMap g p (s • v), radialParallelTransportSection g p hv η s⟩ :
        TangentBundle I M)) (Icc (-1 : ℝ) 2) :=
  fun _ ht => (radialSection_native_at g p hv η ht).1

/-- The unchanged chosen radial section is parallel for the actual metric connection. -/
theorem radialParallelTransportSection_native_parallel
    (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : @norm E _ v < radialRadius g p) (η : TangentSpace I p)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 2) :
    (LeviCivita g).derivAlongWithin (fun s => expMap g p (s • v))
      (radialParallelTransportSection g p hv η) (Icc (-1 : ℝ) 2) t = 0 :=
  (radialSection_native_at g p hv η ht).2

/-- Actual invertible transport agrees with the original choice on its full retained
interval. Values of the original chosen section outside that interval are unrestricted. -/
theorem radialParallelTransportSection_eq_transport
    (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : @norm E _ v < radialRadius g p) :
    ∃ T : ∀ t, TangentSpace I p ≃L[ℝ] TangentSpace I (expMap g p (t • v)),
      ∀ η, ∀ t ∈ Icc (-1 : ℝ) 2, radialParallelTransportSection g p hv η t = T t η := by
  let γ : ℝ → M := fun s => expMap g p (s • v)
  have hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc (-1 : ℝ) 2) :=
    ((radialCurve_contMDiffOn_two g p v).mono
      (fun _ ht => norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p hv ht)).of_le
        (by norm_num)
  have h₀ : (0 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  obtain ⟨T, hi, hd, hp⟩ :=
    (LeviCivita g).exists_differentiable_parallel_transport_on_Icc_of_local
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) h₀ hγ
  refine ⟨T, fun η => ?_⟩
  apply (LeviCivita g).parallel_section_eq_on_Icc_of_local
    (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) h₀ hγ
    (radialParallelTransportSection_mdifferentiableOn g p hv η) (hd η)
    (fun _ ht => radialParallelTransportSection_native_parallel g p hv η ht) (hp η)
  rw [radialParallelTransportSection_initial]
  exact (hi η).symm

theorem radialParallelTransportSection_add
    (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : @norm E _ v < radialRadius g p)
    (η ζ : TangentSpace I p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radialParallelTransportSection g p hv (η + ζ) t =
      radialParallelTransportSection g p hv η t + radialParallelTransportSection g p hv ζ t := by
  have ht' : t ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨T, hT⟩ := radialParallelTransportSection_eq_transport g p hv
  rw [hT (η + ζ) t ht', hT η t ht', hT ζ t ht', map_add]

theorem radialParallelTransportSection_smul
    (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : @norm E _ v < radialRadius g p)
    (c : ℝ) (η : TangentSpace I p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radialParallelTransportSection g p hv (c • η) t =
      c • radialParallelTransportSection g p hv η t := by
  have ht' : t ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨T, hT⟩ := radialParallelTransportSection_eq_transport g p hv
  rw [hT (c • η) t ht', hT η t ht', map_smul]

theorem radialParallelTransportSection_bijective
    (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : @norm E _ v < radialRadius g p)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 2) :
    Function.Bijective (fun η : TangentSpace I p => radialParallelTransportSection g p hv η t) := by
  obtain ⟨T, hT⟩ := radialParallelTransportSection_eq_transport g p hv
  have h : (fun η : TangentSpace I p => radialParallelTransportSection g p hv η t) = T t :=
    funext fun η => hT η t ht
  rw [h]
  exact (T t).bijective

end DifferentialGeometry.Geometry.Riemannian.Variation
