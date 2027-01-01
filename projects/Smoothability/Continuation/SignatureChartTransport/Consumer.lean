import Continuation.SignatureChartTransport.All

/-! Consumers of the actual original chosen radial section, including both closed endpoints. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open Exponential Variation
open scoped Manifold ContDiff Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

example (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    (hv : @norm E _ v < radialRadius g p) :
    Function.Bijective (fun η : TangentSpace I p => radialParallelTransportSection g p hv η (-1)) ∧
      Function.Bijective (fun η : TangentSpace I p => radialParallelTransportSection g p hv η 2) :=
  ⟨radialParallelTransportSection_bijective g p hv ⟨le_rfl, by norm_num⟩,
    radialParallelTransportSection_bijective g p hv ⟨by norm_num, le_rfl⟩⟩

example (g : SmoothRiemannianMetric I M) (p : M) (v η : TangentSpace I p)
    (hv : @norm E _ v < radialRadius g p) (hη : η ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 2) :
    radialParallelTransportSection g p hv η t ≠ 0 := by
  obtain ⟨T, hT⟩ := radialParallelTransportSection_eq_transport g p hv
  rw [hT η t ht]
  exact fun h => hη ((T t).injective (h.trans (map_zero (T t)).symm))

example (g : SmoothRiemannianMetric I M) (p : M) (v η : TangentSpace I p)
    (hv : @norm E _ v < radialRadius g p) :
    radialParallelTransportSection g p hv η 0 = η ∧
      MDifferentiableOn 𝓘(ℝ) I.tangent
        (fun s => (⟨expMap g p (s • v), radialParallelTransportSection g p hv η s⟩ :
          TangentBundle I M)) (Icc (-1 : ℝ) 2) :=
  ⟨radialParallelTransportSection_initial g p hv η,
    radialParallelTransportSection_mdifferentiableOn g p hv η⟩
end

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ))
    (p : Fin 0 → ℝ) :
    ∃ hv : @norm (Fin 0 → ℝ) _ (0 : Fin 0 → ℝ) < radialRadius g p,
      Function.Bijective (fun η : TangentSpace 𝓘(ℝ, Fin 0 → ℝ) p =>
        radialParallelTransportSection g p (v := 0) hv η 2) := by
  have hv : @norm (Fin 0 → ℝ) _ (0 : Fin 0 → ℝ) < radialRadius g p := by
    simpa only [norm_zero] using radialRadius_pos g p
  exact ⟨hv, radialParallelTransportSection_bijective g p hv ⟨by norm_num, le_rfl⟩⟩
