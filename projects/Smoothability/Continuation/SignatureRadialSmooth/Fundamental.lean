import Continuation.SignatureRadialSmooth.RadialFamily

/-! The original chosen radial section has jointly smooth fundamental coordinates. -/
noncomputable section
open Bundle Manifold Set Filter Metric Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open Exponential NormalCoordinates DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

/-- One jointly smooth fundamental operator represents the unchanged chosen radial sections
for every initial vector, with invertibility throughout the original open time interval. -/
theorem exists_contDiffOn_radial_transport_fundamental
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ Φ : E → ℝ → E →L[ℝ] E,
      ContDiffOn ℝ ∞ (uncurry Φ) (ball (0 : E) (radialRadius g p) ×ˢ Ioo (-1 : ℝ) 2) ∧
      (∀ v, ‖v‖ < radialRadius g p → Φ v 0 = ContinuousLinearMap.id ℝ E) ∧
      (∀ v, ‖v‖ < radialRadius g p → ∀ t ∈ Ioo (-1 : ℝ) 2, (Φ v t).IsInvertible) ∧
      ∀ (v : E) (hv : ‖v‖ < radialRadius g p) (η : TangentSpace I p),
        ∀ t ∈ Ioo (-1 : ℝ) 2,
          radialParallelTransportSection g p (v := v) hv η t =
            (trivializationAt E (TangentSpace I) p).symmL ℝ (expMap g p (t • v))
              (Φ v t ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p η)) := by
  let : T2Space M := gauss_t2Space_base I
  let e := trivializationAt E (TangentSpace I) p
  let γ : E → ℝ → M := fun v t => expMap g p (t • v)
  let U := ball (0 : E) (radialRadius g p)
  let J := Ioo (-1 : ℝ) 2
  have h₀ : (0 : ℝ) ∈ J := ⟨by norm_num, by norm_num⟩
  have hcov : (LeviCivita g).ContMDiffCovariantDerivative ∞ :=
    ⟨leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g isOpen_univ⟩
  have hγ : ContMDiffOn 𝓘(ℝ, E × ℝ) I ∞ (uncurry γ) (U ×ˢ J) :=
    radialCurve_joint_contMDiffOn g p
  have he : MapsTo (uncurry γ) (U ×ˢ J) e.baseSet := by
    rintro ⟨v, t⟩ ⟨hv, ht⟩
    have hv' : ‖v‖ < radialRadius g p := by simpa only [U, mem_ball, dist_zero_right] using hv
    change expMap g p (t • v) ∈ (trivializationAt E (TangentSpace I) p).baseSet
    rw [DifferentialGeometry.Tensor.Coordinates.trivializationAt_baseSet_eq_chartAt_source]
    exact radialCurve_mem_chartAt_source_of_lt_radialRadius g p (v := v) hv'
      ⟨ht.1.le, ht.2.le⟩
  obtain ⟨Φ, hΦ, hΦ₀, hinv, -, hlift, hpar⟩ :=
    (LeviCivita g).exists_contDiffOn_chart_parallel_fundamental hcov e isOpen_ball h₀ hγ he
  refine ⟨Φ, hΦ, ?_, ?_, ?_⟩
  · intro v hv
    exact hΦ₀ v (by simpa only [U, mem_ball, dist_zero_right] using hv)
  · intro v hv t ht
    exact hinv v (by simpa only [U, mem_ball, dist_zero_right] using hv) t ht
  · intro v hv η
    have hvU : v ∈ U := by simpa only [U, mem_ball, dist_zero_right] using hv
    let z : E := e.continuousLinearMapAt ℝ p η
    let Z := radialParallelTransportSection g p (v := v) hv η
    let W : ∀ t, TangentSpace I (γ v t) := fun t => e.symmL ℝ (γ v t) (Φ v t z)
    have hsub : J ⊆ Icc (-1 : ℝ) 2 := fun _ ht => ⟨ht.1.le, ht.2.le⟩
    have hZ := radialParallelTransportSection_mdifferentiableOn g p (v := v) hv η
    have hpath : ContDiff ℝ ∞ (fun t : ℝ => ((v, t), z)) :=
      (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
    have hW : MDifferentiableOn 𝓘(ℝ) I.tangent
        (fun t => (⟨γ v t, W t⟩ : TangentBundle I M)) J :=
      (hlift.comp hpath.contMDiff.contMDiffOn
        (fun _ ht => ⟨⟨hvU, ht⟩, mem_univ _⟩)).mdifferentiableOn (by simp)
    have hcurve : ContMDiffOn 𝓘(ℝ) I 1 (γ v) J :=
      (hγ.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
        (fun _ ht => ⟨hvU, ht⟩)).of_le (by simp)
    have hi : Z 0 = W 0 := by
      rw [show Z 0 = η from radialParallelTransportSection_initial g p hv η]
      dsimp only [W]
      rw [hΦ₀ v hvU]
      change η = e.symmL ℝ (expMap g p ((0 : ℝ) • v)) z
      have hb : expMap g p (show TangentSpace I p from (0 : ℝ) • v) = p := by
        rw [zero_smul]
        exact expMap_zero g p
      rw [hb]
      exact (e.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' p) η).symm
    exact (LeviCivita g).parallel_section_eq_on_interval_of_local
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g)
      ordConnected_Ioo h₀ hcurve (hZ.mono hsub) hW
      (fun t ht => (LeviCivita g).derivAlongWithin_eq_zero_mono (hZ t (hsub ht)) hsub
        (radialParallelTransportSection_native_parallel g p hv η (hsub ht)))
      (hpar v hvU z) hi

end DifferentialGeometry.Geometry.Riemannian.Variation
