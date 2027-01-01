import Continuation.SignatureNormalChart.Radius

/-! Original radial curves and radius, with the original model norm. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
open Geodesic Exponential NormalCoordinates AlongCurve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

lemma radialCurve_contMDiffAt2
    (g : SmoothRiemannianMetric I M) (p : M) (a : E) (t₀ : ℝ)
    (ht₀ : ‖t₀ • a‖ < expMapC2Radius g p) :
    ContMDiffAt 𝓘(ℝ, ℝ) I 2
      (fun u : ℝ => expMap g p (show TangentSpace I p from u • a)) t₀ :=
  (expMap_contMDiffAt2_of_norm_lt_radius g p ht₀).comp t₀
    (contMDiff_id.smul contMDiff_const).contMDiffAt

namespace Variation

theorem radialCurve_contMDiffOn_two (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 2 (fun s : ℝ => expMap g p (s • v))
      {s : ℝ | @norm E _ (s • v) < expMapC2Radius g p} := by
  intro t ht
  exact (radialCurve_contMDiffAt2 g p (v : E) t ht).contMDiffWithinAt

theorem radialCurve_contMDiffOn_two_Icc (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) (hv : @norm E _ v < expMapC2Radius g p) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 2
      (fun s : ℝ => expMap g p (s • v)) (Icc (0 : ℝ) 1) := by
  let w : E := v
  change ‖w‖ < expMapC2Radius g p at hv
  refine (radialCurve_contMDiffOn_two g p v).mono ?_
  intro s hs
  change ‖s • w‖ < expMapC2Radius g p
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact lt_of_le_of_lt
    ((mul_le_mul_of_nonneg_right hs.2 (norm_nonneg w)).trans_eq (one_mul _)) hv

theorem radialCurve_zero (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) : expMap g p ((0 : ℝ) • v) = p := by
  simpa using expMap_zero g p

theorem radialCurve_velocity (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => expMap g p (s • v)) 0 (1 : ℝ) = v := by
  let : T2Space M := gauss_t2Space_base I
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have heq : (fun s : ℝ => expMap g p (s • v)) =
      TauCeti.Manifold.maximalGeodesic I M p v := by
    funext s
    rw [expMap_smul_eq_maximalGeodesic, maximalGeodesic_eq_native]
  rw [heq]
  have h := (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic
    (I := I) (M := M) p v).hasMFDerivAt_zero
      (TauCeti.Manifold.isOpen_geodesicInterval.mem_nhds
        TauCeti.Manifold.zero_mem_geodesicInterval)
  rw [h.mfderiv]
  exact one_smul ℝ v

theorem radial_curve_hasGeodesicEquationAt (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) (hv : @norm E _ v < expMapC2Radius g p)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasGeodesicEquationAt g (fun s : ℝ => expMap g p (s • v)) t := by
  have heq : (fun s : ℝ => expMap g p (s • v)) = maximalGeodesic g p v :=
    funext fun s => expMap_smul_eq_maximalGeodesic g p v s
  rw [heq]
  exact radial_hasGeodesicEquationAt_of_norm_lt_radius g p hv t
    ⟨by linarith [ht.1], by linarith [ht.2]⟩

def radialRadius (g : SmoothRiemannianMetric I M) (p : M) : ℝ :=
  expMapC2Radius g p / 2

lemma radialRadius_pos (g : SmoothRiemannianMetric I M) (p : M) :
    0 < radialRadius g p := by
  rw [radialRadius]
  exact div_pos (expMapC2Radius_pos g p) (by norm_num)

lemma norm_smul_lt_expMapC2Radius_of_lt_radialRadius (g : SmoothRiemannianMetric I M)
    (p : M) {v : TangentSpace I p} (hv : @norm E _ v < radialRadius g p)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) :
    @norm E _ (s • v) < expMapC2Radius g p := by
  let w : E := v
  change ‖w‖ < expMapC2Radius g p / 2 at hv
  change ‖s • w‖ < expMapC2Radius g p
  rw [norm_smul, Real.norm_eq_abs]
  have habs : |s| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  exact (mul_le_mul_of_nonneg_right habs (norm_nonneg w)).trans_lt (by linarith)

lemma radialCurve_mem_chartAt_source_of_lt_radialRadius (g : SmoothRiemannianMetric I M)
    (p : M) {v : TangentSpace I p} (hv : @norm E _ v < radialRadius (I := I) g p)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 2) :
    expMap (I := I) g p (s • v) ∈ (chartAt H p).source := by
  have hsv : @norm E _ (s • v) < expMapC2Radius (I := I) g p :=
    norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p hv hs
  have hsrcE : s • (v : E) ∈ (expMapDiffeo (I := I) g p).source :=
    mem_expMapDiffeo_source_of_norm_lt_radius (I := I) g p hsv
  have hmap : expMapDiffeo (I := I) g p (s • (v : E)) ∈ (expMapDiffeo (I := I) g p).target :=
    (expMapDiffeo (I := I) g p).map_source hsrcE
  have hmem : expMap (I := I) g p (s • v) ∈ (expMapDiffeo (I := I) g p).target := by
    rwa [expMapDiffeo_apply_eq (I := I) g p hsrcE] at hmap
  exact exp_target_sub_chart (I := I) g p hmem

lemma radialCurve_mem_chartAt_source_of_norm_lt (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} {s : ℝ}
    (hs : @norm E _ (s • v) < expMapC2Radius (I := I) g p) :
    expMap (I := I) g p (s • v) ∈ (chartAt H p).source := by
  have hsrcE : s • (v : E) ∈ (expMapDiffeo (I := I) g p).source :=
    mem_expMapDiffeo_source_of_norm_lt_radius (I := I) g p hs
  have hmap : expMapDiffeo (I := I) g p (s • (v : E)) ∈ (expMapDiffeo (I := I) g p).target :=
    (expMapDiffeo (I := I) g p).map_source hsrcE
  have hmem : expMap (I := I) g p (s • v) ∈ (expMapDiffeo (I := I) g p).target := by
    rwa [expMapDiffeo_apply_eq (I := I) g p hsrcE] at hmap
  exact exp_target_sub_chart (I := I) g p hmem

lemma radialCurve_chartCurve_contDiffOn (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} :
    ContDiffOn ℝ 2 (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • v)))
      {s : ℝ | @norm E _ (s • v) < expMapC2Radius (I := I) g p} := by
  have h_comp_mdiff : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2
      ((extChartAt I p) ∘ (fun s : ℝ => expMap (I := I) g p (s • v)))
      {s : ℝ | @norm E _ (s • v) < expMapC2Radius (I := I) g p} := by
    have hφ : ContMDiffOn I 𝓘(ℝ, E) 2 (extChartAt I p) (chartAt H p).source :=
      (contMDiffOn_extChartAt (I := I) (n := ∞) (x := p)).of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
    have hmaps : MapsTo (fun s : ℝ => expMap (I := I) g p (s • v))
        {s : ℝ | @norm E _ (s • v) < expMapC2Radius (I := I) g p} (chartAt H p).source :=
      fun s hs => radialCurve_mem_chartAt_source_of_norm_lt (I := I) g p hs
    exact hφ.comp (radialCurve_contMDiffOn_two (I := I) g p v) hmaps
  have hfun : (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • v))) =
      ((extChartAt I p) ∘ (fun s : ℝ => expMap (I := I) g p (s • v))) := rfl
  rw [hfun]
  exact contMDiffOn_iff_contDiffOn.mp h_comp_mdiff

end Variation
end DifferentialGeometry.Geometry.Riemannian
