/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.ChartEstimate
import RicciFlow.CheegerNaber2015.HarmonicRadius.UniformRadius
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Curvature.RicciNorm

/-! Interior Hölder control of the derivatives of the actual metric entries at any chart radius. -/
noncomputable section
open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor.Coordinates Tensor0SBundle
variable {n : ℕ}
local notation "E" => Coordinates n

/-- The metric homothety cancels the parameter dilation for both arguments of the metric. -/
theorem pullbackMetricCoefficients_dilation {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 n) ∞ M] (g : SmoothRiemannianMetric (𝓡 n) M)
    (φ : OpenPartialHomeomorph E M) (r : ℝ) (hr : 0 < r) (z : E)
    (hφ : MDifferentiableAt (𝓡 n) (𝓡 n) φ (r • z)) :
    pullbackMetricCoefficients (scaleMetric (r⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hr)) g)
      (precomposeSimilarity φ r hr 0) z = pullbackMetricCoefficients g φ (r • z) := by
  let G := scaleMetric (r⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hr)) g
  let ψ := precomposeSimilarity φ r hr 0
  let A := pullbackMetricCoefficients G ψ z
  let B := pullbackMetricCoefficients g φ (r • z)
  have hd (v : E) : A v v = B v v := by
    have hφ' : MDifferentiableAt (𝓡 n) (𝓡 n) φ (r • z + 0) := by simpa using hφ
    calc
      A v v = ∑ i, ∑ j, v i * (v j * coefficient G ψ i j z) :=
        inner_mfderiv_eq_coefficient_sum G ψ z v
      _ = ∑ i, ∑ j, v i * (v j * coefficient g φ i j (r • z)) := by
        simp only [G,ψ,coefficient_precomposeSimilarity r hr 0 z hφ',add_zero]
      _ = B v v := (inner_mfderiv_eq_coefficient_sum g φ (r • z) v).symm
  change A = B
  ext v w
  have hAv : A w v = A v w := G.symm _ _ _
  have hBv : B w v = B v w := g.symm _ _ _
  have hab := hd (v+w)
  simp only [map_add,add_apply,hAv,hBv] at hab
  linarith [hd v,hd w]

/-- On a compact subdisk the derivatives of each actual pullback metric coefficient have a
common Hölder modulus for every exponent strictly below one. The chart radius is unrestricted. -/
theorem exists_holder_fderiv_pullbackMetric_entry
    [NeZero (Module.finrank ℝ E)] {r m L : ℝ} {M : ℕ → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
    {φ : ∀ i, OpenPartialHomeomorph E (M i)} (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    {N : ℝ} (hRic : ∀ i (z : coordinateBall n r),
      Real.sqrt (normSq0S (g i) (φ i z) 2 (metricRicciAt (g i) (φ i z))) ≤ N)
    {K : Set E} (hK : IsCompact K) (hKr : K ⊆ ball 0 r) {α : ℝ≥0} (hα : 0 < α)
    (hα' : α < 1) (l t : ModelIndex n) : ∃ C, ∀ i, HolderOnWith C α
      (fderiv ℝ (fun x => pullbackMetricCoefficients (g i) (φ i) x
        (modelBasis n l) (modelBasis n t))) K := by
  have hr := (h 0).chart.radius_pos
  let S := r⁻¹ • ContinuousLinearMap.id ℝ E
  let G i := scaleMetric (r⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hr)) (g i)
  let ψ i := precomposeSimilarity (φ i) r hr 0
  have hm : ∀ z ∈ ball (0:E) 1, r • z + 0 ∈ ball 0 r := by
    intro z hz
    simp only [mem_ball_zero_iff,add_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hz ⊢
    simpa using mul_lt_mul_of_pos_left hz hr
  have hS : MapsTo S (ball 0 r) (ball 0 1) := by
    intro z hz
    simp only [mem_ball_zero_iff] at hz ⊢
    change ‖r⁻¹ • z‖ < 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),← div_eq_inv_mul]
    exact (div_lt_one hr).mpr hz
  have hψ i : IsEllipticChart (G i) m L (φ i 0) 1 (ψ i) :=
    (h i).similarity r hr 0 zero_lt_one (by simp) hm
  have hR i (z : coordinateBall n 1) :
      Real.sqrt (normSq0S (G i) (ψ i z) 2 (metricRicciAt (G i) (ψ i z))) ≤ (r⁻¹^2)⁻¹ * N := by
    rw [metricRicci_norm_scale]
    exact mul_le_mul_of_nonneg_left (hRic i ⟨_,hm z z.property⟩) (by positivity)
  let u i := parameterScalar ((hψ i).chart.metricEntry l t)
  let v i x := pullbackMetricCoefficients (g i) (φ i) x (modelBasis n l) (modelBasis n t)
  obtain ⟨C,hC⟩ := exists_holderOnWith_chartMetric_fderiv le_rfl hψ hR (hK.image S.continuous)
    ((image_subset_iff).mpr (hS.mono_left hKr)) hα hα' l t
  have he i {x : E} (hx : x ∈ ball 0 r) : fderiv ℝ (v i) x = r⁻¹ • fderiv ℝ (u i) (S x) := by
    have hv : u i ∘ S =ᶠ[𝓝 x] v i := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      let z : coordinateBall n 1 := ⟨S y,hS hy⟩
      have hs : r • (z : E) = y := by
        change r • (r⁻¹ • y) = y
        rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
      change parameterScalar _ (z : E) = _
      rw [parameterScalar_apply,IsChart.metricEntry_eq_evaluation,
        pullbackMetricCoefficients_dilation _ _ _ hr _ (hs ▸
          ((h i).chart.smooth.contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp))]
      rw [hs]
    have hdu := ((contDiffOn_parameterScalar ((hψ i).chart.contMDiff_metricEntry l t)).contDiffAt
      (isOpen_ball.mem_nhds (hS hx))).differentiableAt (by simp)
    rw [← hv.fderiv_eq,fderiv_comp x hdu S.differentiableAt,S.fderiv]
    ext a
    simp [S,u]
  have hL := (lipschitzWith_smul (β := E →L[ℝ] ℝ) r⁻¹).holderWith
  refine ⟨‖r⁻¹‖₊ * (C * ‖S‖₊ ^ (α : ℝ)) ^ (1:ℝ),fun i => ?_⟩
  have hder := (hC i).comp (S.lipschitzWith.lipschitzOnWith.holderOnWith) (mapsTo_image S K)
  have hcomp := hL.comp_holderOnWith hder
  intro x hx y hy
  rw [he i (hKr hx),he i (hKr hy)]
  simpa only [one_mul,mul_one,NNReal.coe_one,Function.comp_apply] using hcomp x hx y hy

end DifferentialGeometry.HarmonicRadius
