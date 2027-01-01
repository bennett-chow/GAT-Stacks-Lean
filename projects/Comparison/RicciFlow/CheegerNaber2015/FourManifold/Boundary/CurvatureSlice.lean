/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.CollarMeasure
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.PolarSlice
import RicciFlow.CheegerNaber2015.RegularityScale.Manifold

/-! # A hypersurface slice with uniformly controlled ambient curvature in the annular lift -/

noncomputable section
open Set Metric MeasureTheory Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open HarmonicRadius Integral.Measure
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩
local notation "E" => Coordinates 4

/-- The slice in the finite covering collar is chosen from the actual ambient Riemann tensor.
Only the (L^1) curvature of the image collar appears on the right. -/
theorem exists_curvature_slice_of_elliptic_collar (N : ℕ) (hN : 0 < N)
    (a b : Ioi (0 : ℝ)) (hab : a < b) :
    ∃ P : ℕ, ∀ (Γ : Subgroup (E ≃ₗᵢ[ℝ] E)) [Fintype Γ],
    (∀ A : Γ, A ≠ 1 → ∀ x : E, A.val x = x → x = 0) → Fintype.card Γ ≤ N →
    ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
      (φ : E → M) (U : Set E) (m L : ℝ),
      IsOpen U → coordinateCollar 4 a.val b.val ⊆ U → ContMDiffOn (𝓡 4) (𝓡 4) 1 φ U →
      IsUniformlyEllipticOn g φ U m L →
      (∀ y ∈ U, ∀ z ∈ U, φ y = φ z → orbitProjection Γ y = orbitProjection Γ z) →
      ∃ r ∈ Ico a.val b.val,
        ENNReal.ofReal (m^4) * ENNReal.ofReal ((b.val^4-a.val^4)/4) *
          (∫⁻ u : sphere (0:E) 1, ENNReal.ofReal (riemannCurvatureNorm g (φ (r • u.val)))
            ∂(volume : Measure E).toSphere) ≤
        (P : ℝ≥0∞) * ∫⁻ y in φ '' coordinateCollar 4 a.val b.val,
          ENNReal.ofReal (riemannCurvatureNorm g y) ∂riemannianVolumeMeasure (𝓡 4) M g := by
  classical
  obtain ⟨P,hP⟩ := exists_collar_lintegral_bound 4 N hN a.val b.val a.property
  refine ⟨P,?_⟩
  intro Γ _ hfree hc M _ _ _ _ _ g φ U m L hU hKU hφ he hfib
  let K := coordinateCollar 4 a.val b.val
  let F (y : M) := ENNReal.ofReal (riemannCurvatureNorm g y)
  let φ' := U.piecewise φ (fun _ => φ 0)
  have hφ' : Measurable φ' :=
    hφ.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
  have heq {z : E} (hz : z ∈ K) : φ' z = φ z := piecewise_eq_of_mem _ _ _ (hKU hz)
  have hF : Measurable F := ENNReal.continuous_ofReal.measurable.comp
    (continuous_riemannCurvatureNorm g).measurable
  have hwhole := hP Γ hfree hc g φ U m L hU hKU hφ he hfib F hF
  obtain ⟨r,hr,hs⟩ := exists_sphere_slice_le_annular_integral (volume : Measure E)
    a b hab (fun z => F (φ' z)) (hF.comp hφ')
  let V := {x : E | ‖x‖ ∈ Ico a.val b.val}
  have hV : MeasurableSet V := continuous_norm.measurable measurableSet_Ico
  have hVK : V ⊆ K := fun _ hz => ⟨hz.1,hz.2.le⟩
  have hnum : (∫⁻ z in V, F (φ' z)) ≤ ∫⁻ z in K, F (φ z) := by
    calc
      _ = ∫⁻ z in V, F (φ z) := setLIntegral_congr_fun hV fun _ hz => by rw [heq (hVK hz)]
      _ ≤ _ := lintegral_mono_set hVK
  have hpos : 0 < (b.val^4-a.val^4)/4 := by
    exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ (show a.val < b.val from hab) a.property.le
      (by norm_num))) (by norm_num)
  have hs' : (∫⁻ u : sphere (0:E) 1, F (φ (r • u.val)) ∂(volume : Measure E).toSphere) *
      ENNReal.ofReal ((b.val^4-a.val^4)/4) ≤ ∫⁻ z in V, F (φ' z) := by
    have hang (u : sphere (0:E) 1) : φ' (r • u.val) = φ (r • u.val) := by
      apply heq
      change ‖r • u.val‖ ∈ Icc a.val b.val
      rw [norm_smul,Real.norm_of_nonneg (a.property.le.trans hr.1),
        mem_sphere_zero_iff_norm.mp u.property,mul_one]
      exact ⟨hr.1,hr.2.le⟩
    simp only [finrank_euclideanSpace_fin,hang] at hs
    norm_num at hs
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp hs
  refine ⟨r,hr,?_⟩
  rw [mul_assoc,mul_comm (ENNReal.ofReal ((b.val^4-a.val^4)/4))]
  exact (mul_le_mul' le_rfl (hs'.trans hnum)).trans hwhole

end DifferentialGeometry.FourManifold
