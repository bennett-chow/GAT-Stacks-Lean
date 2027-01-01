/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.InducedArea
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.LiftedMetric
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.CurvatureSlice

/-! # A collar slice controlling the intrinsic boundary integral of ambient curvature -/

noncomputable section
open MeasureTheory TopologicalSpace Set Manifold Metric
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Integral.Measure
local notation "V₄" => Coordinates 4
local notation "S₃" => sphere (0 : V₄) 1
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- On any four-dimensional collar as in (8.79), one radial boundary has uniformly
bounded second fundamental form and a controlled intrinsic integral of 1+|Rm|. The
constant is fixed before the group, original manifold and chart are chosen. -/
theorem exists_collar_slice_with_boundary_integral (N : ℕ) (hN : 0 < N)
    {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Γ : Subgroup (V₄ ≃ₗᵢ[ℝ] V₄)) [Fintype Γ],
    (∀ A : Γ, A ≠ 1 → ∀ x : V₄, A.val x = x → x = 0) → Fintype.card Γ ≤ N →
    ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
      (φ : V₄ → M) (U : Opens V₄),
      coordinateCollar 4 a b ⊆ (U : Set V₄) → ContMDiffOn (𝓡 4) (𝓡 4) ∞ φ U →
      (∀ y ∈ U, ∀ z ∈ U, φ y = φ z → orbitProjection Γ y = orbitProjection Γ z) →
      (∀ z ∈ U, ∀ i j, |coefficient g φ i j z - if i = j then 1 else 0| ≤ (1/64:ℝ)) →
      (∀ z ∈ coordinateCollar 4 a b, ∀ i j k,
        |fderiv ℝ (coefficient g φ i j) z (EuclideanSpace.single k 1)| ≤ 1/64) →
      ∃ (r : ℝ) (hr : 0 < r) (G : SmoothRiemannianMetric (𝓡 4) V₄) (V : Opens V₄),
        r ∈ Ico a b ∧ coordinateCollar 4 a b ⊆ (V : Set V₄) ∧
        (∀ z ∈ V, ∀ v w : V₄, G.inner z v w =
          g.inner (φ z) (mfderiv (𝓡 4) (𝓡 4) φ z v) (mfderiv (𝓡 4) (𝓡 4) φ z w)) ∧
        (∀ z ∈ coordinateCollar 4 a b, ∀ v w : V₄, G.inner z v v = 1 → G.inner z w w = 1 →
          inner ℝ z w = 0 → |levelSecondForm G gaussianPotential z v w| ≤ 104) ∧
        (∫⁻ u : S₃, 1 + ENNReal.ofReal (riemannCurvatureNorm g (φ (r • u.val)))
          ∂borelMetricVolume (sphereSliceMetric G r hr)) ≤ C *
            (1 + ∫⁻ y in φ '' coordinateCollar 4 a b, ENNReal.ofReal (riemannCurvatureNorm g y)
              ∂riemannianVolumeMeasure (𝓡 4) M g) := by
  have ha₀ : 0 < a := by linarith
  let A : Ioi (0:ℝ) := ⟨a,ha₀⟩
  let B : Ioi (0:ℝ) := ⟨b,ha₀.trans hab⟩
  obtain ⟨P,hP⟩ := exists_curvature_slice_of_elliptic_collar N hN A B hab
  let weight := ENNReal.ofReal ((1/2:ℝ)^4) * ENNReal.ofReal ((b^4-a^4)/4)
  have hweight : weight ≠ 0 := by
    have hpow := pow_lt_pow_left₀ hab ha₀.le (by norm_num : 4 ≠ 0)
    dsimp [weight]; positivity
  have hweightfin : weight ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  let D := 64 * roundToAngularAreaRatio
  let ν := (volume : Measure V₄).toSphere
  refine ⟨D*(ν univ + weight⁻¹*P),ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) roundToAngularAreaRatio_ne_top)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr hweight) (by simp)⟩),?_⟩
  intro Γ _ hfree hc M _ _ _ _ _ g φ U hKU hφ hfib h0 h1
  have he : IsUniformlyEllipticOn g φ U (1/2) 2 := by
    have h (z : V₄) (hz : z ∈ U) (v : V₄) := quadratic_error_le_of_entrywise
      (g := g) (φ := φ) (by norm_num : (0:ℝ) ≤ 1/64) (h0 z hz) v
    constructor
    · norm_num
    · norm_num
    · intro z hz v; have hh := (abs_le.mp (h z hz v)).1; norm_num at hh ⊢; nlinarith [sq_nonneg ‖v‖]
    · intro z hz v; have hh := (abs_le.mp (h z hz v)).2; norm_num at hh ⊢; nlinarith [sq_nonneg ‖v‖]
  obtain ⟨r,hr,hs⟩ := hP Γ hfree hc g φ U _ _ U.isOpen hKU (hφ.of_le (by simp)) he hfib
  obtain ⟨G,V,hKV,hG,hII⟩ := exists_lifted_collar_metric_with_shape_bound g φ U ha hb hKU hφ h0 h1
  have hr₀ := ha₀.trans_le hr.1
  refine ⟨r,hr₀,G,V,hr,hKV,hG,hII,?_⟩
  have hK (u : S₃) : r • u.val ∈ coordinateCollar 4 a b := by
    change ‖r • u.val‖ ∈ Icc a b
    rw [norm_smul,Real.norm_of_nonneg hr₀.le,mem_sphere_zero_iff_norm.mp u.property,mul_one]
    exact ⟨hr.1,hr.2.le⟩
  have hsurf := sphereSliceMetric_area_le G hr₀ (hr.2.le.trans hb) (fun u v => by
    rw [hG _ (hKV (hK u))]
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using he.upper _ (hKU (hK u)) v)
  let F (u : S₃) := ENNReal.ofReal (riemannCurvatureNorm g (φ (r • u.val)))
  let H := ∫⁻ y in φ '' coordinateCollar 4 a b, ENNReal.ofReal (riemannCurvatureNorm g y)
    ∂riemannianVolumeMeasure (𝓡 4) M g
  change weight * (∫⁻ u, F u ∂ν) ≤ (P:ℝ≥0∞)*H at hs
  have hs' := mul_le_mul' hs (le_refl weight⁻¹)
  rw [mul_comm weight,mul_assoc,ENNReal.mul_inv_cancel hweight hweightfin,mul_one] at hs'
  calc
    _ ≤ ∫⁻ u, 1+F u ∂(D • ν) := lintegral_mono' hsurf le_rfl
    _ = D*(ν univ + ∫⁻ u, F u ∂ν) := by
      rw [lintegral_smul_measure,smul_eq_mul,lintegral_add_left measurable_const,
        lintegral_const,one_mul]
    _ ≤ D*(ν univ + ((P:ℝ≥0∞)*H)*weight⁻¹) := mul_le_mul' le_rfl (add_le_add le_rfl hs')
    _ ≤ D*(ν univ + weight⁻¹*P)*(1+H) := by
      rw [mul_assoc D,add_mul]
      apply mul_le_mul' le_rfl
      apply add_le_add
      · rw [mul_add,mul_one]; exact le_add_right le_rfl
      · rw [mul_add,mul_one,show (P:ℝ≥0∞)*H*weight⁻¹ = (weight⁻¹*P)*H by ac_rfl]
        exact le_add_left le_rfl

end DifferentialGeometry.FourManifold
