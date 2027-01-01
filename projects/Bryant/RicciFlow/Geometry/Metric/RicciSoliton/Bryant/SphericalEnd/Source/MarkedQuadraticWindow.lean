/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedCollarScalar
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.CylinderBuffers

/-!
# Physical distance comparison from smooth convergence on large marked cylinders

Coercivity of the limiting metric on a compact coordinate disk turns operator-norm
convergence into a multiplicative quadratic-form estimate. Two angular disks cover
the entire compact slab. The resulting ball comparisons hold for ambient distances.
-/

open Bundle Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.CheegerGromovCompactness
open BryantLaw
noncomputable section
namespace BryantBlueprint.MarkedRoundCylinderConvergence
open SphericalEnd
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E₃ × ℝ
local notation "S" => RoundLink
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "J" => 𝓘(ℝ, V)
local notation "I₄" => 𝓘(ℝ, Cart)
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} (D : MarkedRoundCylinderConvergence g)

private theorem comparable_on_compact (G : ℕ → SmoothRiemannianMetric J V)
    (G₀ : SmoothRiemannianMetric J V) {K : Set V} (hK : IsCompact K)
    (hG : TendstoUniformlyOn (fun n => coordinateInner (G n)) (coordinateInner G₀) atTop K) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ∀ v : V,
      (G n).inner x v v ≤ 2 ^ 2 * G₀.inner x v v ∧
      G₀.inner x v v ≤ 2 ^ 2 * (G n).inner x v v := by
  have hg := (coordinate_metric_fields_smooth G₀).1.continuous.continuousOn (s := K)
  obtain ⟨C, hC, hc⟩ := hg.exists_uniform_bilin_quadratic_bounds hK
    (fun x _ w hw => G₀.pos x w hw)
  have hCp : 0 < C := zero_lt_one.trans_le hC
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hG) _ (show 0 < C⁻¹ / 2 by positivity)]
    with n hn x hx v
  let A := coordinateInner G₀ x - coordinateInner (G n) x
  have hm : ‖A‖ ≤ C⁻¹ / 2 :=
    (dist_eq_norm (coordinateInner G₀ x) (coordinateInner (G n) x)) ▸ (hn x hx).le
  have hd : |G₀.inner x v v - (G n).inner x v v| ≤ (C⁻¹ / 2) * ‖v‖ ^ 2 := by
    calc _ ≤ ‖A‖ * ‖v‖ * ‖v‖ := A.le_opNorm₂ v v
         _ ≤ _ := by simpa only [pow_two, mul_assoc] using
             mul_le_mul_of_nonneg_right hm (sq_nonneg ‖v‖)
  have hc' : C⁻¹ * ‖v‖ ^ 2 ≤ G₀.inner x v v := (hc x hx v).1
  have hp := metric_inner_self_nonneg G₀ x v
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  constructor <;> nlinarith

/-- Uniform two-sided control of the marked differential at a specified model point. -/
def QuadraticallyComparableAt (n : ℕ) (x : S × ℝ) : Prop :=
  let h := cylinderMetric (scaleMetric D.linkScale D.linkScale_pos roundLinkMetric)
  let G := scaleMetric (D.scale n ^ 2) (sq_pos_of_pos (D.scale_pos n)) g
  ∀ v : TangentSpace P x,
    let w := mfderiv P I₄ (D.chart n) x v
    G.inner (D.chart n x) w w ≤ 2 ^ 2 * h.inner x v v ∧
      h.inner x v v ≤ 2 ^ 2 * G.inner (D.chart n x) w w

private theorem quadratic_on_disk {A b : ℝ} (hA : 0 < A) (hb : b < A) (hg : D.GramOn A)
    (a : E₃ → S) (ha : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a) (r : ℝ) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : E₃) r ×ˢ Icc (-b) b,
      D.QuadraticallyComparableAt n (roundPatch a z) := by
  obtain ⟨N,φ,hφ,hfix,hgram⟩ := D.exists_product_charts_on_window hA hg a ha
  let G n := spatialChartMetric g (D.scale (n+N)) (D.scale_pos _) (φ n) (hφ n)
  let G₀ := roundPatchMetric D.linkScale D.linkScale_pos a ha
  let U := (univ : Set E₃) ×ˢ Ioo (-A) A
  let K := closedBall (0 : E₃) r ×ˢ Icc (-b) b
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKU : K ⊆ U := fun z hz => ⟨mem_univ _, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hc := comparable_on_compact G G₀ hK (tendstoUniformlyOn_of_cPConvergence
    ((coordinate_metric_fields_converge G G₀ hU hgram).1 K hK hKU 0))
  obtain ⟨j,hj⟩ := eventually_atTop.mp hc
  filter_upwards [eventually_ge_atTop (j+N), D.contains_slabs A hA] with n hn hsrc z hz v
  have he : n-N+N = n := by omega
  let χ := roundPatch a
  let hχ := roundPatch_local a ha
  obtain ⟨u,hu⟩ := (hχ.mfderivToContinuousLinearEquiv (by simp) z).surjective v
  change mfderiv J P χ z u = v at hu
  subst v
  have hzU := hKU hz
  have heq : φ (n-N) =ᶠ[𝓝 z] (D.chart n) ∘ χ := by
    filter_upwards [hU.mem_nhds hzU] with y hy
    rw [hfix _ y hy.2,he]
    rfl
  have hcomp := mfderiv_comp z ((D.chart n).mdifferentiableAt (by simp)
    (hsrc ⟨mem_univ _, Ioo_subset_Icc_self hzU.2⟩)) (hχ.contMDiff.mdifferentiableAt (by simp))
  have hphys : (G (n-N)).inner z u u =
      (scaleMetric (D.scale n ^ 2) (sq_pos_of_pos (D.scale_pos n)) g).inner
        (D.chart n (χ z)) (mfderiv P I₄ (D.chart n) (χ z) (mfderiv J P χ z u))
          (mfderiv P I₄ (D.chart n) (χ z) (mfderiv J P χ z u)) := by
    change (localPullMetric _ _ _).inner z u u = _
    rw [localPullMetric_inner]
    erw [heq.eq_of_nhds, heq.mfderiv_eq (I := J) (I' := I₄), hcomp]
    simp only [he]
    rfl
  have hh := hj (n-N) (by omega) z hz u
  have hlim := localPullMetric_inner
    (cylinderMetric (scaleMetric D.linkScale D.linkScale_pos roundLinkMetric)) χ hχ z u u
  change G₀.inner z u u = _ at hlim
  rw [hphys,hlim] at hh
  exact hh

/-- Smooth ordinary marked Gram convergence implies uniform quadratic-form comparability
on a smaller closed cylinder, simultaneously in all angular directions and heights. -/
theorem eventually_quadratic_on_slab {A b : ℝ} (hA : 0 < A) (hb : b < A)
    (hg : D.GramOn A) :
    ∀ᶠ n in atTop, ∀ x ∈ (univ : Set S) ×ˢ Icc (-b) b, D.QuadraticallyComparableAt n x := by
  obtain ⟨p,p',hp,hp',hpp⟩ := exists_distinct_angular_poles D.angle
  obtain ⟨a,a',ha,ha',_,_,r,_,hcover⟩ := exists_centered_angular_disks D.angle p p' hp hp' hpp
  filter_upwards [D.quadratic_on_disk hA hb hg a ha r, D.quadratic_on_disk hA hb hg a' ha' r]
    with n h₁ h₂ z hz
  rcases hcover z.1 with ⟨u,hu,heu⟩ | ⟨u,hu,heu⟩
  · simpa only [roundPatch,heu,Prod.eta] using h₁ (u,z.2) ⟨hu,hz.2⟩
  · simpa only [roundPatch,heu,Prod.eta] using h₂ (u,z.2) ⟨hu,hz.2⟩

/-- The fixed round-link window controls all three physical ball inclusions at the
original length scale. A longer window of genuine Gram convergence is used. -/
theorem eventually_cylinder_bands [T2Space M] {d s r b A W : ℝ} (hd : 0 ≤ d)
    (hdiam : ∀ p q, riemannianEDistOf
      (scaleMetric D.linkScale D.linkScale_pos roundLinkMetric) p q ≤ ENNReal.ofReal d)
    (hs : 0 < s) (hshort : 2 * (d + s) < r) (hbig : 12 * r < b) (hfar : d + b < A)
    (hW : A < W) (hg : D.GramOn W) :
    ∀ᶠ n in atTop,
      let z := D.chart n (D.angle,0)
      (D.chart n '' (univ ×ˢ Icc (-s) s) ⊆ riemannianBallOf g z (r / D.scale n)) ∧
      (riemannianBallOf g z (6*r / D.scale n) ⊆ D.chart n '' (univ ×ˢ Ioo (-b) b)) ∧
      (D.chart n '' (univ ×ˢ Ioo (-b) b) ⊆ riemannianBallOf g z (2*A / D.scale n)) := by
  have hA : 0 < A := by linarith
  filter_upwards [D.contains_slabs A hA, D.eventually_quadratic_on_slab (hA.trans hW) hW hg]
    with n hsrc hn
  let z := D.chart n (D.angle,0)
  let G := scaleMetric (D.scale n ^ 2) (sq_pos_of_pos (D.scale_pos n)) g
  have H := cylinder_bands_of_quadratic_bounds
    (scaleMetric D.linkScale D.linkScale_pos roundLinkMetric) G (D.chart n) D.angle hd hdiam
    hs hshort hbig hfar hsrc (fun x hx v => (hn x hx v).1) (fun x hx v => (hn x hx v).2)
  have hball (u : ℝ) : riemannianBallOf G z u = riemannianBallOf g z (u / D.scale n) := by
    have H' := DifferentialGeometry.riemannianBallOf_scaleMetric (D.scale n ^ 2)
      (sq_pos_of_pos (D.scale_pos n)) g z (u / D.scale n)
    rw [Real.sqrt_sq (D.scale_pos n).le, show D.scale n * (u / D.scale n) = u by
      field_simp [(D.scale_pos n).ne']] at H'
    exact H'
  exact ⟨H.1.trans (hball r).subset, (hball (6*r)).symm.subset.trans H.2.1,
    H.2.2.trans (hball (2*A)).subset⟩

end BryantBlueprint.MarkedRoundCylinderConvergence
