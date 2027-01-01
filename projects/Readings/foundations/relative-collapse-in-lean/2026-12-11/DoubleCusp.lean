/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspStandingSequenceInst
import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFiniteCurvature
import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspBoundaryBandUpperDistance
import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarPinching

/-! # Two exact cusp ends and a genuine collapsing ball

A standalone reader companion for the Ricci Flow Stacks Project.
Lean 4.35.0-rc3, DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f,
mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

set_option autoImplicit false
noncomputable section
open Set Function DifferentialGeometry GC.Endpoint GC.GraphManifold
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Matrix ENNReal
namespace RicciFlow.Geometrization.CollapseBoundary
universe u

open GC.Seifert DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Connection
open scoped ENNReal

local instance : CompactSpace (productSet.{u} 2) := annulusCircleCarrier.{u}.compact

local instance : SigmaCompactSpace (productSet.{u} 2) := CompactSpace.sigmaCompact

/-- Every sufficiently small member of the double-cusp family passes the same tests.
Its two cusp tori are the specified boundary components, with zero error in every collar derivative. -/
theorem double_cusp_tests (K : ℕ) :
    ∃ A : ℝ → ℝ, (∀ w, 0 < A w) ∧ ∀ δ : ℝ, 0 < δ →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ (a : ℝ) (ha : 0 < a), a ≤ a₀ →
        ∃ B : NearlyCuspidalBoundary annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) K δ,
          ∃ hc : B.count = 2,
            (∀ i, B.component i = doubleCuspBoundary.{u} (Fin.cast hc i)) ∧
            boundaryVolumeCollapsed annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) δ ∧
            curvatureDerivativesControlled (doubleCuspMetric.{u} a ha) K A δ ∧
            (∀ i k (p : CuspHalfSpace), p ∈ cuspDomain →
              iteratedMetricCovariantDerivative (B.collar i).cusp.metric 2
                (cuspMetricError (W := annulusCircleCarrier.{u}) (doubleCuspMetric.{u} a ha)
                  (B.collar i).cusp (B.collar i).toFun) k p = 0) := by
  obtain ⟨A, hA, hder⟩ := doubleCusp_curvatureDerivativesControlled_INST.{u} K
  obtain ⟨D, hD, hdiam⟩ := exists_standardCuspTorus_diameter_INST
  obtain ⟨V, hV, hvol⟩ := exists_doubleCuspMetric_volume_bound_INST.{u}
  obtain ⟨R, hR, _, hfloor⟩ := exists_doubleCuspMetric_curvatureRadius_floor_INST.{u}
  refine ⟨A, hA, fun δ hδ => ?_⟩
  obtain ⟨a₀, ha₀, ha₁, hD₀, hV₀⟩ := exists_doubleCuspStandingScale_INST hD hV hR hδ
  refine ⟨a₀, ha₀, fun a ha haa => ?_⟩
  have had : a * D ≤ δ := (mul_le_mul_of_nonneg_right haa hD.le).trans hD₀
  have hav : a ^ 2 * V ≤ δ * R ^ 3 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le haa 2) hV.le).trans hV₀
  let B := doubleCuspNearlyCuspidalBoundaryAt.{u} a ha D hD.le hdiam K δ had
  refine ⟨B, rfl, fun _ => rfl, ?_, hder a ha (haa.trans ha₁) δ hδ, ?_⟩
  · exact boundaryVolumeCollapsed_of_floor_INST _ _ hδ hR (hfloor a ha)
      ((hvol a ha).trans (ENNReal.ofReal_le_ofReal hav))
  · intro i k p hp
    exact doubleCuspMetricError_iterated_zero.{u} a ha i k hp
variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

/-- A cusp chart with zero C² error gives the curvature tensor of sectional curvature −1/4
on the full tangent space of the ambient compact manifold. -/
theorem exact_cusp_sectional {X : Set W.Carrier} (e : CuspEmbedding W g K 0 X)
    (hK : 2 ≤ K) {p : CuspHalfSpace} (hp : p ∈ cuspDomain)
    (u v : TangentSpace W.model (e.toFun p)) :
    metricRm04StandardAt g (e.toFun p) u v v u =
      -(1 / 4 : ℝ) * (g.inner _ u u * g.inner _ v v - g.inner _ u v ^ 2) := by
  obtain ⟨L, hL⟩ := e.isInvertible_mfderiv hp
  have hsurj (w : TangentSpace W.model (e.toFun p)) :
      mfderiv halfCollarModel W.model e.toFun p (L.symm w) = w := by
    rw [← hL]
    exact L.apply_symm_apply w
  have hmetric (w z : TangentSpace W.model (e.toFun p)) :
      g.inner _ w z = e.cusp.metric.inner p (L.symm w) (L.symm z) := by
    have h := e.abs_pullback_inner_sub_le hp (L.symm w) (L.symm z)
    simp only [zero_mul, hsurj, abs_nonpos_iff, sub_eq_zero] at h
    exact h
  have h := e.abs_metricRm04StandardAt_add_quarter_le hK (by norm_num) hp (L.symm u) (L.symm v)
  simp only [mul_zero, zero_mul, hsurj, abs_nonpos_iff] at h
  rw [hmetric u u, hmetric v v, hmetric u v]
  linarith

/-- At a point of depth z < 50 in an exact length-100 cusp, the *intrinsic distance to the
entire boundary* is z, and the lower-sectional-curvature scale is exactly 2. -/
theorem exact_cusp_scales {X : Set W.Carrier} (e : CuspEmbedding W g K 0 X) (hK : 2 ≤ K)
    (p : CuspHalfSpace) (hz : p.2.val 0 < 50) :
    distanceToBoundary W g (e.toFun p) = ENNReal.ofReal (p.2.val 0) ∧
      curvatureRadius g (e.toFun p) = 2 := by
  let z := p.2.val 0
  have hz0 : 0 ≤ z := p.2.property
  have hp : p ∈ cuspDomain := by change z < 100; dsimp [z] at *; linarith
  have window (r : ℝ) (h : z + r < 100) :
      riemannianBallOf g (e.toFun p) r ⊆
        e.toFun '' {q : CuspHalfSpace | z - r < q.2.val 0 ∧ q.2.val 0 < z + r} := by
    simpa [z] using e.riemannianBallOf_subset_image_height_window (by norm_num) (p := p) (r := r)
      (by simpa [z, cuspDepth] using h)
  constructor
  · apply le_antisymm
    · let p₀ : CuspHalfSpace := (p.1, halfZero)
      have h₀ : p₀ ∈ cuspDomain := by change (0 : ℝ) < 100; norm_num
      have hboundary : e.toFun p₀ ∈ W.model.boundary W.Carrier :=
        (e.boundary_preimage h₀).mpr rfl
      refine (iInf_le (fun y : W.model.boundary W.Carrier => riemannianEDistOf g (e.toFun p) y)
        ⟨e.toFun p₀, hboundary⟩).trans ?_
      have he := e.riemannianEDistOf_le_of_min_height hp h₀
      have he₀ : p₀.2.val 0 = 0 := rfl
      rw [he₀] at he
      simpa [p₀, riemannianEDistOf_self, z, Real.sqrt_sq_eq_abs, abs_of_nonneg p.2.property]
        using he
    · apply le_iInf
      intro y
      by_contra! h
      obtain ⟨q, hq, eq⟩ := window z (by dsimp [z]; linarith) h
      have hq' : 0 < q.2.val 0 ∧ q.2.val 0 < z + z := by simpa using hq
      have hqd : q ∈ cuspDomain := by change q.2.val 0 < 100; dsimp [z] at *; linarith [hq'.2]
      have hb : e.toFun q ∈ W.model.boundary W.Carrier := eq ▸ y.property
      exact hq'.1.ne' ((e.boundary_preimage hqd).mp hb)
  · apply le_antisymm
    · refine curvatureRadius_le_iff.mpr fun r hr admissible => ?_
      have hself : e.toFun p ∈ riemannianBallOf g (e.toFun p) r := by
        change riemannianEDistOf g _ _ < ENNReal.ofReal r
        rw [riemannianEDistOf_self]
        exact ENNReal.ofReal_pos.mpr hr
      obtain ⟨u,v,hgram⟩ := exists_carrier_gram_pos W g (e.toFun p)
      have hineq := admissible (e.toFun p) hself u v
      rw [exact_cusp_sectional e hK hp] at hineq
      have hinv : (1 / 4 : ℝ) ≤ (r ^ 2)⁻¹ := by
        exact neg_le_neg_iff.mp (le_of_mul_le_mul_right hineq hgram)
      have hr2 : r ≤ 2 := by
        rw [← one_div, le_div_iff₀ (sq_pos_of_pos hr)] at hinv
        nlinarith
      exact_mod_cast ENNReal.ofReal_le_ofReal hr2
    · have hl := ofReal_le_curvatureRadius g (p := e.toFun p) (r := 2) (by norm_num) (by
        intro q hq u v
        obtain ⟨a, ha, rfl⟩ := window 2 (by dsimp [z]; linarith) hq
        have had : a ∈ cuspDomain := by
          change a.2.val 0 < 100
          change _ ∧ a.2.val 0 < z + 2 at ha
          dsimp [z] at *
          linarith [ha.2]
        rw [exact_cusp_sectional e hK had]
        norm_num)
      simpa using hl

/-- At depth 40 in either explicit double cusp, the small-volume assumption tests the
genuine radius-two ball. -/
theorem double_cusp_mark (a : ℝ) (ha : 0 < a) (i : Fin 2) (t : Torus) :
    let p := doubleCuspCollar.{u} i (t, halfPoint 40 (by norm_num))
    distanceToBoundary annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) p = 40 ∧
      curvatureRadius (doubleCuspMetric.{u} a ha) p = 2 := by
  have h := exact_cusp_scales (doubleCuspEmbedding.{u} a ha 2 i) (by norm_num)
    (t, halfPoint 40 (by norm_num)) (by change (40 : ℝ) < 50; norm_num)
  change distanceToBoundary annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) (doubleCuspCollar.{u} i (t, halfPoint 40 _)) =
    ENNReal.ofReal 40 ∧ _ at h
  norm_num at h
  exact h
/-- For *any* target δ>0 the tested balls of actual radius 2 on both ends,
40 units from the boundary, have volume at most 8δ throughout a whole interval of scales. -/
theorem double_cusp_test_ball (δ : ℝ) (hδ : 0 < δ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ (a : ℝ) (ha : 0 < a), a ≤ a₀ → ∀ (i : Fin 2) (t : Torus),
      let p := doubleCuspCollar.{u} i (t, halfPoint 40 (by norm_num))
      distanceToBoundary annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) p = 40 ∧
        curvatureRadius (doubleCuspMetric.{u} a ha) p = 2 ∧
        ballVolume (doubleCuspMetric.{u} a ha) p 2 ≤ ENNReal.ofReal (8 * δ) := by
  obtain ⟨_, _, family⟩ := double_cusp_tests.{u} 2
  obtain ⟨a₀, ha₀, small⟩ := family δ hδ
  refine ⟨a₀, ha₀, fun a ha haa i t => ?_⟩
  obtain ⟨_, _, _, vol, _, _⟩ := small a ha haa
  obtain ⟨hbuffer, hscale⟩ := double_cusp_mark.{u} a ha i t
  refine ⟨hbuffer, hscale, ?_⟩
  have hb := vol (doubleCuspCollar.{u} i (t, halfPoint 40 (by norm_num))) (by rw [hbuffer]; norm_num [boundaryBufferDistance]) 2 (by norm_num)
    (hscale.trans (by norm_num))
  rw [show (2 : ℝ)^3 = 8 by norm_num, mul_comm δ 8] at hb
  exact hb

open Filter
open scoped Topology

/-- Along any positive torus scales tending to zero, the volume of the actual curvature-scale
ball tends to zero, even when the chosen end and its torus point vary with the index. -/
theorem double_cusp_ball_volume_tendsto {ι : Type*} {l : Filter ι} (a : ι → ℝ)
    (ha : ∀ j, 0 < a j) (hlim : Tendsto a l (𝓝 0)) (i : ι → Fin 2) (t : ι → Torus) :
    Tendsto (fun j => ballVolume (doubleCuspMetric.{u} (a j) (ha j))
      (doubleCuspCollar.{u} (i j) (t j, halfPoint 40 (by norm_num))) 2) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  by_cases htop : ε = ⊤
  · subst ε
    exact Filter.Eventually.of_forall fun _ => le_top
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨a₀, h₀, hb⟩ := double_cusp_test_ball.{u} (ε.toReal / 8) (by positivity)
  filter_upwards [hlim.eventually_lt_const h₀] with j hj
  obtain ⟨_, _, hvol⟩ := hb (a j) (ha j) hj.le (i j) (t j)
  rwa [show 8 * (ε.toReal / 8) = ε.toReal by ring, ENNReal.ofReal_toReal htop] at hvol

#print axioms double_cusp_tests
#print axioms exact_cusp_sectional
#print axioms exact_cusp_scales
#print axioms double_cusp_mark
#print axioms double_cusp_test_ball
#print axioms double_cusp_ball_volume_tendsto

end RicciFlow.Geometrization.CollapseBoundary
