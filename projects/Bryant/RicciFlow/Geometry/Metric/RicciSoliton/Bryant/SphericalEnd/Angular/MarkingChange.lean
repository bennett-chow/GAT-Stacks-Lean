/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.LevelMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.NormalCoordinates
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SimplyConnectedSpaceForm
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.DeckCovering
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity

/-! # A single change of marking for a round limiting metric on the link

Once the normalized level metrics converge to a smooth metric of constant
sectional curvature one, the space-form theorem gives a single diffeomorphism
of the fixed link. We apply it simultaneously to all levels of the normal
chart, as in the last sentence of Law's Lemma 2.8.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Metric BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology

namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => sphere (0 : V) 1
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

set_option backward.isDefEq.respectTransparency false in
/-- A diffeomorphism of the sphere changes only the labeling of the normal
trajectories. The same diffeomorphism pulls back all induced level metrics. -/
theorem exists_change_marking (ψ : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S) :
    ∃ D : NormalEndChart g f, D.start = C.start ∧ ∀ s > C.start,
      D.levelSphereMap s = C.levelSphereMap s ∘ ψ ∧ D.normalizedLevelMetric s =
        DifferentialGeometry.Diffeomorph.pullbackMetricCross (C.normalizedLevelMetric s) ψ := by
  let A := ψ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  let e := euclideanPolarDiffeomorph (E := V) (n := 3)
  let F := A.toPartialDiffeomorph.trans (e.trans C.chart)
  have hsrc : F.source = {q | C.start < q.2} := by
    ext q
    change (q ∈ (univ : Set (S × ℝ)) ∧ (0 < q.2 ∧ q.2 • (ψ q.1 : V) ∈ C.chart.source)) ↔ _
    constructor
    · rintro ⟨_, hq, h⟩
      have hh := (C.source_iff _).mp h
      simpa [norm_smul, norm_eq_of_mem_sphere, abs_of_pos hq] using hh
    · intro hq
      exact ⟨mem_univ _, C.start_pos.trans hq, C.ray_mem hq (norm_eq_of_mem_sphere _)⟩
  have htar : F.target = {p | C.start < f p} := by
    ext p
    change ((p ∈ C.chart.target ∧ C.chart.symm p ∈ e.target) ∧
      (e.trans C.chart).symm p ∈ (univ : Set (S × ℝ))) ↔ C.start < f p
    constructor
    · intro h
      have ht := h.1.1
      rwa [C.target_eq] at ht
    · intro hp
      have hp' : p ∈ C.chart.target := C.target_eq ▸ hp
      have h := (C.source_iff _).mp (C.chart.map_target hp')
      exact ⟨⟨hp', norm_pos_iff.mp (C.start_pos.trans h)⟩, mem_univ _⟩
  have hheight (q : S × ℝ) (hq : q ∈ F.source) : f (F q) = q.2 := by
    have h : C.start < q.2 := by rwa [hsrc] at hq
    exact C.potential_ray h (norm_eq_of_mem_sphere _)
  have hflow (q : S × ℝ) (hq : q ∈ F.source) : mfderiv P I₄ F q (0, 1) =
      (1 - metricScalarAt g (F q))⁻¹ • gradFun g f (F q) := by
    have h : C.start < q.2 := by rwa [hsrc] at hq
    have h₀ := C.start_pos.trans h
    have hq' : A q ∈ (e.trans C.chart).source := hq.2
    change mfderiv P I₄ ((e.trans C.chart) ∘ A) q (0, 1) = _
    rw [mfderiv_comp q ((e.trans C.chart).mdifferentiableAt (by simp) hq')
      (A.contMDiff.mdifferentiableAt (by simp))]
    change mfderiv P I₄ (e.trans C.chart) (A q) (mfderiv P P A q (0, 1)) = _
    have haxis : mfderiv P P A q (0, 1) = (0, 1) := by
      change mfderiv P P (Prod.map ψ (id : ℝ → ℝ)) q (0, 1) = _
      rw [mfderiv_prodMap (ψ.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id,
        mfderiv_id]
      change (mfderiv (𝓡 3) (𝓡 3) ψ q.1 0, (1 : ℝ)) = _
      rw [map_zero]
    rw [haxis]
    change mfderiv P I₄ (C.chart ∘ (euclideanPolarMap : S × ℝ → V)) (A q) (0, 1) = _
    have hc : MDifferentiableAt I₄ I₄ C.chart (euclideanPolarMap (A q)) :=
      C.chart.mdifferentiableAt (by simp) hq'.2
    rw [mfderiv_comp (A q) hc ((euclideanPolarMap_smooth (n := 3)).mdifferentiableAt (by simp))]
    change mfderiv I₄ I₄ C.chart (q.2 • (ψ q.1 : V))
      (mfderiv P I₄ euclideanPolarMap (A q) (0, 1)) = _
    rw [euclideanPolarMap_mfderiv (n := 3)]
    simp only [one_smul, map_zero, smul_zero, add_zero]
    let x := q.2 • (ψ q.1 : V)
    change mfderiv I₄ I₄ C.chart x (ψ q.1 : V) =
      (1 - metricScalarAt g (C.chart x))⁻¹ • gradFun g f (C.chart x)
    have hh := C.normal _ (C.ray_mem h (norm_eq_of_mem_sphere (ψ q.1)))
    simpa only [norm_smul, norm_eq_of_mem_sphere, Real.norm_eq_abs, abs_of_pos h₀,
      mul_one, smul_smul, inv_mul_cancel₀ h₀.ne', one_smul, x] using hh
  let D := ofPolarFlow C.start C.start_pos F hsrc htar hheight hflow
  refine ⟨D, rfl, ?_⟩
  intro s hs
  have hmap : D.levelSphereMap s = C.levelSphereMap s ∘ ψ := by
    funext q
    have hq : (q, s) ∈ e.source := C.start_pos.trans hs
    have heb : e.symm (s • (q : V)) = (q, s) := e.left_inv hq
    change F (e.symm (s • (q : V))) = _
    rw [heb]
    rfl
  refine ⟨hmap, SmoothRiemannianMetric.ext_inner (fun q v w => ?_)⟩
  rw [D.normalizedLevelMetric_pullback_inner (show D.start < s from hs),
    DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner,
    C.normalizedLevelMetric_pullback_inner hs, hmap, mfderiv_comp q
      ((C.levelSphereMap_smooth hs).mdifferentiableAt (by simp))
      (ψ.contMDiff.mdifferentiableAt (by simp))]
  rfl

/-- Any far-out estimate depending only on height and the physical point is
preserved under the fixed change of angular labeling. -/
theorem eventually_of_levelSphereMap {D : NormalEndChart g f} {ψ : S → S}
    (hmap : ∀ s > C.start, D.levelSphereMap s = C.levelSphereMap s ∘ ψ)
    {Q : ℝ → M → Prop}
    (h : ∀ᶠ x in comap (norm : V → ℝ) atTop, Q ‖x‖ (C.chart x)) :
    ∀ᶠ x in comap (norm : V → ℝ) atTop, Q ‖x‖ (D.chart x) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_comap.mp h)
  have hn : Tendsto (norm : V → ℝ) (comap (norm : V → ℝ) atTop) atTop := tendsto_comap
  filter_upwards [hn.eventually (eventually_gt_atTop C.start),
    hn.eventually (eventually_ge_atTop T)] with x hx hxT
  have hx₀ := C.start_pos.trans hx
  let θ : S := ⟨radialDirection x, mem_sphere_zero_iff_norm.mpr (norm_radialDirection hx₀)⟩
  have he := congrFun (hmap ‖x‖ hx) θ
  change D.chart (‖x‖ • radialDirection x) = C.chart (‖x‖ • (ψ θ : V)) at he
  rw [norm_smul_radialDirection hx₀] at he
  have hnorm : ‖‖x‖ • (ψ θ : V)‖ = ‖x‖ := by
    simp [norm_smul, norm_eq_of_mem_sphere]
  rw [he]
  simpa only [hnorm] using hT ‖x‖ hxT (‖x‖ • (ψ θ : V)) hnorm

/-- A constant-curvature-one limit in any transported marking yields a single
normal chart in which the limiting metric is the standard round metric. -/
theorem exists_intrinsicRoundLimit_of_constant_curvature (L : SmoothRiemannianMetric (𝓡 3) S)
    (hL : ∀ k : ℕ, ∀ ε > 0, ∀ᶠ s in atTop,
      metricDerivNormSupOn univ k (C.normalizedLevelMetric s) L L < ε)
    (hsec : ∀ (q : S) (X Y : TangentSpace (𝓡 3) q),
      metricRm04StandardAt (I := 𝓡 3) L q X Y Y X =
        L.inner q X X * L.inner q Y Y - L.inner q X Y * L.inner q X Y) :
    ∃ (D : NormalEndChart g f) (ψ : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S), D.start = C.start ∧
      (∀ s > C.start, D.levelSphereMap s = C.levelSphereMap s ∘ ψ) ∧ D.IntrinsicRoundLimit := by
  have : SimplyConnectedSpace S :=
    RoundSphereQuotient.simplyConnectedSpace_sphere_of_one_lt (n := 3) (by decide)
  obtain ⟨Φ, hΦ⟩ := exists_isometry_round_sphere_of_constant_positive_sectional_curvature
    (n := 3) (by decide) (by simp) L 1 zero_lt_one (fun q X Y => by simpa using hsec q X Y)
  let R := roundMetric (n := 3) (E := V)
  have he : DifferentialGeometry.Diffeomorph.pullbackMetricCross R Φ = L := by
    apply SmoothRiemannianMetric.ext_inner
    intro q v w
    rw [DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner]
    simpa only [one_mul] using hΦ q v w
  have hR := DifferentialGeometry.Diffeomorph.pullbackMetricCross_symm_eq_iff.mp he
  obtain ⟨D,hstart,hD⟩ := C.exists_change_marking Φ.symm
  refine ⟨D, Φ.symm, hstart, fun s hs => (hD s hs).1, ?_⟩
  intro k ε hε
  filter_upwards [hL k (ε / 2) (half_pos hε), eventually_gt_atTop C.start] with s hs hs'
  change metricDerivNormSupOn univ k (D.normalizedLevelMetric s) R R < ε
  rw [(hD s hs').2, ← hR]
  apply (metricDerivNormSupOn_le_of_forall _ _ _ _ _ (ε / 2) (half_pos hε).le ?_).trans_lt
    (half_lt_self hε)
  intro j hj q _
  rw [metricDerivNorm_pullbackCross]
  exact (derivNorm_le_sup isCompact_univ hj _ _ _ (mem_univ _)).trans hs.le

end BryantBlueprint.NormalEndChart
