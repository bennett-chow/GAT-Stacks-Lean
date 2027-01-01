/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.EndsOfSegments
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadySegmentIndex
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth
import DifferentialGeometry.Geometry.Curve.Reparametrization

/-! # Connectedness at infinity of an exhausting smooth steady soliton

Hopf–Rinow supplies a unit-speed minimizing segment between two distant
points. The summed second variation applied to symmetric subsegments rules
out crossing any fixed compact set. This supplies the one-endedness used in
the level-neck exhaustion as soon as properness of the outward potential is known.
-/
noncomputable section
open Set Metric Filter MeasureTheory Manifold Bundle
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M]

omit [T3Space M] [SigmaCompactSpace M] in
private theorem arcLength_unit (g : SmoothRiemannianMetric I₄ M) {γ : ℝ → M}
    (hu : ∀ t, g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I₄ γ t 1)
      (mfderiv 𝓘(ℝ, ℝ) I₄ γ t 1) = 1) (a b : ℝ) : arcLength g γ a b = b - a := by
  unfold arcLength
  calc
    _ = ∫ _t in a..b, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact (congrArg Real.sqrt (hu t)).trans Real.sqrt_one
    _ = _ := by simp

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A connected complete smooth four-dimensional steady soliton whose outward
potential tends to infinity has a preconnected cofinal exterior in every
cocompact subset. -/
theorem exists_preconnected_cocompact_of_steady_exhaustion [ConnectedSpace M]
    (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (hg : RiemannianMetricComplete g) (hs : gradientRicciSoliton g (-f) 0)
    (hexh : Tendsto f (cocompact M) atTop) :
    ∀ U ∈ cocompact M, ∃ W ∈ cocompact M, W ⊆ U ∧ IsPreconnected W := by
  let _ : IsManifold I₄ 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let _ : RiemannianBundle (fun x : M => TangentSpace I₄ x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (Euc 4) (fun x : M => TangentSpace I₄ x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I₄ M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hg.complete
  let _ : MetricSpace M := HopfRinow.riemMetricSpace (I := I₄) (M := M)
  let _ : ProperSpace M := HopfRinow.properSpace_riemMetric_of_complete_metric g hg
  let hnorm : IsMetricNorm g := fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  let o : M := Classical.choice (inferInstance : Nonempty M)
  have harc {η : ℝ → M} {a b : ℝ} (h : a ≤ b) (hη : ContMDiffOn 𝓘(ℝ, ℝ) I₄ 1 η (Icc a b)) :
      dist (η a) (η b) ≤ arcLength g η a b := by
    have hle := riemannianEDist_le_arcLength g h hη (fun t _ => hnorm (η t) _)
    have hnn : 0 ≤ arcLength g η a b := by
      unfold arcLength
      apply intervalIntegral.integral_nonneg h
      exact fun _ _ => Real.sqrt_nonneg _
    rw [HopfRinow.riemMetric_dist_eq (I := I₄)]
    simpa only [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  apply Metric.exists_preconnected_cocompact_of_segment_means o f f.contMDiff.continuous hexh (3/2)
  intro x y hxy
  obtain ⟨γ, L, hL, h0, h1, hγ, hgeo, hu, _, hend⟩ :=
    exists_smooth_unit_speed_minimizing_geodesic_between_points_of_ne g hnorm x y hxy
  have hdist : dist x y = L := by
    rw [HopfRinow.riemMetric_dist_eq (I := I₄), hend, ENNReal.toReal_ofReal hL.le]
  have hup (a b : ℝ) (h : a ≤ b) : dist (γ a) (γ b) ≤ b - a := by
    exact (harc h (hγ.of_le (by simp)).contMDiffOn).trans_eq (arcLength_unit g hu a b)
  have hi (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ L) (hab : a ≤ b) : dist (γ a) (γ b) = b - a := by
    have h := dist_triangle (γ 0) (γ a) (γ L)
    have h' := dist_triangle (γ a) (γ b) (γ L)
    have hfull : dist (γ 0) (γ L) = L := h0 ▸ h1 ▸ hdist
    exact le_antisymm (hup _ _ hab) (by linarith [hup 0 a ha, hup b L hb])
  refine ⟨γ, L, hL, h0, h1, ?_, ?_⟩
  · intro a ha b hb
    rcases le_total a b with hab | hba
    · rw [hi a b ha.1 hb.2 hab, abs_of_nonpos (sub_nonpos.mpr hab)]; ring
    · rw [dist_comm, hi b a hb.1 ha.2 hba, abs_of_nonneg (sub_nonneg.mpr hba)]
  intro c R hR hRc hcL
  let σ (t : ℝ) := γ (t + (c - R))
  have hσ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ σ :=
    hγ.comp (contMDiff_id.add contMDiff_const)
  have hσu (t : ℝ) : g.inner (σ t) (mfderiv 𝓘(ℝ, ℝ) I₄ σ t 1)
      (mfderiv 𝓘(ℝ, ℝ) I₄ σ t 1) = 1 := by
    dsimp only [σ]
    have h := mfderiv_comp_add_apply_one t (c - R) (hγ.mdifferentiableAt (by simp))
    exact (congrArg (fun v : TangentSpace I₄ (γ (t + (c - R))) =>
      g.inner (γ (t + (c - R))) v v) h).trans (hu _)
  have hσ0 : σ 0 = γ (c - R) := by simp [σ]
  have hσe : σ (2 * R) = γ (c + R) := by dsimp [σ]; congr 1; ring
  have hσdist : dist (σ 0) (σ (2 * R)) = 2 * R := by
    rw [hσ0, hσe, hi (c-R) (c+R) (by linarith) hcL (by linarith)]; ring
  have hmean := steady_segment_integral_le g f hs hR hσ (fun t _ => isGeodesic_comp_add hgeo _ t)
    (fun η hη hη0 hηe => by
      have hh := harc (show 0 ≤ 2 * R by positivity) hη
      rw [hη0, hηe, hσdist] at hh
      rwa [arcLength_unit g hσu, sub_zero]) (fun t _ => hσu t)
  have hh : σ R = γ c := by dsimp [σ]; congr 1; ring
  rw [hh] at hmean
  convert hmean using 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp [σ]
  rw [add_comm (c - R) t]

end BryantBlueprint.SphericalEnd
