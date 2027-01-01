/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SurfaceDistanceSupport
import DifferentialGeometry.Geometry.Comparison.Soul.BusemannLevels
import DifferentialGeometry.Geometry.Comparison.Busemann.Support.DistanceEikonal

/-! # Smooth distance supports for the ray exhaustion

At every positive level of the supremum of ray Busemann functions there is
a ray along which the exhaustion grows at unit speed. Taking limits of unit
initial vectors also works when the supremum over rays is not attained.
-/
noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow DifferentialGeometry.Geometry.Topology
open scoped Manifold ContDiff NNReal Topology

namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The ray exhaustion admits a calibrated ray from each point of positive level. -/
theorem exists_rayExhaustion_calibrated_ray
    (g : SmoothRiemannianMetric I M) (hm : IsMetricNorm g)
    (o p : M) (hp : 0 < rayExhaustion o p) :
    ∃ u : TangentSpace I p, g.inner p u u = 1 ∧
      Isometry (fun t : ℝ≥0 => intrinsicGeodesic g hm p u (t : ℝ)) ∧
      ∀ t : ℝ, 0 ≤ t → rayExhaustion o (intrinsicGeodesic g hm p u t) =
        rayExhaustion o p + t := by
  classical
  let F := rayExhaustion o
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have happrox (n : ℕ) : ∃ c : ℝ≥0 → M, Isometry c ∧ c 0 = o ∧
      F p - ε n < busemann c p := by
    by_contra! h
    have hb : F p ≤ max 0 (F p - ε n) := (rayExhaustion_le_iff (le_max_left ..)).2
      (fun c hc hc0 => (h c hc hc0).trans (le_max_right ..))
    exact (max_lt hp (sub_lt_self _ (hε n))).not_ge hb
  choose c hc hc0 happ using happrox
  choose v hv hi hcal using fun n => exists_calibrated_intrinsic_ray g hm (c n) (hc n) p
  obtain ⟨u, hu, σ, hσ, hlim⟩ := (gUnitSphere_isCompact g p).tendsto_subseq hv
  have hpoint (t : ℝ) : Tendsto (fun n => intrinsicGeodesic g hm p (v (σ n)) t)
      atTop (𝓝 (intrinsicGeodesic g hm p u t)) := by
    have hct := (expMapIntrinsic_continuous g hm p).comp
      (continuous_const_smul t : Continuous (fun w : TangentSpace I p => t • w))
    simpa only [Function.comp_def, expMapIntrinsic_def, intrinsicGeodesic_smul] using
      (hct.tendsto u).comp hlim
  have hiso : Isometry (fun t : ℝ≥0 => intrinsicGeodesic g hm p u (t : ℝ)) := by
    apply Isometry.of_dist_eq
    intro a b
    exact tendsto_nhds_unique ((hpoint a).dist (hpoint b))
      (tendsto_const_nhds.congr (fun n => ((hi (σ n)).dist_eq a b).symm))
  refine ⟨u, hu, hiso, fun t ht => le_antisymm ?_ ?_⟩
  · have h := (lipschitzWith_rayExhaustion o).dist_le_mul (intrinsicGeodesic g hm p u t) p
    have hd := hiso.dist_eq (⟨t, ht⟩ : ℝ≥0) 0
    change dist (intrinsicGeodesic g hm p u t) (intrinsicGeodesic g hm p u 0) = |t - 0| at hd
    rw [intrinsicGeodesic_zero, sub_zero, abs_of_nonneg ht] at hd
    rw [NNReal.coe_one, one_mul, hd, Real.dist_eq] at h
    linarith [(abs_le.mp h).2]
  · have hlow (n : ℕ) : F p - ε (σ n) + t ≤ F (intrinsicGeodesic g hm p (v (σ n)) t) := by
      apply (add_le_add (happ (σ n)).le (le_refl t)).trans
      rw [← hcal _ t ht]
      exact busemann_le_rayExhaustion (hc _) (hc0 _) _
    have he : Tendsto (ε ∘ σ) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hσ.tendsto_atTop
    have hl := (tendsto_const_nhds (x := F p)).sub he
    simpa only [sub_zero] using le_of_tendsto_of_tendsto (hl.add_const t)
      (((lipschitzWith_rayExhaustion o).continuous.tendsto _).comp (hpoint t))
      (Eventually.of_forall hlow)

/-- On positive levels of the proper ray exhaustion the supporting distance
functions simultaneously solve the eikonal equation and have positive
Laplacian at a point of positive scalar curvature. -/
theorem exists_rayExhaustion_eikonal_support_laplacian_pos
    (g : SmoothRiemannianMetric I M) (hm : IsMetricNorm g)
    (hdim : Module.finrank ℝ E = 2) (hnonneg : ∀ x, 0 ≤ metricScalarAt g x)
    (o p : M) (hlevel : 0 < rayExhaustion o p) (hp : 0 < metricScalarAt g p) :
    ∃ φ : M → ℝ, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U ∧
      (∀ x, φ x ≤ rayExhaustion o x) ∧ φ p = rayExhaustion o p ∧
      (∀ x ∈ U, g.inner x (gradientFun g φ x) (gradientFun g φ x) = 1) ∧
      0 < laplacian (LeviCivita g) g φ p := by
  obtain ⟨R, hR, hfar⟩ := surface_laplacian_dist_neg_of_far g hm hdim hnonneg p hp
  obtain ⟨u, hu, hi, hcal⟩ := exists_rayExhaustion_calibrated_ray g hm o p hlevel
  let s := R + 1
  have hs : 0 < s := by dsimp [s]; linarith
  let q := intrinsicGeodesic g hm p u s
  obtain ⟨U, hU, hpU, hsm⟩ := exists_open_smooth_dist_from_intrinsic_ray g hm p u hu hi s hs
  have hd : dist q p = s := by
    have hx := hi.dist_eq (⟨s, hs.le⟩ : ℝ≥0) 0
    change dist (intrinsicGeodesic g hm p u s) (intrinsicGeodesic g hm p u 0) = |s - 0| at hx
    simpa only [q, intrinsicGeodesic_zero, sub_zero, abs_of_pos hs] using hx
  have hne : q ≠ p := dist_pos.mp (hd.symm ▸ hs)
  have hreg := (hsm p hpU).contMDiffAt (hU.mem_nhds hpU)
  let a := rayExhaustion o p + s
  refine ⟨fun x => a - dist x q, U \ {q}, hU.sdiff isClosed_singleton, ⟨hpU, hne.symm⟩,
    contMDiffOn_const.sub (hsm.mono sdiff_subset), ?_, ?_, ?_, ?_⟩
  · intro x
    have h := (lipschitzWith_rayExhaustion o).dist_le_mul q x
    change dist (rayExhaustion o (intrinsicGeodesic g hm p u s)) (rayExhaustion o x) ≤
      1 * dist q x at h
    rw [Real.dist_eq, one_mul, hcal _ hs.le, dist_comm q x] at h
    dsimp only [a]
    linarith [(abs_le.mp h).2]
  · change a - dist p q = rayExhaustion o p
    rw [dist_comm p q, hd]
    dsimp [a]
    ring
  · intro x hx
    exact gradient_const_sub_dist_normSq_eq_one g hm a q x hx.2
      (((hsm x hx.1).contMDiffAt (hU.mem_nhds hx.1)).mdifferentiableAt (by simp))
  · have heq : dist q = fun x => dist x q := funext (dist_comm q)
    have hneg := hfar q (by rw [hd]; dsimp [s]; linarith) (by rw [heq]; exact hreg)
    rw [heq] at hneg
    rw [laplacian_sub_of_contMDiffAt (I := I) _ g contMDiffAt_const hreg, laplacian_const]
    linarith

end RicciFlow.VolumeDichotomy
