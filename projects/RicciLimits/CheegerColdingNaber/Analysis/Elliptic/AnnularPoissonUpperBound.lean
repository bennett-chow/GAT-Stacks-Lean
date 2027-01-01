/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.QuadraticPoissonComparison

/-! A uniform outer height gap for actual annular Poisson solutions. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Positive Poisson forcing produces a uniform height gap away from the
inner sphere. The domain is the actual metric annulus, without boundary smoothness. -/
theorem annular_poisson_le_one_sub_quadratic_gap
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R δ : ℝ} (hR : 1 < R) (hδ : 0 < δ)
    (hRic : ricciBoundedBelowOn g univ (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (k : M → ℝ)
    (hkc : ContinuousOn k {x | (riemannianEDistOf g o x).toReal ∈ Icc 1 R})
    (hks : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ k
      {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 R})
    (hk1 : ∀ x, (riemannianEDistOf g o x).toReal = 1 → k x ≤ 1)
    (hkR : ∀ x, (riemannianEDistOf g o x).toReal = R → k x ≤ 0)
    (hklap : ∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 R →
      δ ≤ laplacian (LeviCivita g) g k x) :
    let C := 8 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 2
    let c := min (δ / (2 * C)) (1 / 2)
    0 < c ∧ c ≤ 1 / 2 ∧
      (∀ x, (riemannianEDistOf g o x).toReal ∈ Icc 1 R → k x ≤ 1) ∧
      ∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 R →
        k x ≤ 1 - c * (min ((riemannianEDistOf g o x).toReal - 1) 1) ^ 2 := by
  let d := fun x => (riemannianEDistOf g o x).toReal
  let K := {x | d x ∈ Icc 1 R}
  let U := {x | d x ∈ Ioo 1 R}
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  let C := 8 * m + 2
  let c := min (δ / (2 * C)) (1 / 2)
  have hC : 0 < C := by dsimp [C, m]; positivity
  have hc : 0 < c := lt_min (div_pos hδ (by positivity)) (by norm_num)
  have hc1 : c ≤ 1 / 2 := min_le_right _ _
  have hcδ : c * C < δ := by
    have hh := mul_le_mul_of_nonneg_right (min_le_left (δ / (2 * C)) (1 / 2)) hC.le
    have he : δ / (2 * C) * C = δ / 2 := by field_simp
    rw [he] at hh
    exact hh.trans_lt (half_lt_self hδ)
  have hd : Continuous d := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o x)).comp
      (continuous_riemannianEDist g o).continuousAt
  have hK : IsCompact K := (hg.closedEBall_isCompact o R).of_isClosed_subset
    (isClosed_Icc.preimage hd) (by
      intro x hx
      exact (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top g o x)
        (by linarith : 0 ≤ R)).mpr hx.2)
  have hU : IsOpen U := isOpen_Ioo.preimage hd
  have hUK : U ⊆ K := fun _ hx => ⟨hx.1.le, hx.2.le⟩
  have hends {x : M} (hx : x ∈ K) (hn : x ∉ U) : d x = 1 ∨ d x = R := by
    have hcc : 1 ≤ d x ∧ d x ≤ R := hx
    have hnot : ¬ (1 < d x ∧ d x < R) := hn
    rcases le_or_gt (d x) 1 with h | h
    · exact Or.inl (le_antisymm h hcc.1)
    · exact Or.inr (le_antisymm hcc.2 (le_of_not_gt (fun hr => hnot ⟨h, hr⟩)))
  have hmax : ∀ x ∈ K, k x ≤ 1 :=
    le_on_compact_of_strict_laplacian_lower_supports g hK hU hUK hkc continuousOn_const
      contMDiffOn_const (fun x hx => by
        rcases hends hx.1 hx.2 with h | h
        · exact hk1 x h
        · exact (hkR x h).trans (by norm_num))
      (fun x hx => ⟨k, hks.contMDiffAt (hU.mem_nhds hx), rfl,
        Eventually.of_forall (fun _ => le_rfl), by
          rw [laplacian_const]
          exact hδ.trans_le (hklap x hx)⟩)
  refine ⟨hc, hc1, hmax, ?_⟩
  intro x hx
  let s := min (d x - 1) 1
  have hs : 0 < s := lt_min (sub_pos.mpr hx.1) zero_lt_one
  have hs1 : s ≤ 1 := min_le_right _ _
  have hsrad : s ≤ d x - 1 := min_le_left _ _
  let e := fun y => (riemannianEDistOf g x y).toReal
  have he : Continuous e := by
    rw [continuous_iff_continuousAt]
    intro y
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g x y)).comp
      (continuous_riemannianEDist g x).continuousAt
  let Kx := K ∩ {y | e y ≤ s}
  let Ux := U ∩ {y | e y < s}
  have hKx : IsCompact Kx := hK.inter_right (isClosed_le he continuous_const)
  have hUx : IsOpen Ux := hU.inter (isOpen_lt he continuous_const)
  have hUxKx : Ux ⊆ Kx := by
    intro y hy
    exact ⟨hUK hy.1, show e y ≤ s from (show e y < s from hy.2).le⟩
  have hcenterRic : ricciBoundedBelowOn g (riemannianBallOf g x 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    intro y _ v
    simpa only [one_pow, mul_neg_one] using hRic y (mem_univ _) v
  have hbound := le_quadratic_distance_barrier_of_laplacian_gt g hg x
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 1) hcenterRic
    hKx hUx hUxKx (fun y hy =>
      (show e y < s from hy.2).trans_le (hs1.trans (by norm_num)))
    (hkc.mono inter_subset_left) (hks.mono inter_subset_left) hc.le
    (B := 1 - c * s ^ 2)
    (by
      intro y hy
      by_cases hball : s ≤ e y
      · have hey : e y = s := le_antisymm hy.1.2 hball
        have hk := hmax y hy.1.1
        change k y ≤ 1 - c * s ^ 2 + c * e y ^ 2
        rw [hey]
        linarith
      · have heys : e y < s := lt_of_not_ge hball
        have hn : y ∉ U := fun hyU => hy.2 ⟨hyU, heys⟩
        rcases hends hy.1.1 hn with hinner | houter
        · have ht := riemannianEDistOf_toReal_triangle g o y x
            (riemannianEDistOf_ne_top g o y) (riemannianEDistOf_ne_top g y x)
          rw [riemannianEDistOf_comm g y x] at ht
          change d x ≤ d y + e y at ht
          linarith
        · have hk := hkR y houter
          have hss : s ^ 2 ≤ 1 := by nlinarith
          have hcprod := mul_le_mul_of_nonneg_left hss hc.le
          have hp := mul_nonneg hc.le (sq_nonneg (e y))
          change k y ≤ 1 - c * s ^ 2 + c * e y ^ 2
          linarith)
    (by
      intro y hy
      have hh := hcδ.trans_le (hklap y hy.1)
      change c * (4 * m + 2 * m * 1 * 2 + 2) < _
      convert hh using 1
      dsimp only [C]
      ring)
  have hxKx : x ∈ Kx := ⟨hUK hx, by
    change (riemannianEDistOf g x x).toReal ≤ s
    simpa only [riemannianEDistOf_self, ENNReal.toReal_zero] using hs.le⟩
  have hh := hbound x hxKx
  simpa only [riemannianEDistOf_self, ENNReal.toReal_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, add_zero] using hh
end DifferentialGeometry
