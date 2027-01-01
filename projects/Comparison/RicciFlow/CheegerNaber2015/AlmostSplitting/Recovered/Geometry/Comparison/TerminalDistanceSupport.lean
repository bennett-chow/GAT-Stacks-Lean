/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.RiemannianDistanceComparison

/-! Distance supports from curvature near the target, with a potentially remote pole. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open DifferentialGeometry.Geometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- Local Ricci control near x gives an upper support of distance from a remote
pole. Curvature is controlled only on B_(r+3s)(o); the pole need not lie there. -/
theorem exists_upper_riemannian_distance_support_of_nearby_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o p x : M)
    {r s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q)
    (hxr : (riemannianEDistOf g o x).toReal ≤ r)
    (hfar : s ≤ (riemannianEDistOf g p x).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (r + 3 * s))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    ∃ ρ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ρ x ∧
      ρ x = (riemannianEDistOf g p x).toReal ∧
      (∀ᶠ y in 𝓝 x, (riemannianEDistOf g p y).toReal ≤ ρ y) ∧
      normGradSqFun g ρ x = 1 ∧
      laplacian (LeviCivita g) g ρ x ≤
        2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / s +
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hd (y z : M) : (riemannianEDistOf g y z).toReal = dist y z := rfl
  let D := (riemannianEDistOf g x p).toReal
  have hsD : s ≤ D := by
    dsimp only [D]
    rwa [riemannianEDistOf_comm]
  have h0D : (0 : ℝ) ∈ Icc 0 D := ⟨le_rfl, ENNReal.toReal_nonneg⟩
  have hDD : D ∈ Icc 0 D := ⟨ENNReal.toReal_nonneg, le_rfl⟩
  obtain ⟨γ, h0, hD, _, hγ⟩ := exists_distance_parametrized_minimizer_of_complete g hg x p
  let z := γ s
  have hxz : dist x z = s := by
    change (riemannianEDistOf g x (γ s)).toReal = s
    have hh := congrArg ENNReal.toReal (hγ 0 h0D s ⟨hs.le, hsD⟩)
    simpa only [h0, zero_sub, abs_neg, abs_of_pos hs, ENNReal.toReal_ofReal hs.le] using hh
  have hzp : dist z p = D - s := by
    have hh := congrArg ENNReal.toReal (hγ D hDD s ⟨hs.le, hsD⟩)
    rw [hD, riemannianEDistOf_comm, abs_of_nonneg (sub_nonneg.mpr hsD),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hsD)] at hh
    exact hh
  have hzx : (riemannianEDistOf g z x).toReal = s := by rw [hd, dist_comm, hxz]
  have hne : z ≠ x := by
    intro h
    have hh : (0 : ℝ) = s := by simpa only [h, dist_self] using hxz
    linarith
  have hRicz : ricciBoundedBelowOn g (riemannianBallOf g z (2 * s))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    intro y hy v
    have hzy : dist z y < 2 * s := ENNReal.toReal_lt_of_lt_ofReal hy
    have hoy : dist o y < r + 3 * s := by
      have ht := dist_triangle o z y
      have ht' := dist_triangle o x z
      rw [hxz] at ht'
      change dist o x ≤ r at hxr
      linarith
    apply hRic y _ v
    exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g o y)).mpr hoy
  obtain ⟨ρ, hρ, hρx, hup, hunit, hlap⟩ :=
    exists_upper_riemannian_distance_support_of_local_ricci g hg z hq hRicz hne
      (by rw [hzx]; linarith)
  let c := (riemannianEDistOf g p z).toReal
  let F := fun y => c + ρ y
  have hF : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ F x := contMDiffAt_const.add hρ
  refine ⟨F, hF, ?_, ?_, ?_, ?_⟩
  · dsimp only [F, c]
    rw [hρx, hzx, hd, dist_comm p z, hzp]
    change D - s + s = dist p x
    rw [sub_add_cancel, dist_comm p x]
    rfl
  · filter_upwards [hup] with y hy
    have ht := dist_triangle p z y
    change dist z y ≤ ρ y at hy
    change dist p y ≤ c + ρ y
    dsimp only [c]
    change dist p y ≤ dist p z + ρ y
    linarith
  · have hh : gradientFun g F x = gradientFun g ρ x := by
      dsimp only [F]
      rw [gradientFun_add g mdifferentiableAt_const (hρ.mdifferentiableAt (by simp)),
        gradientFun_const, zero_add]
    change g.inner x (gradientFun g F x) (gradientFun g F x) = 1
    rw [hh]
    exact hunit
  · have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) ρ y :=
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
        (hρ.of_le (by simp))).mono fun _ hy => hy.mdifferentiableAt (by simp)
    have hh := laplacian_add_const (LeviCivita g) g c hnear
      ((gradientFun_contMDiffAt g hρ).mdifferentiableAt (by simp))
    change laplacian (LeviCivita g) g F x = _ at hh
    rw [hh]
    simpa only [hzx] using hlap
end DifferentialGeometry
