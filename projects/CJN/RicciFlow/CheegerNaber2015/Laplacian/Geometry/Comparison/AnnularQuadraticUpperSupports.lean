/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.AnnularQuadraticCompactBarrier
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.SquaredDistanceUpperSupport

/-! Compact quadratic upper barriers with actual smooth supports through the cut locus. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A compact quadratic barrier centered at an actual annular point has true
upper Laplacian supports at every annular point, including its center and cut locus. -/
theorem exists_compact_annular_quadratic_upper_supports
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o x : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (hx : (riemannianEDistOf g o x).toReal ∈ Ioo 1 2)
    {c s : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hs : 0 < s) (hs1 : s ≤ 1)
    (hsr : s ≤ (riemannianEDistOf g o x).toReal - 1) :
    ∃ (q : M → ℝ) (L : ℝ≥0), HasCompactSupport q ∧
      (∀ y z, edist (q y) (q z) ≤ (L : ℝ≥0∞) * riemannianEDistOf g y z) ∧
      (∀ y, q y ∈ Icc 0 1) ∧
      (∀ y ∈ riemannianClosedBallOf g o 1, q y = 1) ∧
      q x = 1 - c * s ^ 2 ∧
      ∀ y, (riemannianEDistOf g o y).toReal ∈ Ioo 1 2 →
        ∃ ρ : M → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ ρ y ∧ ρ y = q y ∧
          (∀ᶠ z in 𝓝 y, q z ≤ ρ z) ∧
          laplacian (LeviCivita g) g ρ y ≤
            c * (8 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 2) := by
  obtain ⟨q, L, hqc, hqL, hqr, hqi, hqx, hqformula, hqle⟩ :=
    exists_compact_lipschitz_annular_quadratic g hg o x hx hc hc1 hs hs1 hsr
  have hRicx : ricciBoundedBelowOn g (riemannianBallOf g x 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    intro y hy v
    have hxy : (riemannianEDistOf g x y).toReal < 2 :=
      (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g x y)).mp hy
    have ht := riemannianEDistOf_toReal_triangle g o x y
      (riemannianEDistOf_ne_top g o x) (riemannianEDistOf_ne_top g x y)
    have hy6 : y ∈ riemannianBallOf g o 6 :=
      (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g o y)).mpr (by linarith [hx.2])
    simpa only [one_pow, mul_neg_one] using hRic y hy6 v
  obtain ⟨_, _, hQone, hQformula, _⟩ :=
    clipped_quadratic_profile_properties hc hc1 hs.le hs1
  refine ⟨q, L, hqc, hqL, hqr, hqi, hqx, ?_⟩
  intro y hy
  by_cases hyr : s ≤ (riemannianEDistOf g x y).toReal
  · refine ⟨fun _ => 1, contMDiffAt_const, ?_, Eventually.of_forall (fun z => (hqr z).2), ?_⟩
    · rw [hqformula y hy, hQone _ hyr]
    · rw [laplacian_const]
      positivity
  · have hyr' : (riemannianEDistOf g x y).toReal < s := lt_of_not_ge hyr
    obtain ⟨ρ, hρ, hρy, hρle, hρlap⟩ :=
      exists_upper_squared_distance_support_of_local_ricci g hg x
        (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 1) hRicx
        (hyr'.trans_le (hs1.trans (by norm_num)))
    let b := fun z => 1 - c * s ^ 2 + c * ρ z
    have hb : ContMDiffAt I 𝓘(ℝ) ∞ b y :=
      contMDiffAt_const.add (contMDiffAt_const.mul hρ)
    refine ⟨b, hb, ?_, ?_, ?_⟩
    · change 1 - c * s ^ 2 + c * ρ y = q y
      rw [hρy, hqformula y hy, hQformula _ ⟨ENNReal.toReal_nonneg, hyr'.le⟩]
    · filter_upwards [hρle] with z hz
      have hh := mul_le_mul_of_nonneg_left hz hc
      have hqz := hqle z
      dsimp only [b]
      linarith
    · have hnear : ∀ᶠ z in 𝓝 y, MDifferentiableAt I 𝓘(ℝ) ρ z :=
        ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
          (hρ.of_le (by simp))).mono fun _ hz => hz.mdifferentiableAt (by simp)
      have hscaled := laplacian_smul_at (LeviCivita g) g c hnear
        ((gradientFun_contMDiffAt g hρ).mdifferentiableAt (by simp))
      have hbfun : b = fun z => c * ρ z - (c * s ^ 2 - 1) := by
        funext z
        dsimp only [b]
        ring
      have hcs : ContMDiffAt I 𝓘(ℝ) ∞ (fun z => c * ρ z) y :=
        contMDiffAt_const.mul hρ
      have hsub := laplacian_sub_at_of_contMDiffAt (LeviCivita g) g hcs
        (contMDiffAt_const (c := c * s ^ 2 - 1))
      rw [hbfun, hsub, laplacian_const, sub_zero]
      change laplacian (LeviCivita g) g (fun z => c * ρ z) y = _ at hscaled
      rw [hscaled]
      have hh := mul_le_mul_of_nonneg_left hρlap hc
      convert hh using 1
      ring
end DifferentialGeometry
