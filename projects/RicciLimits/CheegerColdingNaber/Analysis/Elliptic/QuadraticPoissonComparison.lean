/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.SquaredDistanceUpperSupport
import CheegerColdingNaber.Analysis.Elliptic.StrictLowerSupportComparison

/-! Poisson comparison with a genuine squared-distance upper barrier. -/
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

/-- Boundary comparison with B+c distance-squared propagates to a compact
Ricci-controlled domain when the actual Poisson forcing exceeds its barrier bound. -/
theorem le_quadratic_distance_barrier_of_laplacian_gt
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K)
    (hUR : ∀ x ∈ U, (riemannianEDistOf g o x).toReal < R)
    {k : M → ℝ} (hkc : ContinuousOn k K) (hks : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ k U)
    {B c : ℝ} (hc : 0 ≤ c)
    (hboundary : ∀ x ∈ K \ U, k x ≤ B + c * (riemannianEDistOf g o x).toReal ^ 2)
    (hklap : ∀ x ∈ U,
      c * (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) +
        2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q * R + 2) <
          laplacian (LeviCivita g) g k x) :
    ∀ x ∈ K, k x ≤ B + c * (riemannianEDistOf g o x).toReal ^ 2 := by
  let d := fun x => (riemannianEDistOf g o x).toReal
  have hd : Continuous d := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o x)).comp
      (continuous_riemannianEDist g o).continuousAt
  have hh := le_on_compact_of_strict_laplacian_lower_supports g hK hU hUK
    (u := fun x => k x - c * d x ^ 2) (v := fun _ => B)
    (hkc.sub (continuousOn_const.mul (hd.continuousOn.pow 2))) continuousOn_const
    contMDiffOn_const (fun x hx => by
      have hb := hboundary x hx
      change k x - c * d x ^ 2 ≤ B
      linarith) (by
      intro x hx
      obtain ⟨ρ, hρ, heq, hupper, hlap⟩ :=
        exists_upper_squared_distance_support_of_local_ricci g hg o hR hq hRic (hUR x hx)
      have hkx := hks.contMDiffAt (hU.mem_nhds hx)
      have hscaled : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => c * ρ y) x :=
        contMDiffAt_const.mul hρ
      refine ⟨fun y => k y - c * ρ y, hkx.sub hscaled, ?_, ?_, ?_⟩
      · change k x - c * ρ x = k x - c * d x ^ 2
        rw [heq]
      · filter_upwards [hupper] with y hy
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left hy hc) _
      · rw [laplacian_const, laplacian_sub_at_of_contMDiffAt (LeviCivita g) g hkx hscaled]
        have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) ρ y :=
          ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
            (hρ.of_le (by simp))).mono fun _ hy => hy.mdifferentiableAt (by simp)
        have hs := laplacian_smul_at (LeviCivita g) g c hnear
          ((gradientFun_contMDiffAt g hρ).mdifferentiableAt (by simp))
        change laplacian (LeviCivita g) g (fun y => c * ρ y) x =
          c * laplacian (LeviCivita g) g ρ x at hs
        rw [hs]
        have hb := mul_le_mul_of_nonneg_left hlap hc
        have hk := hklap x hx
        linarith)
  intro x hx
  have hb : k x - c * d x ^ 2 ≤ B := hh x hx
  linarith
end DifferentialGeometry
