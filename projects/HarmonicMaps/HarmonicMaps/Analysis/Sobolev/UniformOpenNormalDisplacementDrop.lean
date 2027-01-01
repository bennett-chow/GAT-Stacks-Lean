/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow
import HarmonicMaps.Analysis.Sobolev.ParametricH1Bounds
import HarmonicMaps.Analysis.Sobolev.OpenIntrinsicEnergy
import HarmonicMaps.Analysis.Sobolev.UniformOpenIntrinsicEnergy

import HarmonicMaps.Analysis.Sobolev.UniformOpenNormalRadialDisplacement

/-! # A single original-source normal chart for every displacement

Choose the ambient chart and its corestriction from geometry once, before the
map. Construct one H1 witness before every smaller radius and shifted center.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
local notation "E" => EuclideanSpace ℝ (Fin d)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The normalized actual coordinate displacement is controlled by one shifted
energy drop on [2r,4r] and a quartic curvature error with geometric dependence. -/
theorem exists_uniform_open_normal_chart_displacement_drop
    (g : SmoothRiemannianMetric I M) (p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hd : 0 < d) (x : U) (hx : x.val ∈ riemannianBallOf g p 1) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    let c := (159 / 160 : ℝ) ^ d
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Ψ.source = Metric.ball (0 : E) (2 * ρ) ∧
      Ψ.target = Subtype.val ⁻¹' riemannianBallOf g x (2 * ρ) ∧
      (∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g x z) ∧
      (∀ z ∈ Ψ.source, mfderiv 𝓘(ℝ, E) I Ψ z =
        mfderiv 𝓘(ℝ, E) I (framedExpMap g x) z) ∧
      ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q a)),
        ∃ hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source,
          (∀ a z i, (hv a).weakGrad z i = (g.restrictOpen U).inner (Ψ z)
            ((hu a).weakGrad (Ψ z)) (mfderiv 𝓘(ℝ, E) I Ψ z (EuclideanSpace.single i 1))) ∧
          ∀ (_ : IsIntrinsicDomainStationary hu) {Λ : ℝ},
          (∫ q in riemannianBallOf g p 2,
            ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
              ∂riemannianVolumeMeasure I M g) ≤ Λ →
          ∀ {r : ℝ}, 0 < r → 4 * r ≤ ρ → ∀ ξ : E, ‖ξ‖ ≤ r →
            let m := (d : ℝ)
            let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
            IntegrableOn (fun z => ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2)
              (Metric.ball (0 : E) r) volume ∧
            r ^ (-m) *
              (∫ z in Metric.ball (0 : E) r, ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2) ≤
              (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m)))) *
                (correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (4 * r) -
                  correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * r)) +
              (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2) * M₀ * K ^ 4 * r ^ 4 := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let c := (159 / 160 : ℝ) ^ d
  obtain ⟨Ψ, hsrc, htgt, hval, hdiff, hmaps⟩ :=
    exists_uniform_open_normal_chart_displacement_radial_energy
      g p U hBU hK hι hinj hsec x hx
  obtain ⟨hρ, hρ1, hgeo⟩ := squaredDistance_potential_on_uniform_ball g p hK hι hinj hsec
  have hx' : x.val ∈ riemannianBallOf g p (3 / 2) :=
    riemannianBallOf_mono g p (by norm_num : (1 : ℝ) ≤ 3 / 2) hx
  have hm : 0 < Module.finrank ℝ E := by simpa only [finrank_euclideanSpace_fin] using hd
  refine ⟨Ψ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u hu
  obtain ⟨hv, hgrad, hres⟩ := hmaps hu
  refine ⟨hv, hgrad, ?_⟩
  intro h Λ henergy r hr hrρ ξ hξ
  let m := (d : ℝ)
  let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
  have hc : 0 < c := by dsimp only [c]; positivity
  have hrwin : r < ρ := by linarith
  obtain ⟨hI, hIbound⟩ := hres hr hrwin ξ hξ
  refine ⟨hI, ?_⟩
  have hξΨ : ξ ∈ Ψ.source := by
    rw [hsrc, Metric.mem_ball, dist_zero_right]
    exact hξ.trans_lt (by linarith : r < 2 * ρ)
  have hy : (Ψ ξ : M) ∈ riemannianBallOf g p (3 / 2) := by
    have hxy : (Ψ ξ : M) ∈ riemannianBallOf g x.val (2 * ρ) := by
      change Ψ ξ ∈ Subtype.val ⁻¹' riemannianBallOf g x.val (2 * ρ)
      exact htgt ▸ Ψ.map_source hξΨ
    calc riemannianEDistOf g p (Ψ ξ : M)
        ≤ riemannianEDistOf g p x.val + riemannianEDistOf g x.val (Ψ ξ : M) :=
          riemannianEDistOf_triangle g p x.val (Ψ ξ : M)
      _ < ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal (2 * ρ) := ENNReal.add_lt_add hx hxy
      _ = ENNReal.ofReal (1 + 2 * ρ) :=
          (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).symm
      _ ≤ ENNReal.ofReal (3 / 2 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
  have hY := scaled_intrinsicRadialEnergy_restrictOpen_le_dyadic_drop_on_uniform_ball
    g p U hBU hK hι hinj hsec hm h (Ψ ξ) hy (2 * r)
    (by positivity) (by linarith : 2 * (2 * r) ≤ ρ)
  simp only [finrank_euclideanSpace_fin] at hY
  change (2 * r) ^ (-m) * intrinsicRadialEnergy hu (Ψ ξ) (2 * r) ≤ _ at hY
  have h2pow : (2 : ℝ) ^ m * (2 : ℝ) ^ (-m) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hyfactor : (2 : ℝ) ^ m *
      ((2 * r) ^ (-m) * intrinsicRadialEnergy hu (Ψ ξ) (2 * r)) =
      r ^ (-m) * intrinsicRadialEnergy hu (Ψ ξ) (2 * r) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
    calc
      _ = ((2 : ℝ) ^ m * (2 : ℝ) ^ (-m)) *
          (r ^ (-m) * intrinsicRadialEnergy hu (Ψ ξ) (2 * r)) := by ring
      _ = _ := by rw [h2pow, one_mul]
  have hY' := mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ (2 : ℝ) ^ m)
  rw [hyfactor] at hY'
  have h4r : 2 * (2 * r) = 4 * r := by ring
  rw [h4r] at hY'
  have hballU : riemannianBallOf g x.val r ⊆ U := by
    intro q hq
    exact hBU ((hgeo x.val hx').1 (riemannianBallOf_mono g x.val (by linarith) hq))
  have hball := scaled_energy_ball_restrictOpen_le_correctedIntrinsicDirichletEnergy_double
    g U x K hr hballU hu
  have hbudget := correctedIntrinsicDirichletEnergy_restrictOpen_le_uniform_budget
    g p U hBU hK hι hinj hsec h henergy x hx' (2 * r) (by positivity)
      (by linarith : 2 * r ≤ ρ)
  simp only [finrank_euclideanSpace_fin] at hball hbudget
  have hE : r ^ (2 - m) *
      (∫ q in riemannianBallOf g x.val r,
        ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
          ∂riemannianVolumeMeasure I M g) ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ (m - 2) * M₀ :=
    hball.trans (mul_le_mul_of_nonneg_left hbudget (by positivity))
  have hpower : r ^ (-m) * r ^ 6 = r ^ 4 * r ^ (2 - m) := by
    rw [← Real.rpow_natCast r 6, ← Real.rpow_natCast r 4,
      ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    ring
  have hfinal := mul_le_mul_of_nonneg_left hIbound (Real.rpow_nonneg hr.le (-m))
  change r ^ (-m) * _ ≤ _
  calc
    _ ≤ (2 / c) * (r ^ (-m) * intrinsicRadialEnergy hu (Ψ ξ) (2 * r)) +
        (2 / c) * (46 / 15 : ℝ) ^ 2 * K ^ 4 * r ^ 4 *
          (r ^ (2 - m) * (∫ q in riemannianBallOf g x.val r,
            ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
              ∂riemannianVolumeMeasure I M g)) := by
      convert hfinal using 1
      rw [mul_add]
      congr 1
      · dsimp only [c]
        ring
      · symm
        calc
          _ = (2 / c) * (46 / 15 : ℝ) ^ 2 * K ^ 4 * (r ^ (-m) * r ^ 6) *
              (∫ q in riemannianBallOf g x.val r,
                ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
                  ∂riemannianVolumeMeasure I M g) := by dsimp only [c]; ring
          _ = _ := by rw [hpower]; ring
    _ ≤ (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m)))) *
          (correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (4 * r) -
            correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * r)) +
        (2 / c) * (46 / 15 : ℝ) ^ 2 * K ^ 4 * r ^ 4 *
          ((4 / 3 : ℝ) * (2 : ℝ) ^ (m - 2) * M₀) := by
      have hYr := mul_le_mul_of_nonneg_left hY' (by positivity : 0 ≤ 2 / c)
      have hEr := mul_le_mul_of_nonneg_left hE
        (by positivity : 0 ≤ (2 / c) * (46 / 15 : ℝ) ^ 2 * K ^ 4 * r ^ 4)
      convert add_le_add hYr hEr using 1
      ring
    _ = _ := by
      dsimp only [m, M₀, ρ, c]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
