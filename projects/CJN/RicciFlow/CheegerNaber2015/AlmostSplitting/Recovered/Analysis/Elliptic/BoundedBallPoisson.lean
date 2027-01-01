/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Analysis.Elliptic.AnnularConstructedBounds
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularCutoffConstants
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.RiemannianDistancePoint
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-! Bounded positive Poisson functions from a shifted annular construction. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian
open Geometry.Riemannian.VolumeComparison Analysis Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- A complete locally Ricci-controlled ball with a sufficiently distant point
admits a smooth positive function with Laplacian one and an explicit dimensional
height bound. Smoothness holds on the larger double ball; no boundary trace or
regularity of metric spheres is an input. -/
theorem exists_bounded_smooth_poisson_on_ricci_ball
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o p : M) {R : ℝ} (hR : 0 < R)
    (hfar : 6 * R ≤ (riemannianEDistOf g o p).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (30 * R))
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (16 * R ^ 2))) :
    ∃ G : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ G (riemannianBallOf g o (2 * R)) ∧
      ∀ x ∈ riemannianBallOf g o (2 * R),
        R ^ 2 ≤ G x ∧
          G x ≤ (1 + 16 / annularCutoffForcing (Module.finrank ℝ E)) * R ^ 2 ∧
          laplacian (LeviCivita g) g G x = 1 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hd (y z : M) : (riemannianEDistOf g y z).toReal = dist y z := rfl
  obtain ⟨z, hz⟩ := exists_riemannian_point_at_distance g hg o p
    (show 0 ≤ 6 * R by positivity) hfar
  have hoz : dist o z = 6 * R := by
    have hh := congrArg ENNReal.toReal hz
    simpa only [hd, ENNReal.toReal_ofReal (show 0 ≤ 6 * R by positivity)] using hh
  let a := ((4 * R)⁻¹) ^ 2
  have ha : 0 < a := sq_pos_of_pos (inv_pos.mpr (by positivity))
  let g' := scaleMetric a ha g
  have hsqrt : Real.sqrt a = (4 * R)⁻¹ := Real.sqrt_sq (by positivity)
  have hd' (y z : M) : (riemannianEDistOf g' y z).toReal = dist y z / (4 * R) := by
    rw [show riemannianEDistOf g' y z =
      ENNReal.ofReal (Real.sqrt a) * riemannianEDistOf g y z from edistOf_scale a ha g y z,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), hsqrt, hd]
    ring
  have hball (t : ℝ) : riemannianBallOf g' z t = riemannianBallOf g z (t * (4 * R)) := by
    have hh := riemannianBallOf_scaleMetric a ha g z (t * (4 * R))
    have heq : Real.sqrt a * (t * (4 * R)) = t := by rw [hsqrt]; field_simp
    rwa [heq] at hh
  have hRic' : ricciBoundedBelowOn g' (riemannianBallOf g' z 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) := by
    intro x hx v
    rw [hball] at hx
    have hzx : dist z x < 6 * (4 * R) := ENNReal.toReal_lt_of_lt_ofReal hx
    have hox : dist o x < 30 * R := by linarith [dist_triangle o z x]
    have hx' : x ∈ riemannianBallOf g o (30 * R) :=
      (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g o x)).mpr hox
    have hh := hRic x hx' v
    change -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (scaleMetric a ha g).inner x v v ≤
      ricciTensor (scaleMetric a ha g) x v v
    rw [scaleMetric_inner, ricciTensor_scaleMetric]
    convert hh using 1
    dsimp only [a]
    field_simp
    ring
  let δ := annularCutoffForcing (Module.finrank ℝ E)
  have hδ := (annular_cutoff_forcing_gap_properties (Module.finrank ℝ E)).1
  obtain ⟨d, u, k, _, _, _, _, _, hk, _, _, _, hklap, hkbound⟩ :=
    exists_annular_smooth_poisson_boundary_data_bounds g' (hg.scaleMetric a ha) hn z
      hRic' hδ.le (annular_cutoff_forcing_gap_properties (Module.finrank ℝ E)).2.1
  let U := riemannianBallOf g o (2 * R)
  let D := {x | (riemannianEDistOf g' z x).toReal ∈ Ioo 1 2}
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hUD : U ⊆ D := by
    intro x hx
    have hox : dist o x < 2 * R := ENNReal.toReal_lt_of_lt_ofReal hx
    have hzx₁ : 4 * R < dist z x := by
      have hh := dist_triangle o x z
      rw [dist_comm x z, hoz] at hh
      linarith
    have hzx₂ : dist z x < 8 * R := by
      have hh := dist_triangle z o x
      rw [dist_comm z o, hoz] at hh
      linarith
    change (riemannianEDistOf g' z x).toReal ∈ Ioo 1 2
    rw [hd']
    exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith),
      (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  have hks : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ k U := hk.mono hUD
  let c := 16 * R ^ 2 / δ
  have hc : 0 ≤ c := by dsimp only [c, δ]; positivity
  let G := fun x => R ^ 2 + c * k x
  have hG : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ G U :=
    contMDiffOn_const.add (contMDiffOn_const.mul hks)
  refine ⟨G, hG, ?_⟩
  intro x hx
  have hxd := hUD hx
  have hb := hkbound x hxd
  have hprofile := (annular_exponential_profile_properties
    (m := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)
    (by norm_num : (1 : ℝ) < 2)).2.2.2.2.2.1 _ ⟨hxd.1.le, hxd.2.le⟩
  have hk0 : 0 ≤ k x := hprofile.1.trans hb.1
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [G]
    exact le_add_of_nonneg_right (mul_nonneg hc hk0)
  · have hh : c * k x ≤ c := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hb.2 hc
    calc
      G x = R ^ 2 + c * k x := rfl
      _ ≤ R ^ 2 + c := by linarith
      _ = (1 + 16 / annularCutoffForcing (Module.finrank ℝ E)) * R ^ 2 := by
        dsimp only [c, δ]
        ring
  · have hkx := hks.contMDiffAt (hU.mem_nhds hx)
    have hgrad := (gradientFun_contMDiffAt g hkx).mdifferentiableAt (by simp)
    have hscaled := hklap x hxd
    change laplacian (LeviCivita (scaleMetric a ha g)) (scaleMetric a ha g) k x = δ at hscaled
    have hconn : LeviCivita (scaleMetric a ha g) = LeviCivita g := lcConn_scaleMetric a ha g
    rw [hconn, laplacian_scaleMetric a ha (LeviCivita g) g hgrad] at hscaled
    dsimp only [a] at hscaled
    rw [inv_pow, inv_inv] at hscaled
    have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) k y :=
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
        (hkx.of_le (by simp))).mono fun _ hy => hy.mdifferentiableAt (by simp)
    have hmul := laplacian_smul_at (LeviCivita g) g c hnear hgrad
    have hck := (contMDiffAt_const (c := c)).mul hkx
    have hcnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => c * k z) y :=
      hnear.mono fun _ hy => mdifferentiableAt_const.mul hy
    have hadd := laplacian_add_const (LeviCivita g) g (R ^ 2) hcnear
      ((gradientFun_contMDiffAt g hck).mdifferentiableAt (by simp))
    change laplacian (LeviCivita g) g G x =
      laplacian (LeviCivita g) g (c • k) x at hadd
    rw [hadd, hmul]
    calc
      c * laplacian (LeviCivita g) g k x =
          ((4 * R) ^ 2 * laplacian (LeviCivita g) g k x) / δ := by dsimp only [c]; ring
      _ = δ / δ := by rw [hscaled]
      _ = 1 := div_self hδ.ne'
end DifferentialGeometry
