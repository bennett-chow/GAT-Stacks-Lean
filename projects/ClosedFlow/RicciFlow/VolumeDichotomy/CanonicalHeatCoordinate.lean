/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarRegularity
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! Canonical caloric and centered coordinates from the normalized soliton identities. -/
noncomputable section
open Set MeasureTheory Filter DifferentialGeometry Manifold
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

def scalarCanonicalHeat {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (t : ℝ) (x : M) : ℝ :=
  scalarCanonicalPotential hn t x + 2 * t

def scalarCanonicalCoordinate {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (x : M) (t : ℝ) (y : M) : ℝ :=
  (scalarCanonicalHeat hn t y - f x) / Real.sqrt (f x)

theorem scalarCanonicalPotential_smooth {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f) (t : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (scalarCanonicalPotential hn t) :=
  contMDiff_const.mul (canonicalPotential g f 1 hn.1 hn.2.1 t).contMDiff

theorem scalarCanonicalHeat_smooth {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f) (t : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (scalarCanonicalHeat hn t) :=
  (scalarCanonicalPotential_smooth hn t).add contMDiff_const

theorem scalarCanonicalCoordinate_smooth {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f) (x : M) (t : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (scalarCanonicalCoordinate hn x t) := by
  exact ((scalarCanonicalHeat_smooth hn t).sub contMDiff_const).div_const _

theorem scalarCanonicalHeat_zero {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f) (x : M) :
    scalarCanonicalHeat hn 0 x = f x := by
  simp [scalarCanonicalHeat, scalarCanonicalPotential, canonicalPotential_zero]

theorem scalarCanonicalPotential_nonneg {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    {t : ℝ} (ht : t < 1) (x : M) : 0 ≤ scalarCanonicalPotential hn t x := by
  apply mul_nonneg (by linarith)
  exact normalizedGradientRicciSoliton_potential_nonneg hn _

omit [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem affine_gradient (G : SmoothRiemannianMetric I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (a b : ℝ) (y : M) :
    gradientFun G (fun z => a * u z + b) y = a • gradientFun G u y := by
  have hmul : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => a * u z) y :=
    mdifferentiableAt_const.mul (hu.mdifferentiable (by simp) y)
  rw [gradientFun_add G hmul mdifferentiableAt_const]
  rw [gradientFun_const, add_zero]
  exact gradientFun_const_smul G a (hu.mdifferentiable (by simp) y)

omit [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem affine_normGradSq (G : SmoothRiemannianMetric I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (a b : ℝ) (y : M) :
    normGradSqFun G (fun z => a * u z + b) y = a^2 * normGradSqFun G u y := by
  simp only [normGradSqFun_def, ← gradient_eq_gradFun]
  rw [affine_gradient G u hu a b y]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

theorem scalarCanonicalHeat_gradient_identity {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    {t : ℝ} (ht : t < 1) (x : M) :
    normGradSqFun (scalarCanonicalMetric hn t) (scalarCanonicalHeat hn t) x =
      scalarCanonicalPotential hn t x - (1-t)^2 * scalarCanonicalScalar hn t x := by
  have htd : t ∈ canonicalTimeDomain 1 := by
    rw [mem_canonicalTimeDomain_iff]; linarith
  have hC : ∀ y : M, metricScalarAt g y +
      g.inner y (gradFun g f y) (gradFun g f y) - 1 * f y = 0 := by
    intro y
    have hh := hn.2.2 y
    simpa only [normGradSqFun_def, one_mul, sub_eq_zero] using hh
  have hham := canonicalMetric_hamilton_constant_scaled g f 1 hn.1 hn.2.1 htd 0 hC x
  rw [← canonicalMetricFamily_eq g f 1 hn.1 hn.2.1 htd] at hham
  change scalarCanonicalScalar hn t x +
    normGradSqFun (scalarCanonicalMetric hn t) (canonicalPotential g f 1 hn.1 hn.2.1 t) x -
    (1 / (1 - 1*t)) * canonicalPotential g f 1 hn.1 hn.2.1 t x = _ at hham
  have ha := affine_normGradSq (scalarCanonicalMetric hn t)
    (canonicalPotential g f 1 hn.1 hn.2.1 t)
    (canonicalPotential g f 1 hn.1 hn.2.1 t).contMDiff (1-t) (2*t) x
  change normGradSqFun (scalarCanonicalMetric hn t)
    (fun z => (1-t) * canonicalPotential g f 1 hn.1 hn.2.1 t z + 2*t) x = _
  rw [ha]
  dsimp only [scalarCanonicalPotential]
  have hτ : 1-t ≠ 0 := by linarith
  simp only [one_mul, zero_div] at hham
  field_simp at hham
  nlinarith

theorem scalarCanonicalScalar_nonneg {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    {t : ℝ} (ht : t < 1) (x : M) : 0 ≤ scalarCanonicalScalar hn t x := by
  have htd : t ∈ canonicalTimeDomain 1 := by
    rw [mem_canonicalTimeDomain_iff]; linarith
  dsimp only [scalarCanonicalScalar, scalarCanonicalMetric]
  rw [canonicalMetricFamily_eq g f 1 hn.1 hn.2.1 htd,
    canonicalMetric_scalar g f 1 hn.1 hn.2.1 htd]
  exact mul_nonneg (inv_nonneg.mpr (by linarith))
    (normalizedGradientRicciSoliton_scalar_nonneg hn _)

theorem scalarCanonicalRicciSq_nonneg {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    (t : ℝ) (x : M) : 0 ≤ scalarCanonicalRicciSq hn t x :=
  Tensor0SBundle.normSq0S_nonneg (scalarCanonicalMetric hn t) x 2 _

omit [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem affine_laplacian (G : SmoothRiemannianMetric I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (a b : ℝ) (y : M) :
    laplacian (LeviCivita G) G (fun z => a*u z+b) y =
      a * laplacian (LeviCivita G) G u y := by
  have hav : ContMDiff I 𝓘(ℝ, ℝ) ∞ (a • u) := contMDiff_const.mul hu
  have heq : (fun z => a*u z+b) = (fun z => b+(a • u) z) := by
    funext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, laplacian_add_const (LeviCivita G) G b
    (Filter.Eventually.of_forall (fun z => hav.mdifferentiable (by simp) z))
    ((gradientFun_contMDiffAt G (hav.contMDiffAt)).mdifferentiableAt (by simp)),
    laplacian_const_smul (LeviCivita G) G a
    (hu.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt G (hu.contMDiffAt)).mdifferentiableAt (by simp))]

theorem scalarCanonicalHeat_heat {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {t : ℝ} (ht : t < 1) (y : M) :
    HasDerivAt (fun s => scalarCanonicalHeat hn s y)
      (laplacian (LeviCivita (scalarCanonicalMetric hn t))
        (scalarCanonicalMetric hn t) (scalarCanonicalHeat hn t) y) t := by
  have htd : t ∈ canonicalTimeDomain 1 := by
    rw [mem_canonicalTimeDomain_iff]; linarith
  have hder := canonicalMetricFamily_potential_evolution g f 1 hn.1 hn.2.1 htd y
  have htrace := gradientRicciSoliton_trace
    (canonicalMetricFamily_gradientRicciSoliton g f 1 hn.1 hn.2.1 htd) y
  have hτ : 1-t ≠ 0 := by linarith
  have hcalc := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul hder).add
    ((hasDerivAt_id t).const_mul 2)
  have hlap := affine_laplacian (scalarCanonicalMetric hn t)
    (canonicalPotential g f 1 hn.1 hn.2.1 t)
    (canonicalPotential g f 1 hn.1 hn.2.1 t).contMDiff (1-t) (2*t) y
  have hgrad := scalarCanonicalHeat_gradient_identity hn ht y
  have hham := canonicalMetric_hamilton_constant_scaled g f 1 hn.1 hn.2.1 htd 0
    (fun z => by have hh := hn.2.2 z
                 simpa only [normGradSqFun_def, one_mul, sub_eq_zero] using hh) y
  rw [← canonicalMetricFamily_eq g f 1 hn.1 hn.2.1 htd] at hham
  change HasDerivAt (fun s => scalarCanonicalHeat hn s y) _ t at hcalc
  convert hcalc using 1
  change laplacian (LeviCivita (scalarCanonicalMetric hn t))
    (scalarCanonicalMetric hn t)
    (fun z => (1-t)*canonicalPotential g f 1 hn.1 hn.2.1 t z+2*t) y = _
  rw [hlap]
  have hraw : ΔG (I := I) (scalarCanonicalMetric hn t)
      (canonicalPotential g f 1 hn.1 hn.2.1 t) y =
      laplacian (LeviCivita (scalarCanonicalMetric hn t)) (scalarCanonicalMetric hn t)
        (canonicalPotential g f 1 hn.1 hn.2.1 t : M → ℝ) y :=
    (laplacian_levi_eq (I := I) (scalarCanonicalMetric hn t)
      (canonicalPotential g f 1 hn.1 hn.2.1 t).contMDiff y).symm
  change metricScalarAt (scalarCanonicalMetric hn t) y +
    ΔG (I := I) (scalarCanonicalMetric hn t)
      (canonicalPotential g f 1 hn.1 hn.2.1 t) y = _ at htrace
  rw [hraw] at htrace
  change metricScalarAt (scalarCanonicalMetric hn t) y +
    laplacian (LeviCivita (scalarCanonicalMetric hn t)) (scalarCanonicalMetric hn t)
      (canonicalPotential g f 1 hn.1 hn.2.1 t) y = _ at htrace
  rw [hdim] at htrace
  simp only [one_mul, zero_div, Nat.cast_ofNat] at htrace hham
  field_simp at htrace hham
  change (1-t) * (metricScalarAt (scalarCanonicalMetric hn t) y +
    normGradSqFun (scalarCanonicalMetric hn t)
      (canonicalPotential g f 1 hn.1 hn.2.1 t) y) -
      canonicalPotential g f 1 hn.1 hn.2.1 t y = (1-t)*0 at hham
  change (1-t) * laplacian (LeviCivita (scalarCanonicalMetric hn t))
    (scalarCanonicalMetric hn t) (canonicalPotential g f 1 hn.1 hn.2.1 t) y =
    (0-1) * canonicalPotential g f 1 hn.1 hn.2.1 t y +
    (1-t) * normGradSqFun (scalarCanonicalMetric hn t)
      (canonicalPotential g f 1 hn.1 hn.2.1 t) y + 2*1
  nlinarith

theorem scalarCanonicalCoordinate_heat {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {t : ℝ} (ht : t < 1) (x y : M) :
    HasDerivAt (fun s => scalarCanonicalCoordinate hn x s y)
      (laplacian (LeviCivita (scalarCanonicalMetric hn t))
        (scalarCanonicalMetric hn t) (scalarCanonicalCoordinate hn x t) y) t := by
  have hder := ((scalarCanonicalHeat_heat hn hdim ht y).sub_const (f x)).div_const
    (Real.sqrt (f x))
  have hlap := affine_laplacian (scalarCanonicalMetric hn t) (scalarCanonicalHeat hn t)
    (scalarCanonicalHeat_smooth hn t) (Real.sqrt (f x))⁻¹
    (-f x / Real.sqrt (f x)) y
  have heq : scalarCanonicalCoordinate hn x t =
      fun z => (Real.sqrt (f x))⁻¹ * scalarCanonicalHeat hn t z +
        (-f x / Real.sqrt (f x)) := by
    funext z; dsimp only [scalarCanonicalCoordinate]; ring
  rw [heq, hlap]
  convert hder using 1
  · rfl
  · ring

theorem scalarCanonicalCoordinate_gradient_identity {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    {t : ℝ} (ht : t < 1) (x y : M) (hx : 0 < f x) :
    normGradSqFun (scalarCanonicalMetric hn t) (scalarCanonicalCoordinate hn x t) y =
      (scalarCanonicalPotential hn t y - (1-t)^2 * scalarCanonicalScalar hn t y) / f x := by
  have heq : scalarCanonicalCoordinate hn x t =
      fun z => (Real.sqrt (f x))⁻¹ * scalarCanonicalHeat hn t z +
        (-f x / Real.sqrt (f x)) := by
    funext z; dsimp only [scalarCanonicalCoordinate]; ring
  rw [heq, affine_normGradSq (scalarCanonicalMetric hn t) (scalarCanonicalHeat hn t)
    (scalarCanonicalHeat_smooth hn t), scalarCanonicalHeat_gradient_identity hn ht y]
  rw [inv_pow, Real.sq_sqrt hx.le]
  ring

end RicciFlow.VolumeDichotomy
