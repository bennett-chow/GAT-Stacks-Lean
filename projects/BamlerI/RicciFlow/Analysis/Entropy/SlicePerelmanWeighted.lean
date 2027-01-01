/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.SlicePerelmanPullback
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Family
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-!
# Signed weighted identities for the actual Perelman density on a closed slice

The canonical potential gives an exact Laplacian identity. Closed-manifold
Green's identity then rewrites the weighted Perelman density, retaining the
actual measure and arbitrary signed smooth weight. No heat equation is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The true canonical potential satisfies the exact density-Laplacian
identity on any smooth metric, in an arbitrary normed model. -/
theorem perelmanPotential_laplacian_density (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ y, 0 < u y)
    {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (x : M) :
    let f := perelmanPotential n τ u
    u x * (laplacian (LeviCivita g) g f x -
      g.inner x (gradientFun g f x) (gradientFun g f x)) =
      -laplacian (LeviCivita g) g u x := by
  let l := fun y => Real.log (u y)
  have hl : ContMDiff I 𝓘(ℝ, ℝ) ∞ l := fun y =>
    (Real.contDiffAt_log.2 (hpos y).ne').comp_contMDiffAt hu.contMDiffAt
  have he : perelmanPotential n τ u = fun y => (-1 : ℝ) • l y -
      ((n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) := by
    rw [perelmanPotential_eq_neg_log hτ hpos]
    funext y
    simp only [smul_eq_mul, neg_mul, one_mul, l]
  have hd := laplacian_log (LeviCivita g) g (hu.mdifferentiable (by simp)) hpos
    (gradientFun_mdiffAt g hu x)
  have hlf : laplacian (LeviCivita g) g (perelmanPotential n τ u) x =
      -laplacian (LeviCivita g) g l x := by
    rw [he]
    erw [laplacian_sub_const (LeviCivita g) g _
      (fun y => (hl.mdifferentiable (by simp) y).const_smul (-1)) x]
    rw [laplacian_const_smul (LeviCivita g) g (-1) (hl.mdifferentiable (by simp))
      (gradientFun_mdiffAt g hl x)]
    ring
  dsimp only
  rw [hlf, potential_grad_sq g n hu hpos hτ x]
  change u x * (-laplacian (LeviCivita g) g (fun y => Real.log (u y)) x - _) = _
  rw [hd]
  field_simp [(hpos x).ne']
  ring

/-- Pointwise decomposition isolates a single actual Laplacian of the density. -/
theorem slicePerelmanV_eq_energy_sub_laplacian (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ y, 0 < u y)
    {τ : ℝ} (hτ : 0 < τ) (x : M) :
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    slicePerelmanV g u τ x =
      τ * (g.inner x (gradientFun g f x) (gradientFun g f x) + metricScalarAt g x) * u x +
      (f x - (Module.finrank ℝ E : ℝ)) * u x -
      2 * τ * laplacian (LeviCivita g) g u x := by
  have hh := perelmanPotential_laplacian_density g hu hpos hτ (Module.finrank ℝ E) x
  dsimp only at hh ⊢
  dsimp only [slicePerelmanV]
  linear_combination 2 * τ * hh

variable [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Green symmetry for the actual Levi-Civita Laplacian and actual volume. -/
theorem integral_mul_laplacian_eq (g : SmoothRiemannianMetric I M)
    {u h : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    (∫ x, h x * laplacian (LeviCivita g) g u x ∂riemannianVolumeMeasure I M g) =
      ∫ x, u x * laplacian (LeviCivita g) g h x ∂riemannianVolumeMeasure I M g := by
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have h₁ := Continuous.integrable_of_hasCompactSupport
    (μ := riemannianVolumeMeasure I M g)
    (hh.continuous.mul (Δ_g_contMDiff g ⟨u, hu⟩).continuous) (HasCompactSupport.of_compactSpace _)
  have h₂ := Continuous.integrable_of_hasCompactSupport
    (μ := riemannianVolumeMeasure I M g)
    (hu.continuous.mul (Δ_g_contMDiff g ⟨h, hh⟩).continuous) (HasCompactSupport.of_compactSpace _)
  have he := green_second_integral_smul_laplacian_sub_eq_zero g hh hu
  erw [integral_sub h₁ h₂] at he
  rw [sub_eq_zero] at he
  simpa only [Pi.mul_apply, laplacian_levi_eq g hu, laplacian_levi_eq g hh] using! he

/-- The exact integrated Perelman decomposition for an arbitrary signed smooth
weight. All integrability follows from the actual compact metric slice. -/
theorem integral_slicePerelmanV_mul (g : SmoothRiemannianMetric I M)
    {u h : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ y, 0 < u y)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) {τ : ℝ} (hτ : 0 < τ) :
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    (∫ x, slicePerelmanV g u τ x * h x ∂riemannianVolumeMeasure I M g) =
      τ * (∫ x, (g.inner x (gradientFun g f x) (gradientFun g f x) + metricScalarAt g x) *
        u x * h x ∂riemannianVolumeMeasure I M g) +
      (∫ x, f x * u x * h x ∂riemannianVolumeMeasure I M g) -
      (Module.finrank ℝ E : ℝ) * (∫ x, u x * h x ∂riemannianVolumeMeasure I M g) -
      2 * τ * (∫ x, u x * laplacian (LeviCivita g) g h x ∂riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := contMDiff_perelmanPotential hu hpos hτ _
  have hE : Continuous (fun x => (g.inner x (gradientFun g f x) (gradientFun g f x) +
      metricScalarAt g x) * u x * h x) :=
    (((normGradSqFun_continuous g hf).add (metricScalar_smooth g).continuous).mul
      hu.continuous).mul hh.continuous
  have hF : Continuous (fun x => f x * u x * h x) :=
    (hf.continuous.mul hu.continuous).mul hh.continuous
  have hM : Continuous (fun x => u x * h x) := hu.continuous.mul hh.continuous
  have hL : Continuous (fun x => h x * laplacian (LeviCivita g) g u x) := by
    simpa only [Pi.mul_apply, laplacian_levi_eq g hu] using!
      hh.continuous.mul (Δ_g_contMDiff g ⟨u, hu⟩).continuous
  have hi {w : M → ℝ} (hw : Continuous w) : Integrable w (riemannianVolumeMeasure I M g) :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ x, τ * ((g.inner x (gradientFun g f x) (gradientFun g f x) + metricScalarAt g x) *
        u x * h x) + f x * u x * h x -
        (Module.finrank ℝ E : ℝ) * (u x * h x) -
        (2 * τ) * (h x * laplacian (LeviCivita g) g u x) ∂riemannianVolumeMeasure I M g := by
      apply integral_congr_ae
      filter_upwards with x
      rw [slicePerelmanV_eq_energy_sub_laplacian g hu hpos hτ x]
      dsimp only [f]
      ring
    _ = _ := by
      erw [integral_sub ((hi hE).const_mul τ |>.add (hi hF) |>.sub
        ((hi hM).const_mul _)) ((hi hL).const_mul _),
        integral_sub ((hi hE).const_mul τ |>.add (hi hF)) ((hi hM).const_mul _),
        integral_add ((hi hE).const_mul τ) (hi hF)]
      simp only [integral_const_mul]
      rw [integral_mul_laplacian_eq g hu hh]

end RicciFlow.Analysis.Entropy
