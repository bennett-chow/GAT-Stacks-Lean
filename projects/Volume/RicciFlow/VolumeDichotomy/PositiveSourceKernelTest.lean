/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceViscosity
import RicciFlow.VolumeDichotomy.PositiveSourceKernelTrace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Testing the moving-volume distribution inequality against the original conjugate density -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At a point where the spatial cutoff is one on a neighborhood, the
adjoint of the localized conjugate density is exactly the time-test derivative
times the same density. -/
theorem IsConjugateFundamentalDensity.adjoint_localized_time_test
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {p : M}
    {k : ℝ → M → ℝ} (H : IsConjugateFundamentalDensity G l h p k) {t : ℝ} (ht : t ∈ Ioo l h)
    {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (x : M) (hone : ∀ᶠ y in 𝓝 x, χ y = 1) :
    let ψ := fun s y => η s*k s y*χ y
    deriv (fun s => ψ s x) t + laplacian (LeviCivita (G t)) (G t) (ψ t) x -
      metricScalarAt (G t) x*ψ t x = deriv η t*k t x := by
  intro ψ
  have hχ := hone.self_of_nhds
  have hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (k t) := by
    apply contMDiffOn_univ.mp
    exact H.smooth.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun y _ => ⟨ht,mem_univ y⟩)
  have hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ t) := (contMDiff_const.mul hk).mul χ.contMDiff
  have heq : ψ t =ᶠ[𝓝 x] (η t) • k t := by
    filter_upwards [hone] with y hy
    simp only [ψ,hy,mul_one,Pi.smul_apply,smul_eq_mul]
  have hl := laplacian_congr_of_eventuallyEq (LeviCivita (G t)) (G t) hψ.contMDiffAt
    ((contMDiff_const.mul hk).contMDiffAt) heq
  have hs := laplacian_const_smul (LeviCivita (G t)) (G t) (η t)
    (hk.mdifferentiable (by simp)) ((gradientFun_contMDiffAt (G t)
      (hk.contMDiffAt (x := x))).mdifferentiableAt (by simp))
  have hd := (((hη.differentiable (by simp) t).hasDerivAt.mul (H.backward t ht x)).mul_const (χ
    x)).deriv
  have hs' : laplacian (LeviCivita (G t)) (G t)
      ((fun _ : M => η t) * k t) x =
        η t * laplacian (LeviCivita (G t)) (G t) (k t) x := by
    simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def] using hs
  change deriv (fun s => η s * k s x * χ x) t = _ at hd
  rw [hl,hs']
  dsimp only [ψ]
  change deriv (fun s => ψ s x) t = _ at hd
  rw [hd,hχ]
  ring

omit [T2Space M] [SigmaCompactSpace M] in
/-- The spatial localization preserves the entire source on its support.
The constant error multiplies the actual cutoff mass. -/
theorem positiveSource_localized_source_eq (ν : Measure M) {A χ : M → ℝ}
    (hA : Integrable A ν) (hχ : Integrable χ ν) {K : Set M}
    (hzero : ∀ x ∉ K, A x = 0) (hone : ∀ x ∈ K, χ x = 1) (C η : ℝ) :
    (∫ x, ((A x-C)*η)*χ x ∂ν) = ((∫ x, A x ∂ν)-C*(∫ x, χ x ∂ν))*η := by
  have heq : (fun x => ((A x-C)*η)*χ x) = fun x => (A x-C*χ x)*η := by
    funext x
    by_cases hx : x ∈ K
    · rw [hone x hx]; ring
    · rw [hzero x hx]; ring
  rw [heq,integral_mul_const,integral_sub hA (hχ.const_mul C),integral_const_mul]

end RicciFlow.VolumeDichotomy
