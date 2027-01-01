/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.SliceParametrization

/-! # Actual Riemannian coarea density in scalar-adapted parametrizations -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Analysis.Integration.Measure
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Tangential Gram density from the actual full parametrization derivative. -/
def tangentialParametricDensity (g : SmoothRiemannianMetric I M)
    (ψ : EuclideanSpace ℝ (Fin (n + 1)) → M)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  Real.sqrt (Matrix.of fun i j : Fin n => g.inner (ψ y)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ y (EuclideanSpace.single i.succ 1))
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ y (EuclideanSpace.single j.succ 1))).det

omit [IsManifold I ∞ M] in
/-- Adaptation of the actual scalar function gives the exact differential law,
with no separate coordinate-vector assumptions. -/
theorem mvfderiv_scalar_adaptedParametrization
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞ ψ U)
    {f : M → ℝ} (hcoord : ∀ y ∈ U, f (ψ y) = y 0)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ U)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (ψ y)) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    mvfderiv (I := I) f (ψ y)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ y v) = v 0 := by
  have hp := ((hψ y hy).contMDiffAt (U.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hc := mvfderiv_comp_apply y hf hp v
  have he : (f ∘ ψ) =ᶠ[𝓝 y] (fun z => z 0) := by
    filter_upwards [U.isOpen.mem_nhds hy] with z hz
    exact hcoord z hz
  have hd : fderiv ℝ (f ∘ ψ) y = PiLp.proj 2 (fun _ : Fin (n + 1) => ℝ) 0 :=
    he.fderiv_eq.trans (PiLp.proj 2 (fun _ : Fin (n + 1) => ℝ) 0).hasFDerivAt.fderiv
  rw [mvfderiv_eq_fderiv] at hc
  change fderiv ℝ (f ∘ ψ) y v = mvfderiv (I := I) f (ψ y)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ y v) at hc
  exact hc.symm.trans (congrArg (fun L => L v) hd)


/-- The actual full Gram density times the actual metric gradient norm is the
actual tangential Gram density. All vector identities come from the same
scalar-adapted parametrization. -/
theorem immersionDensity_mul_gradient_eq_tangential
    (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞ ψ U)
    {f : M → ℝ} (hcoord : ∀ y ∈ U, f (ψ y) = y 0)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ U)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (ψ y))
    (hi : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ y)) :
    immersionDensity g ψ y * Real.sqrt
      (g.inner (ψ y) (gradientFun g f (ψ y)) (gradientFun g f (ψ y))) =
      tangentialParametricDensity g ψ y := by
  let A := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ y
  have hb : Function.Bijective A := ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) rfl).mp hi⟩
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.map
    (LinearEquiv.ofBijective A.toLinearMap hb)
  have he (i : Fin (n + 1)) : b i = A (EuclideanSpace.single i 1) := by
    exact (Module.Basis.map_apply (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
      (LinearEquiv.ofBijective A.toLinearMap hb) i).trans
      (congrArg A (EuclideanSpace.basisFun_apply (Fin (n + 1)) ℝ i))
  have hh : mvfderiv (I := I) f (ψ y) (b 0) = 1 := by
    rw [he]
    exact (mvfderiv_scalar_adaptedParametrization U hψ hcoord hy hf _).trans (by simp)
  have ht (i : Fin n) : mvfderiv (I := I) f (ψ y) (b i.succ) = 0 := by
    rw [he]
    exact (mvfderiv_scalar_adaptedParametrization U hψ hcoord hy hf _).trans (by simp)
  have hd := sqrt_gram_det_eq_level_density_div_gradient_norm g f (ψ y) b hh ht
  have hp := Real.sqrt_pos.mpr (gradient_norm_sq_pos_of_coordinate g f (ψ y) (b 0) hh)
  have hd' := (eq_div_iff hp.ne').mp hd
  simpa only [he, immersionDensity, tangentialParametricDensity] using hd'

end RicciFlow.Analysis.Manifold.Coarea
