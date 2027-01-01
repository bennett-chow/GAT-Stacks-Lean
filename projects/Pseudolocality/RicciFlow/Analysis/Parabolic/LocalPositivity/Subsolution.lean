/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalPositivity.SmoothMetric
import RicciFlow.Geometry.Operator.Family.DriftContinuity

/-! # Noncompact strong maximum principle for the actual smooth metric -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [ConnectedSpace M]

/-- A zero of a nonpositive subsolution propagates to the full closed past
slab for the same actual metric, drift and globally lower-bounded potential. -/
theorem nonpositive_subsolution_zero_on_past
    (g : ℝ → SmoothRiemannianMetric I M) {s T : ℝ} (hT : s < T)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (Icc s T ×ˢ univ))
    (X : ℝ → (x : M) → TangentSpace I x)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (Icc s T ×ˢ univ))
    (u : ℝ → M → ℝ)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc s T ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioc s T ×ˢ univ))
    (hu_nonpos : ∀ t ∈ Icc s T, ∀ x, u t x ≤ 0)
    (V : ℝ → M → ℝ) (ell : ℝ)
    (hV : ∀ t ∈ Icc s T, ∀ x, ell ≤ V t x)
    (hu_super : ∀ t ∈ Ioc s T, ∀ x,
      derivWithin (fun q => u q x) (Icc s T) t -
        (laplacian (LeviCivita (g t)) (g t) (u t) x +
          (g t).inner x (X t x) (gradientFun (g t) (u t) x)) ≤ V t x * u t x)
    {y : M} (hy : u T y = 0) :
    ∀ t ∈ Icc s T, ∀ x : M, u t x = 0 := by
  have hneg : ∀ t ∈ Ioc s T, ∀ x,
      V t x * (-u t x) ≤ derivWithin (fun q => -u q x) (Icc s T) t -
        (laplacian (LeviCivita (g t)) (g t) (fun z => -u t z) x +
          (g t).inner x (X t x) (gradientFun (g t) (fun z => -u t z) x)) := by
    intro t ht x
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun z => ⟨ht, mem_univ z⟩)
    have hl : laplacian (LeviCivita (g t)) (g t) (fun z => -u t z) x =
        -laplacian (LeviCivita (g t)) (g t) (u t) x := by
      have heq : (-1 : ℝ) • u t = (fun z => -u t z) := by
        funext z
        simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul]
      have hl := laplacian_const_smul (LeviCivita (g t)) (g t) (-1 : ℝ)
        (hs.mdifferentiable (by simp)) (gradientFun_mdiffAt (g t) hs x)
      rwa [heq, neg_one_mul] at hl
    have hgrad : gradientFun (g t) (fun z => -u t z) x =
        -gradientFun (g t) (u t) x := gradientFun_neg (g t) (hs.mdifferentiable (by simp) x)
    rw [derivWithin.fun_neg, hl, hgrad, map_neg]
    linarith [hu_super t ht x]
  have hz := (strong_maximum_principle_of_smooth_metric g hT hg X hX
    (fun t x => -u t x) hu_cont.neg hu.neg
    (fun t ht x => neg_nonneg.mpr (hu_nonpos t ht x)) V ell hV hneg).2.2 y (by simp [hy])
  intro t ht x
  exact neg_eq_zero.mp (hz t ht x)

end RicciFlow.Analysis.Parabolic
