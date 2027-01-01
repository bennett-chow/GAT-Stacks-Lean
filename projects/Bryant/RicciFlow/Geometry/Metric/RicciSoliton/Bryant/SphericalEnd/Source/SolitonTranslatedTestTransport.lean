/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.ConjugateHeatLocalIsometry
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # Transporting compact heat tests through translated physical charts -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SteadyTranslation
variable {E F H H' P M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  [T2Space P] [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ P] [T2Space P]
  [IsManifold J ∞ M] in
/-- The push-forward of a compactly supported test under a partial diffeomorphism
is genuinely smooth across the edge of its target. Its support is contained in
the compact transported support. -/
theorem exists_smooth_transported_test
    (φ : PartialDiffeomorph I J P M ∞) (f : P → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ φ.source) :
    ∃ u : M → ℝ, ContMDiff J 𝓘(ℝ) ∞ u ∧ HasCompactSupport u ∧
      tsupport u ⊆ φ '' tsupport f ∧ (∀ x ∈ φ.source, u (φ x) = f x) ∧
      ∀ y ∉ φ.target, u y = 0 := by
  classical
  let u (y : M) := if y ∈ φ.target then f (φ.toPartialEquiv.symm y) else 0
  let K := φ '' tsupport f
  have hK : IsCompact K := hc.image_of_continuousOn (φ.contMDiffOn_toFun.continuousOn.mono hs)
  have hKT : K ⊆ φ.target := image_subset_iff.mpr fun x hx => φ.toPartialEquiv.map_source (hs hx)
  have hout (y : M) (hy : y ∉ K) : u y = 0 := by
    by_cases he : y ∈ φ.target
    · simp only [u, ite_eq_left he]
      apply image_eq_zero_of_notMem_tsupport
      exact fun hx => hy ⟨_,hx,φ.toPartialEquiv.right_inv he⟩
    · simp [u,he]
  have hEq : ∀ x ∈ φ.source, u (φ x) = f x := by
    intro x hx
    simp only [u, ite_eq_left (φ.toPartialEquiv.map_source hx), φ.toPartialEquiv.left_inv hx]
  have hsu : tsupport u ⊆ K :=
    closure_minimal (fun y hy => by_contra (fun h => hy (hout y h))) hK.isClosed
  refine ⟨u,?_,hK.of_isClosed_subset isClosed_closure hsu,hsu,hEq,fun y hy => hout y
    (fun h => hy (hKT h))⟩
  intro y
  by_cases hy : y ∈ φ.target
  · have hsmooth := hf.contMDiffAt.comp y
      (φ.contMDiffOn_invFun.contMDiffAt (φ.open_target.mem_nhds hy))
    apply hsmooth.congr_of_eventuallyEq
    filter_upwards [φ.open_target.mem_nhds hy] with x hx
    simp only [u, ite_eq_left hx, Function.comp_apply]
    rfl
  · have he := hK.isClosed.isOpen_compl.mem_nhds (show y ∉ K from fun h => hy (hKT h))
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with z hz
    exact hout z hz

/-- Uniform bounds for the actual source Laplacian of a compact test transfer
to every point of the entire ambient stage, including points beyond the chart. -/
theorem abs_sliceLaplacian_transported_test [BoundarylessManifold I P] [BoundarylessManifold J M]
    (g : ℝ → SmoothRiemannianMetric I P) (G : ℝ → SmoothRiemannianMetric J M)
    (φ : PartialDiffeomorph I J P M ∞) {t C : ℝ} (hC : 0 ≤ C)
    (hinner : ∀ x ∈ φ.source, ∀ v w : TangentSpace I x,
      (G t).inner (φ x) (mfderiv I J (φ : P → M) x v) (mfderiv I J (φ : P → M) x w) =
        (g t).inner x v w)
    (f : P → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (u : M → ℝ) (hu : ContMDiff J 𝓘(ℝ) ∞ u) (hs : tsupport u ⊆ φ.target)
    (hEq : ∀ x ∈ φ.source, u (φ x) = f x)
    (hΔ : ∀ x ∈ φ.source, |sliceLaplacian g t f x| ≤ C) :
    ∀ y, |sliceLaplacian G t u y| ≤ C := by
  intro y
  by_cases hy : y ∈ φ.target
  · let x := φ.toPartialEquiv.symm y
    have hx : x ∈ φ.source := φ.toPartialEquiv.map_target hy
    have hxy : φ x = y := φ.toPartialEquiv.right_inv hy
    have hloc : IsLocalDiffeomorphOn I J ∞ (φ : P → M) φ.source :=
      fun a => φ.isLocalDiffeomorphAt _ _ _ a.2
    have hnat := sliceLaplacian_comp_of_contMDiffAt g G t φ.open_source hloc hinner hx
      hu.contMDiffAt
    have hcomp : ContMDiffAt I 𝓘(ℝ) ∞ (u ∘ φ) x :=
      hu.contMDiffAt.comp _ (φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hx))
    have heq := laplacian_congr_of_eventuallyEq (LeviCivita (g t)) (g t) hcomp hf.contMDiffAt
      (Filter.eventually_of_mem (φ.open_source.mem_nhds hx) fun q hq => hEq q hq)
    rw [← hxy, ← hnat]
    change |laplacian (LeviCivita (g t)) (g t) (u ∘ φ) x| ≤ C
    rw [heq]
    exact hΔ x hx
  · have he := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (G t)) (G t)
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hs h)))).1
    change |laplacian _ (G t) u y| ≤ C
    rwa [he, abs_zero]

end BryantBlueprint.SteadyTranslation
