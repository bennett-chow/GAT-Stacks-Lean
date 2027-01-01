/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.TransportScalarExtension
import DifferentialGeometry.Geometry.Operator.CutoffSupport
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import DifferentialGeometry.Geometry.Operator.Gradient.PullbackAt
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # Actual operator jets of the transported cutoff scalar

The inside identities use the actual metric pullback germ. Outside the compact
image the time derivative and spatial operators vanish, so the heat residual is
zero while the scalar Gram defect is exactly one.
-/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N] [IsManifold I ∞ M] [IsManifold I ∞ N]
  [T2Space M] [T2Space N]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsManifold I ∞ N] [T2Space M] [T2Space N] in
private theorem transportedScalar_smoothAt
    (Φ : PartialDiffeomorph I I M N ∞) (v : ℝ → M → ℝ) {x : M}
    (hx : x ∈ Φ.source) (t : ℝ) (hv : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (v t) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (transportedScalar Φ v t) (Φ x) := by
  have hi : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (v t ∘ Φ.symm) (Φ x) := by
    apply ContMDiffAt.comp (Φ x) _
      (Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source' hx)))
    have hleft : Φ.symm (Φ x) = x := Φ.left_inv' hx
    simpa only [hleft] using hv
  exact hi.congr_of_eventuallyEq (transportedScalar_eventuallyEq Φ v (Φ.map_source' hx) t)

/-- Exact closed-source Laplacian, obtained from the actual comparison metric,
not from an assumed convergence of the operator values. -/
theorem transportedScalar_laplacian
    (Φ : PartialDiffeomorph I I M N ∞) (v : ℝ → M → ℝ)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    {x : M} (hx : x ∈ Φ.source) (t : ℝ)
    (hv : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (v t) x)
    (hinner : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace I y,
      g.inner y a b = h.inner (Φ y) (mfderiv I I Φ y a) (mfderiv I I Φ y b)) :
    laplacian (LeviCivita h) h (transportedScalar Φ v t) (Φ x) =
      laplacian (LeviCivita g) g (v t) x := by
  have hF := transportedScalar_smoothAt Φ v hx t hv
  have hc : (transportedScalar Φ v t ∘ Φ) =ᶠ[𝓝 x] v t := by
    filter_upwards [Φ.open_source.mem_nhds hx] with y hy
    exact transportedScalar_apply Φ v hy t
  have hcomp := hF.comp x (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hx))
  exact (laplacian_eq_of_partialDiffeomorph_inner g h Φ hx hinner
    (hF.of_le (by decide))).symm.trans
      (laplacian_congr_of_eventuallyEq (LeviCivita g) g hcomp hv hc)

omit [I.Boundaryless] [T2Space M] [T2Space N] in
/-- Exact gradient norm in the actual comparison metric. -/
theorem transportedScalar_normGradSq
    (Φ : PartialDiffeomorph I I M N ∞) (v : ℝ → M → ℝ)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    {x : M} (hx : x ∈ Φ.source) (t : ℝ)
    (hv : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (v t) x)
    (hinner : ∀ a b : TangentSpace I x,
      g.inner x a b = h.inner (Φ x) (mfderiv I I Φ x a) (mfderiv I I Φ x b)) :
    normGradSqFun h (transportedScalar Φ v t) (Φ x) = normGradSqFun g (v t) x := by
  have hF := transportedScalar_smoothAt Φ v hx t hv
  have hsurj : Surjective (mfderiv I I Φ x) :=
    ((Φ.isLocalDiffeomorphAt I I ∞ hx).mfderivToContinuousLinearEquiv (by simp)).surjective
  have he := normGradSqFun_comp_of_pullback_inner g h
    (Φ.mdifferentiableAt (by simp) hx) hinner hsurj (hF.mdifferentiableAt (by decide))
  have hc : (transportedScalar Φ v t ∘ Φ) =ᶠ[𝓝 x] v t := by
    filter_upwards [Φ.open_source.mem_nhds hx] with y hy
    exact transportedScalar_apply Φ v hy t
  have hn : normGradSqFun g (transportedScalar Φ v t ∘ Φ) x = normGradSqFun g (v t) x := by
    unfold normGradSqFun gradFun
    rw [hc.mfderiv_eq]
    simp only [tangentSpaceCast]
    rfl
  exact he.symm.trans hn

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsManifold I ∞ N] [T2Space M] in
/-- Off the true compact image, spatial vanishing is a neighborhood statement,
including at the boundary of the comparison image. -/
theorem transportedScalar_eventuallyEq_zero
    (Φ : PartialDiffeomorph I I M N ∞) (v : ℝ → M → ℝ) {S : Set ℝ} {C : Set M}
    (hC : IsCompact C) (hCs : C ⊆ Φ.source)
    (hzero : ∀ s ∈ S, ∀ x, x ∉ C → v s x = 0)
    {t : ℝ} (ht : t ∈ S) {y : N} (hy : y ∉ Φ '' C) :
    transportedScalar Φ v t =ᶠ[𝓝 y] (fun _ => 0) := by
  have hclosed : IsClosed (Φ '' C) :=
    (hC.image_of_continuousOn (Φ.contMDiffOn_toFun.continuousOn.mono hCs)).isClosed
  filter_upwards [hclosed.isOpen_compl.mem_nhds hy] with z hz
  exact transportedScalar_eq_zero Φ v hzero ht hz

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Actual outside-support operator values, for the native closed-band time
within derivative used by weak splitting. -/
theorem transportedScalar_outside_jets
    (Φ : PartialDiffeomorph I I M N ∞) (v : ℝ → M → ℝ)
    (g : ℝ → SmoothRiemannianMetric I N) {S J : Set ℝ} {C : Set M}
    (hC : IsCompact C) (hCs : C ⊆ Φ.source) (hJS : J ⊆ S)
    (hzero : ∀ s ∈ S, ∀ x, x ∉ C → v s x = 0)
    {t : ℝ} (ht : t ∈ J) {y : N} (hy : y ∉ Φ '' C) :
    derivWithin (fun s => transportedScalar Φ v s y) J t = 0 ∧
      laplacian (LeviCivita (g t)) (g t) (transportedScalar Φ v t) y = 0 ∧
      gradientFun (g t) (transportedScalar Φ v t) y = 0 := by
  have hs := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (g t)) (g t)
    (transportedScalar_eventuallyEq_zero Φ v hC hCs hzero (hJS ht) hy)
  refine ⟨?_, hs⟩
  rw [derivWithin_congr (fun s hs => transportedScalar_eq_zero Φ v hzero (hJS hs) hy)
    (transportedScalar_eq_zero Φ v hzero (hJS ht) hy)]
  simp

end RicciFlow.VolumeDichotomy
