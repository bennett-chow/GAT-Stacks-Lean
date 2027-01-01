/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.ParametricCompactTransport
import RicciFlow.Analysis.Heat.Evolving.FixedPolePairingDerivative
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback

/-! # Exact fixed-pole residual under a supported local isometry -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N]

/-- The actual transported residual agrees at every image point. The metric
identity is local in space and only at the time under consideration. -/
theorem fixedPoleResidual_compactTransport_apply
    (e : PartialDiffeomorph I J M N ∞)
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    (u : ℝ → M → ℝ) (s b t : ℝ) {x : M} (hx : x ∈ e.source)
    (hmetric : ∀ᶠ z in 𝓝 x, ∀ v w : TangentSpace I z,
      (g t).inner z v w = (G t).inner (e z) (mfderiv I J e z v) (mfderiv I J e z w))
    (hu : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (u t) x) :
    fixedPoleResidual G (compactTransport e u) s b (e x) t =
      fixedPoleResidual g u s b x t := by
  have htarget := e.map_source hx
  have htime : (fun r => compactTransport e u r (e x)) = fun r => u r x := by
    funext r
    exact compactTransport_apply e u r x hx
  have hi := (e.contMDiffOn_invFun (e x) htarget).contMDiffAt
    (e.open_target.mem_nhds htarget)
  have hraw : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ ((u t) ∘ e.symm) (e x) := by
    have hu' : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (u t) (e.symm (e x)) := by
      simpa only [show e.symm (e x) = x from e.left_inv hx] using hu
    exact hu'.comp (e x) hi
  have heq : compactTransport e u t =ᶠ[𝓝 (e x)] (u t) ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds htarget] with z hz
    exact indicator_of_mem hz _
  have htrans := hraw.congr_of_eventuallyEq heq
  have hLap := (laplacian_congr_of_eventuallyEq (LeviCivita (G t)) (G t)
    htrans hraw heq).trans
      (laplacian_comp_symm_eq_of_partialDiffeomorph_inner (g t) (G t) e hx hmetric
        (hu.of_le (by decide)))
  dsimp only [fixedPoleResidual, sliceLaplacian]
  rw [htime, hLap]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [J.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] in
/-- A common compact spatial support gives a genuinely zero residual outside
its image, including the final time. The lower-time value is irrelevant. -/
theorem fixedPoleResidual_compactTransport_eq_zero
    (e : PartialDiffeomorph I J M N ∞) (G : ℝ → SmoothRiemannianMetric J N)
    (u : ℝ → M → ℝ) {s b t : ℝ} (ht : t ∈ Ioc s b)
    {C : Set M} (hC : IsCompact C) (hCs : C ⊆ e.source)
    (hs : ∀ r ∈ Ioc s b, tsupport (u r) ⊆ C) {y : N} (hy : y ∉ e '' C) :
    fixedPoleResidual G (compactTransport e u) s b y t = 0 := by
  have hzero (r : ℝ) (hr : r ∈ Ioc s b) : compactTransport e u r y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy
      (tsupport_compactTransport_subset e u hC hCs hs r hr h))
  have htend : (fun r => compactTransport e u r y) =ᶠ[𝓝[Icc s b] t] 0 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds ht.1).filter_mono nhdsWithin_le_nhds] with r hr hsr
    exact hzero r ⟨hsr, hr.2⟩
  have hd : HasDerivWithinAt (fun r => compactTransport e u r y) 0 (Icc s b) t :=
    (hasDerivWithinAt_const t (Icc s b) (0 : ℝ)).congr_of_eventuallyEq htend (hzero t ht)
  have hder := hd.derivWithin (uniqueDiffOn_Icc (ht.1.trans_le ht.2) t ⟨ht.1.le, ht.2⟩)
  have hK := hC.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono hCs)
  have hspace : compactTransport e u t =ᶠ[𝓝 y] 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
    exact image_eq_zero_of_notMem_tsupport (fun h => hz
      (tsupport_compactTransport_subset e u hC hCs hs t ht h))
  have hlap := laplacian_congr_of_eventuallyEq (LeviCivita (G t)) (G t)
    (contMDiffAt_const.congr_of_eventuallyEq hspace) contMDiffAt_const hspace
  dsimp only [fixedPoleResidual, sliceLaplacian]
  rw [hder, hlap, laplacian_const]
  exact sub_self 0

/-- A local metric identity transfers the original pointwise residual constant
without enlargement or a condition on the geometry outside the image. -/
theorem fixedPoleResidual_compactTransport_bound
    (e : PartialDiffeomorph I J M N ∞)
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    (u : ℝ → M → ℝ) {s b t A : ℝ} (ht : t ∈ Ioc s b) (hA : 0 ≤ A)
    {C : Set M} (hC : IsCompact C) (hCs : C ⊆ e.source)
    (hs : ∀ r ∈ Ioc s b, tsupport (u r) ⊆ C)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hmetric : ∀ z ∈ e.source, ∀ v w : TangentSpace I z,
      (g t).inner z v w = (G t).inner (e z) (mfderiv I J e z v) (mfderiv I J e z w))
    (hR : ∀ x, |fixedPoleResidual g u s b x t| ≤ A) (y : N) :
    |fixedPoleResidual G (compactTransport e u) s b y t| ≤ A := by
  by_cases hyt : y ∈ e.target
  · have hx := e.map_target hyt
    have hm : ∀ᶠ z in 𝓝 (e.symm y), ∀ v w : TangentSpace I z,
        (g t).inner z v w = (G t).inner (e z) (mfderiv I J e z v) (mfderiv I J e z w) := by
      filter_upwards [e.open_source.mem_nhds hx] with z hz
      exact hmetric z hz
    have he := fixedPoleResidual_compactTransport_apply e g G u s b t hx hm (hu _)
    rw [e.right_inv hyt] at he
    rw [he]
    exact hR _
  · have hy : y ∉ e '' C := by
      rintro ⟨x, hx, rfl⟩
      exact hyt (e.map_source (hCs hx))
    rw [fixedPoleResidual_compactTransport_eq_zero e G u ht hC hCs hs hy, abs_zero]
    exact hA

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
