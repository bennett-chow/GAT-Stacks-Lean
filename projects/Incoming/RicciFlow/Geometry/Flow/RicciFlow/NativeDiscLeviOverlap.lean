/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTraceGlue

/-! # From open Levi data to a compatible physical trace germ -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- A chart potential matching the Hessian on the auxiliary open
gives a smooth germ at every chart point, even outside that open. -/
def nativeDiscLeviOverlapContract : Prop :=
  ∀ (W : TopologicalSpace.Opens M) (L : M → ℝ) (c : OpenPartialHomeomorph M E)
    (U : Set E) (H : E → ℝ) (z : E),
    ContMDiffOn II 𝓘(ℝ) ∞ L (W : Set M) →
    c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M → IsOpen U → z ∈ U ∩ c.target →
    (∀ y ∈ U, ContDiffAt ℝ ∞ H y) →
    (∀ g : SmoothRiemannianMetric II M, CanonicalKahlerPotential.IsKahler g →
      ∀ y ∈ U ∩ c.target, c.symm y ∈ W → ∀ w, let v := mfderiv II II c.symm y w
        hermitianHessian g L (c.symm y) v v = nativeDiscLevi H y w) →
    ∃ F : C^∞⟮II, M; ℝ⟯, (⇑F ∘ c.symm =ᶠ[𝓝 z] H) ∧
      (∀ w, let v := mfderiv II II c.symm z w
        nativeDiscLevi H z w = manifoldDdc J F F.contMDiff (c.symm z) ![v, J (c.symm z) v]) ∧
      ∀ᶠ x in 𝓝 (c.symm z), x ∈ W →
        ∀ g : SmoothRiemannianMetric II M, CanonicalKahlerPotential.IsKahler g →
          laplacian (LeviCivita g) g F x = laplacian (LeviCivita g) g L x

open private smooth_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest

omit [SigmaCompactSpace M] in
/-- Extend a fixed chart function near the given point. At nearby
points in the auxiliary open, compare the two Hessians on every
tangent vector before taking the trace. -/
theorem native_disc_levi_overlap : nativeDiscLeviOverlapContract (E := E) (M := M) := by
  intro W L c U H z hl hc ho hz hh hlev
  have ht := ComplexManifold.maximalAtlas_real hc
  let V := c.source ∩ c ⁻¹' U
  have hV : IsOpen V := c.isOpen_inter_preimage ho
  have hx : c.symm z ∈ V := ⟨c.map_target hz.2, by
    change c (c.symm z) ∈ U
    rw [c.right_inv hz.2]
    exact hz.1⟩
  have hs (x) (h : x ∈ V) : ContMDiffAt II 𝓘(ℝ) ∞ (H ∘ c) x :=
    (contMDiffAt_iff_contDiffAt.mpr (hh _ h.2)).comp x (contMDiffAt_of_mem_maximalAtlas ht h.1)
  obtain ⟨F, hf⟩ := smooth_extension (isCompact_singleton (x := c.symm z)) hV
    (singleton_subset_iff.mpr hx) (H ∘ c) hs
  have he : ⇑F ∘ c.symm =ᶠ[𝓝 z] H := by
    filter_upwards [c.open_target.mem_nhds hz.2,
      (c.continuousAt_symm hz.2) (hf _ (mem_singleton _))] with y hy he'
    exact he'.trans (congrArg H (c.right_inv hy))
  refine ⟨F, he, (native_disc_intrinsic_levi F c.symm z H
    (contMDiffAt_symm_of_mem_maximalAtlas hc hz.2) he.symm).2, ?_⟩
  have hd : c.MDifferentiable II II :=
    ⟨(contMDiffOn_of_mem_maximalAtlas ht).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas ht).mdifferentiableOn (by simp)⟩
  have htend : Tendsto c (𝓝 (c.symm z)) (𝓝 z) := by
    simpa only [c.right_inv hz.2] using (c.continuousAt hx.1).tendsto
  filter_upwards [hV.mem_nhds hx, htend he.eventuallyEq_nhds] with x hxi he'
  intro hw g hg
  have h₁ := native_disc_germ_hessian g hg ⊤ F F.contMDiff.contMDiffOn
  have h₂ := native_disc_germ_hessian g hg W L hl
  have heq (v : TangentSpace II x) :
      hermitianHessian g F x v v = hermitianHessian g L x v v := by
    suffices h : ∀ u, hermitianHessian g F (c.symm (c x)) u u =
        hermitianHessian g L (c.symm (c x)) u u by
      rw [c.left_inv hxi.1] at h
      exact h v
    intro u
    have hy := c.map_source hxi.1
    have hyW : c.symm (c x) ∈ W := by rwa [c.left_inv hxi.1]
    obtain ⟨w, rfl⟩ := (hd.symm.mfderiv_bijective hy).2 u
    rw [h₁.1 c.symm _ (mem_univ _) (contMDiffAt_symm_of_mem_maximalAtlas hc hy) w,
      hlev g hg _ ⟨hxi.2, hy⟩ hyW w]
    unfold nativeDiscLevi
    rw [(he'.fderiv (𝕜 := ℝ)).fderiv_eq]
  let b := smoothOrthoFrameBasis g x
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa only [b, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
      CurvedMapEnergy.frame_orthonormal g x i j
  rw [h₁.2 x (mem_univ _) b hb, h₂.2 x hw b hb]
  exact Finset.sum_congr rfl fun i _ => heq (b i)

end DifferentialGeometry.PDE.RicciFlow
end
