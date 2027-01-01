import RicciFlow.CheegerNaber2015.FourManifold.RadialRegion.MetricExtension
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalWeightedHessian
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalPullback
import DifferentialGeometry.Geometry.Operator.Gradient.PullbackAt
import DifferentialGeometry.Geometry.Curvature.LocalPullbackRicci
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

/-! Transferring radial equations through an isometric patch onto the ambient smooth manifold. -/
noncomputable section
open Set Manifold TopologicalSpace Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold (𝓡 4) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The pointwise scalar and Ricci equations for a smooth model transfer from its open
parameter set to an ambient open patch with the pullback metric. -/
theorem radial_equations_on_isometric_patch (g : SmoothRiemannianMetric (𝓡 4) M)
    (q : SmoothRiemannianMetric (𝓡 4) N) (U : Opens M) (φ : U → N)
    (hφ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ)
    (hg : g.restrictOpen U = localPullMetric q φ hφ) {V : Set N} (hV : IsOpen V)
    (hin : ∀ z, φ z ∈ V) {f : M → ℝ} {u : N → ℝ} (hf : ∀ z : U, f z = u (φ z))
    (hu : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ u V) (hRic : ∀ z ∈ V, ricciTensor q z = 0)
    (hΔ : ∀ z ∈ V, laplacian (LeviCivita q) q u z = 8)
    (he : ∀ z ∈ V, normGradSqFun q u z = 4 * u z) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ f U ∧ ∀ z ∈ U, ricciTensor g z = 0 ∧
      laplacian (LeviCivita g) g f z = 8 ∧ normGradSqFun g f z = 4 * f z := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)
  have hfe : (fun z : U => f z.val) = u ∘ φ := funext hf
  have hs (x : U) : ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ f x.val := by
    apply contMDiffAt_subtype_iff.mp
    rw [hfe]
    exact (hu.contMDiffAt (hV.mem_nhds (hin x))).comp x (hφ.contMDiff x)
  have hfu : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ f U := fun x hx => (hs ⟨x,hx⟩).contMDiffWithinAt
  refine ⟨hfu,?_⟩
  intro z hz
  let x : U := ⟨z,hz⟩
  refine ⟨?_,?_,?_⟩
  · ext v w
    have h := ricciTensor_restrictOpen g U x (v : E) (w : E)
    rw [hg,mfderiv_subtype_val] at h
    have hq := ricciTensor_localPullMetric q φ hφ x (v : E) (w : E)
    rw [hRic _ (hin x)] at hq
    exact h.symm.trans hq
  · have h := laplacian_restrictOpen_of_contMDiffOn g U U.isOpen hfu x hz
    rw [hg,hfe,laplacian_localPull_of_contMDiffOn q φ hφ hV hu x (hin x),hΔ _ (hin x)] at h
    exact h.symm
  · have h := normGradSqFun_restrictOpen_of_mdifferentiableAt g U x
      ((hs x).mdifferentiableAt (by simp))
    rw [hg,hfe] at h
    have hnorm := normGradSqFun_comp_of_pullback_inner (localPullMetric q φ hφ) q
      (hφ := hφ.contMDiff.mdifferentiable (by simp) x) (localPullMetric_inner q φ hφ x)
      ((hφ.mfderivToContinuousLinearEquiv (by simp) x).surjective)
      ((hu.contMDiffAt (hV.mem_nhds (hin x))).mdifferentiableAt (by simp))
    exact h.symm.trans (hnorm.trans ((he _ (hin x)).trans (congrArg (4 * ·) (hf x).symm)))

end DifferentialGeometry.FourManifold
