/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSectionLevi
import RicciFlow.Geometry.Flow.RicciFlow.NativeLogSublevels

/-! # The physical Hessian and trace of an open germ -/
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

/-- Evaluate the averaged Hessian of an open germ on a holomorphic
disc and its physical Laplacian on any real orthonormal frame. -/
def nativeDiscGermHessianContract (g : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler g →
  ∀ (W : TopologicalSpace.Opens M) (L : M → ℝ), ContMDiffOn II 𝓘(ℝ) ∞ L (W : Set M) →
    (∀ (γ : E → M) (z : E), γ z ∈ W → ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ γ z →
      ∀ w, let v := mfderiv II II γ z w
        hermitianHessian g L (γ z) v v = nativeDiscLevi (L ∘ γ) z w) ∧
    ∀ x ∈ W, ∀ e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace II x),
      (∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) →
      laplacian (LeviCivita g) g L x = ∑ i, hermitianHessian g L x (e i) (e i)

open private smooth_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest
open private dd_diagonal from RicciFlow.Geometry.Flow.RicciFlow.NativeLeviCutoffs
open private clock_lap_sum from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockLaplacian

omit [SigmaCompactSpace M] in
/-- One smooth extension near the point suffices for both the
holomorphic test and the physical trace of the open germ. -/
theorem native_disc_germ_hessian (g : SmoothRiemannianMetric II M) :
    nativeDiscGermHessianContract g := by
  intro hg W L hL
  have hs (x) (hx : x ∈ (W : Set M)) : ContMDiffAt II 𝓘(ℝ) ∞ L x :=
    hL.contMDiffAt (W.isOpen.mem_nhds hx)
  have loc (x) (hx : x ∈ W) : ∃ v : C^∞⟮II, M; ℝ⟯, (⇑v =ᶠ[𝓝 x] L) ∧
      ∀ w : TangentSpace II x, hermitianHessian g L x w w =
        manifoldDdc J v v.contMDiff x ![w, J x w] := by
    obtain ⟨v, hv⟩ := smooth_extension (isCompact_singleton (x := x)) W.isOpen
      (singleton_subset_iff.mpr hx) L hs
    have he := hv x (mem_singleton _)
    refine ⟨v, he, fun w => ?_⟩
    rw [hermitianHessian_apply, ← hessFun_congr g he]
    exact (dd_diagonal g hg v x w).symm
  constructor
  · intro γ z hz hγ w u
    obtain ⟨v, he, hd⟩ := loc (γ z) hz
    have hv : L ∘ γ =ᶠ[𝓝 z] ⇑v ∘ γ := he.symm.comp_tendsto hγ.continuousAt
    exact (hd u).trans ((native_disc_intrinsic_levi v γ z (L ∘ γ) hγ hv).2 w).symm
  intro x hx e ho
  obtain ⟨v, he, hd⟩ := loc x hx
  rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g (hs x hx) (v.contMDiff x) he.symm,
    show laplacian (LeviCivita g) g v x = ΔG g v x from laplacian_levi_eq g v.contMDiff x,
    clock_lap_sum g hg x e ho v]
  exact Finset.sum_congr rfl fun i _ => (hd (e i)).symm

end DifferentialGeometry.PDE.RicciFlow
end
