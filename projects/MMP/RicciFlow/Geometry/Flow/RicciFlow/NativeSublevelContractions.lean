/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerGenerator
import RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest
import RicciFlow.Analysis.Complex.HolomorphicPullbackHarmonic

/-! # The two Hessian contractions on open sublevels -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The projected square and the Ricci pairing agree with those of
the ambient lift on the strict sublevel. No boundary derivative is taken. -/
def nativeSublevelContractionsContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  IsKahler g → ∀ W : TopologicalSpace.Opens M,
    let h := g.restrictOpen W
    IsKahler h ∧ ∀ f : W → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
      let u := nativeSublevelLift W f
      ∀ x : W,
        tensorSq g (hermitianHessian g u) (x : M) = tensorSq h (hermitianHessian h f) x ∧
        tensorPair g (ricciBilinear g) (hessFun g u) (x : M) =
          tensorPair h (ricciBilinear h) (hessFun h f) x

open private smooth_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest
open private frame_orthonormal from RicciFlow.Geometry.Operator.KahlerDirichletHessian
local notation "II" => 𝓘(ℝ, E)

omit [SigmaCompactSpace M] in
/-- Restriction preserves the Kähler structure. Compute both contractions
in one frame at the interior point, using only a local smooth extension. -/
theorem native_sublevel_contractions (g : SmoothRiemannianMetric II M) :
    nativeSublevelContractionsContract g := by
  intro hg W h
  obtain ⟨h₁, h₂, _⟩ := HolomorphicPullbackHarmonic.openRestrictionContract g W
  refine ⟨⟨h₁ hg.1, h₂ hg.2⟩, ?_⟩
  intro f hf u x
  have hv : (fun y : W => u y) = f := by
    funext y
    simp only [u, nativeSublevelLift, dite_eq_left y.property]
  have hu (y : M) (hy : y ∈ W) : ContMDiffAt II 𝓘(ℝ) ∞ u y := by
    apply (contMDiffAt_subtype_iff (U := W) (x := ⟨y, hy⟩)).mp
    rw [hv]
    exact hf _
  obtain ⟨z, hz⟩ := smooth_extension (isCompact_singleton (x := (x : M))) W.isOpen
    (singleton_subset_iff.mpr x.property) u hu
  have he := hz x (mem_singleton _)
  have he' : (fun y : W => z y) =ᶠ[𝓝 x] f := by
    rw [← hv]
    exact he.comp_tendsto (continuous_subtype_val.tendsto x)
  have hh (v w : TangentSpace II x) :
      hessFun g u (x : M) v w = hessFun h f x v w := by
    rw [← hessFun_congr g he, ← hessFun_congr h he']
    have hr := hessFun_restrictOpen_of_contMDiff g W z z.contMDiff x v w
    rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply] at hr
    exact hr.symm
  have hproj (v w : TangentSpace II x) :
      hermitianHessian g u (x : M) v w = hermitianHessian h f x v w := by
    refine (hermitianHessian_apply g u (x : M) v w).trans ?_
    rw [hermitianHessian_apply h f x v w]
    have hJ (z : TangentSpace II x) :=
      HolomorphicPullbackHarmonic.canonicalJ_restrictOpen W x z
    rw [← hJ v, ← hJ w]
    exact congrArg (· / 2) (congrArg₂ (· + ·) (hh v w) (hh _ _))
  let e := smoothOrthoFrameBasis g (x : M)
  have ho (i j : Fin (Module.finrank ℝ E)) :
      h.inner x (e i) (e j) = if i = j then 1 else 0 := frame_orthonormal g x i j
  have hr (v w : TangentSpace II x) :
      ricciBilinear g (x : M) v w = ricciBilinear h x v w := by
    change ricciTensor g (x : M) v w = ricciTensor (g.restrictOpen W) x v w
    rw [DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen,
      mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
  constructor
  · unfold tensorSq
    rw [tensorPair_basis h _ _ x e ho]
    unfold tensorPair
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg₂ (· * ·) (hproj (e i) (e j)) (hproj (e i) (e j))
  rw [tensorPair_basis h _ _ x e ho]
  unfold tensorPair
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg₂ (· * ·) (hr (e i) (e j)) (hh (e i) (e j))

end DifferentialGeometry.PDE.RicciFlow
end
