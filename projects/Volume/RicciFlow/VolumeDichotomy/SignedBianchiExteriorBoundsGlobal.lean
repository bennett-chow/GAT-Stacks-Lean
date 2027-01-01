/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsGlue
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasConstruction
import RicciFlow.VolumeDichotomy.SignedAxialGlobalFlux
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalTestField

/-! # Unoriented global tensors and the actual canonical Bianchi test -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Raising the globally glued lowered test agrees with the actual local test. -/
private theorem bianchi_sharp_lowered_field (g : SmoothRiemannianMetric I M)
    (X : SmoothTangentField (I := I) (M := M)) (x : M) :
    axialSharpOneForm g (partialEval0SField (metricTensorField g) X) x = X x := by
  apply metricFlatLinear_injective g x
  ext V
  change g.inner x (cotangentSharp g x (partialEval0SField (metricTensorField g) X x)) V = _
  rw [cotangentSharp_inner_eval]
  have hv : (fun _ : Fin 1 => V) = ![V] := by funext i; fin_cases i; rfl
  rw [hv,partialEval0SField_apply,tensor0S_curry_apply_cons,metricTensorField_apply]
  rfl

/-- Compatible local principal tensor data produce one global smooth P,C,Z
near the complete compact support. Compatibility is tensorial, so no global
orientation or global unit eigenvector is part of either input or output. -/
theorem exists_bianchi_global_principal_tensors_near_compact {ι : Type*}
    (g : SmoothRiemannianMetric I M) (w b α : C^∞⟮I, M; ℝ⟯)
    {K Ω : Set M} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x ∈ Ω, ∃ i, x ∈ U i)
    (ν n : ι → SmoothTangentField (I := I) (M := M))
    (hP : ∀ i j x, x ∈ U i → x ∈ U j →
      bianchiLowerPlaneTensor g (ν i) (n i) x = bianchiLowerPlaneTensor g (ν j) (n j) x)
    (hC : ∀ i j x, x ∈ U i → x ∈ U j →
      bianchiCenteredLowerTensor g (ν i) (n i) w b x =
        bianchiCenteredLowerTensor g (ν j) (n j) w b x) :
    ∃ (P C : Tensor0SField (I := I) (M := M) ∞ 2)
      (Z : SmoothTangentField (I := I) (M := M)),
      ∀ i x, x ∈ K → x ∈ U i →
        (∀ᶠ y in 𝓝 x, P y = bianchiLowerPlaneTensor g (ν i) (n i) y) ∧
        (∀ᶠ y in 𝓝 x, C y = bianchiCenteredLowerTensor g (ν i) (n i) w b y) ∧
        ((fun y => Z y) =ᶠ[𝓝 x] fun y => bianchiHorizontalTestField g (ν i) (n i) w α y) := by
  obtain ⟨P,hPg⟩ := exists_bianchi_tensor_representative_near_compact hK hΩ hKΩ U hU hcover
    (fun i => bianchiLowerPlaneTensor g (ν i) (n i)) hP
  obtain ⟨C,hCg⟩ := exists_bianchi_tensor_representative_near_compact hK hΩ hKΩ U hU hcover
    (fun i => bianchiCenteredLowerTensor g (ν i) (n i) w b) hC
  let Zflat := fun i => partialEval0SField (metricTensorField g)
    (bianchiHorizontalTestField g (ν i) (n i) w α)
  have hZ : ∀ i j x, x ∈ U i → x ∈ U j → Zflat i x = Zflat j x := by
    intro i j x hi hj
    ext v
    have hv : v = ![v 0] := by funext a; fin_cases a; rfl
    rw [hv]
    change partialEval0SField (metricTensorField g)
      (bianchiHorizontalTestField g (ν i) (n i) w α) x ![v 0] = _
    dsimp only [Zflat]
    change partialEval0SField (metricTensorField g)
      (bianchiHorizontalTestField g (ν i) (n i) w α) x ![v 0] =
      partialEval0SField (metricTensorField g)
        (bianchiHorizontalTestField g (ν j) (n j) w α) x ![v 0]
    rw [bianchiHorizontalTestField_lowered,bianchiHorizontalTestField_lowered]
    simp only [tensor0SField_smulByFun_apply,Tensor0SSpace.smul_apply,smul_eq_mul,
      partialEval0SField_apply,tensor0S_curry_apply_cons]
    exact congrArg (fun t => α x * t) (congrArg (fun A => A ![gradFun g w x,v 0])
      (hP i j x hi hj))
  obtain ⟨L,hLg⟩ := exists_bianchi_tensor_representative_near_compact hK hΩ hKΩ U hU hcover Zflat hZ
  refine ⟨P,C,axialSharpOneForm g L,?_⟩
  intro i x hx hi
  refine ⟨hPg i x hx hi,hCg i x hx hi,?_⟩
  filter_upwards [hLg i x hx hi] with y hy
  change cotangentSharp g y (L y) = _
  rw [hy]
  exact bianchi_sharp_lowered_field g (bianchiHorizontalTestField g (ν i) (n i) w α) y

end RicciFlow.VolumeDichotomy
