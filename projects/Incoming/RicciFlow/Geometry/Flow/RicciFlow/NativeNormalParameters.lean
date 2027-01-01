/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeWellLaplacian
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart

/-! # Real parameters orthonormal at the pole -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Tensor.Coordinates

/-- Orthogonality of the parameter frame and the exact dual coordinate norms.
The smooth test needs to agree with a coordinate only near the pole. -/
def nativeNormalParametersContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ p : M, ∃ κ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞, 0 ∈ κ.source ∧ κ 0 = p ∧
    (∀ i j, paramGramMatrix g κ 0 i j = if i = j then (1 : ℝ) else 0) ∧
    ∀ (i : Fin (Module.finrank ℝ E)) (f : Sc),
      (∀ᶠ x in 𝓝 p, f x = toEuclidean (κ.symm x) i) →
      f p = 0 ∧ normGradSqFun g f p = 1

local notation "R₀" => 𝓘(ℝ, E)

private def affineParameters (A : E ≃L[ℝ] E) (x : E) :
    Diffeomorph R₀ R₀ E E ∞ where
  toFun u := A u + x
  invFun v := A.symm (v - x)
  left_inv u := by simp
  right_inv v := by simp
  contMDiff_toFun := (A.contDiff.add contDiff_const).contMDiff
  contMDiff_invFun := (A.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff

omit [I.Boundaryless] in
private lemma normalized_frame (g : SmoothRiemannianMetric I M)
    (φ : PartialDiffeomorph R₀ I E M ∞) (x : E) (hx : x ∈ φ.source) :
    ∃ κ : PartialDiffeomorph R₀ I E M ∞, 0 ∈ κ.source ∧ κ 0 = φ x ∧
      ∀ i j, paramGramMatrix g κ 0 i j = if i = j then (1 : ℝ) else 0 := by
  let B := smoothOrthoFrameBasis g (φ x)
  let L := ((chartModelBasis E).equiv B (Equiv.refl _)).toContinuousLinearEquiv
  let D := (φ.isLocalDiffeomorphAt R₀ I ∞ hx).mfderivToContinuousLinearEquiv (by simp)
  let A : E ≃L[ℝ] E := L.trans D.symm
  let β := affineParameters A x
  have hβ : β 0 = x := by
    change A 0 + x = x
    rw [map_zero, zero_add]
  have hd : mfderiv R₀ R₀ β 0 = A.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact (A.toContinuousLinearMap.hasFDerivAt.add_const x).fderiv
  have hw (i) : mfderiv R₀ I φ x (A (chartModelBasis E i)) = B i := by
    change D (D.symm (L (chartModelBasis E i))) = B i
    rw [D.apply_symm_apply]
    exact Module.Basis.equiv_apply _ _ _ _
  refine ⟨β.toPartialDiffeomorph.trans φ, ⟨trivial, show β 0 ∈ φ.source from hβ.symm ▸ hx⟩,
    congrArg φ hβ, ?_⟩
  intro i j
  have hφ := φ.mdifferentiableAt (by simp) (show β 0 ∈ φ.source by rwa [hβ])
  change paramGramMatrix g (φ ∘ β) 0 i j = _
  rw [paramGramMatrix_apply, mfderiv_comp 0 hφ (β.contMDiff.mdifferentiable (by simp) 0)]
  rw [hd]
  change g.inner (φ (β 0)) (mfderiv R₀ I φ (β 0) (A (chartModelBasis E i)))
    (mfderiv R₀ I φ (β 0) (A (chartModelBasis E j))) = _
  rw [hβ, hw, hw]
  simp only [B, smoothOrthoFrameBasis_apply]
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  exact smoothOrthoFrame_orthonormal_at_center g (φ x) i j

omit [I.Boundaryless] in
private lemma coordinate_dual (g : SmoothRiemannianMetric I M)
    (κ : PartialDiffeomorph R₀ I E M ∞) (hκ : 0 ∈ κ.source)
    (h : ∀ i j, paramGramMatrix g κ 0 i j = if i = j then (1 : ℝ) else 0)
    (i : Fin (Module.finrank ℝ E)) (f : Sc)
    (hf : ∀ᶠ x in 𝓝 (κ 0), f x = toEuclidean (κ.symm x) i) :
    f (κ 0) = 0 ∧ normGradSqFun g f (κ 0) = 1 := by
  let L : E →L[ℝ] ℝ := (EuclideanSpace.proj i).comp toEuclidean.toContinuousLinearMap
  have hd := κ.mdifferentiableAt (by simp) hκ
  have he : (⇑f ∘ κ) =ᶠ[𝓝 (0 : E)] ⇑L := by
    filter_upwards [hd.continuousAt.eventually hf, κ.open_source.mem_nhds hκ] with u hu hv
    change f (κ u) = toEuclidean u i
    rw [hu, show κ.symm (κ u) = u from κ.left_inv hv]
  refine ⟨he.eq_of_nhds.trans (map_zero L), ?_⟩
  have hdL : mfderiv R₀ 𝓘(ℝ) (⇑f ∘ κ) 0 = L := by
    rw [he.mfderiv_eq, mfderiv_eq_fderiv]
    exact L.hasFDerivAt.fderiv
  rw [mfderiv_comp 0 (f.contMDiff.mdifferentiable (by simp) _) hd] at hdL
  let D := (κ.isLocalDiffeomorphAt R₀ I ∞ hκ).mfderivToContinuousLinearEquiv (by simp)
  let B := (chartModelBasis E).map D.toLinearEquiv
  let w := gradFun g f (κ 0)
  have hdual : g.inner (κ 0) w = g.inner (κ 0) (B i) := by
    ext v
    rw [← B.sum_repr v]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    change g.inner (κ 0) (gradFun g f (κ 0)) (B j) = paramGramMatrix g κ 0 i j
    rw [inner_gradFun, h]
    have hcoord := DFunLike.congr_fun hdL (chartModelBasis E j)
    refine hcoord.trans ?_
    change toEuclidean (chartModelBasis E j) i = _
    simp
  change g.inner (κ 0) w w = 1
  rw [hdual, g.symm (κ 0) (B i) w, hdual]
  exact (h i i).trans (ite_eq_left rfl)

/-- Normalize the derivative of the inverse chart by changing its parameters. -/
theorem native_normal_parameters (g : SmoothRiemannianMetric I M) :
    nativeNormalParametersContract g := by
  intro p
  let e := DifferentialGeometry.PartialDiffeomorph.extChartAt I ∞ p
  have hp : p ∈ e.source := mem_extChartAt_source p
  obtain ⟨κ, hκ, h0, h⟩ := normalized_frame g e.symm (e p) (e.map_source hp)
  have hcenter : κ 0 = p := h0.trans (e.left_inv hp)
  refine ⟨κ, hκ, hcenter, h, ?_⟩
  rw [← hcenter]
  exact coordinate_dual g κ hκ h

end DifferentialGeometry.PDE.RicciFlow
end
