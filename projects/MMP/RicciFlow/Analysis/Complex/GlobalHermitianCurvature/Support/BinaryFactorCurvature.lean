/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.BinaryFactorSmooth

/-! Curvature of the genuine binary Hermitian metric. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
namespace HermitianCurvatureCandidates
universe uE uM uV uW uA
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The real smooth structure inherited from the given complex manifold. -/
local instance factorCurvatureRealManifold : IsManifold 𝓘(ℝ, E) ∞ M :=
  HermitianCurvatureGeometry.compatibleRealIsManifold
variable {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
  {W : M → Type uW} [TopologicalSpace (TotalSpace ℂ W)]
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)]
  [FiberBundle ℂ W] [VectorBundle ℂ ℂ W] [VectorBundle ℝ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)]

variable {A : M → Type uA} [TopologicalSpace (TotalSpace ℂ A)]
  [∀ x, TopologicalSpace (A x)] [∀ x, AddCommGroup (A x)]
  [∀ x, Module ℂ (A x)] [∀ x, Module ℝ (A x)]
  [∀ x, IsScalarTower ℝ ℂ (A x)]
  [FiberBundle ℂ A] [VectorBundle ℂ ℂ A] [VectorBundle ℝ ℂ A]
  [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)]

/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance factorCurvatureTensorNorm : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance factorCurvatureTensorSpace : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance factorCurvatureFiberTopology (x : M) : TopologicalSpace (V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ V W x
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance factorCurvatureTotalTopology : TopologicalSpace
      (TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x)) :=
    Bundle.TensorProduct.tensorTotalSpaceTop
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance factorCurvatureFiberBundle : FiberBundle (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.fiberBundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance factorCurvatureComplexBundle :
    VectorBundle ℂ (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.vectorBundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance factorCurvatureComplexSmooth : ContMDiffVectorBundle ∞ (ℂ ⊗[ℂ] ℂ)
      (fun x : M => V x ⊗[ℂ] W x) 𝓘(ℂ, E) :=
    (Bundle.TensorProduct.vectorPrebundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
      (E₁ := V) (E₂ := W)).contMDiffVectorBundle 𝓘(ℂ, E)

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (A x)] [VectorBundle ℂ ℂ A]
  [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)] in
/-- A holomorphic factor isometry forces the sum of the original native curvatures. -/
theorem binary_factor_curvature
    (Φ : ∀ x, (V x ⊗[ℂ] W x) ≃L[ℂ] A x)
    (hΦ : ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ))
      ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x => V x ⊗[ℂ] W x) =>
        TotalSpace.mk' ℂ p.proj (Φ p.proj p.2)))
    (h : LineMetric (E := E) (V := V)) (k : LineMetric (E := E) (V := W))
    (target : LineMetric (E := E) (V := A))
    (hh : IsHermitian h) (hk : IsHermitian k)
    (Rh Rk Rt : DifferentialForm 𝓘(ℝ, E) M 2)
    (hRh : FrameLaw h Rh) (hRk : FrameLaw k Rk) (hRt : FrameLaw target Rt)
    (hpair : ∀ x v v' w w', complexPair (target.inner x) (Φ x (v ⊗ₜ[ℂ] w))
      (Φ x (v' ⊗ₜ[ℂ] w')) = complexPair (h.inner x) v v' * complexPair (k.inner x) w w') :
    Rh + Rk = Rt := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  let e := trivializationAt ℂ V x
  let f := trivializationAt ℂ W x
  let s := chartFrame (V := V) (ContinuousLinearEquiv.refl ℂ ℂ) x
  let t := chartFrame (V := W) (ContinuousLinearEquiv.refl ℂ ℂ) x
  let U := e.baseSet ∩ f.baseSet
  have hU : IsOpen U := e.open_baseSet.inter f.open_baseSet
  have hx : x ∈ U := ⟨mem_baseSet_trivializationAt ℂ V x,
    mem_baseSet_trivializationAt ℂ W x⟩
  have hs := chartFrame_contMDiffOn (E := E) (V := V) (ContinuousLinearEquiv.refl ℂ ℂ) x
  have ht := chartFrame_contMDiffOn (E := E) (V := W) (ContinuousLinearEquiv.refl ℂ ℂ) x
  have hsn : ∀ y ∈ e.baseSet, s y ≠ 0 := fun y hy => chartFrame_ne_zero _ x y hy
  have htn : ∀ y ∈ f.baseSet, t y ≠ 0 := fun y hy => chartFrame_ne_zero _ x y hy
  let a := fun y => Φ y (s y ⊗ₜ[ℂ] t y)
  have ha : ContMDiffOn 𝓘(ℂ, E) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun y => TotalSpace.mk' ℂ y (a y)) U := by
    intro y hy
    exact (hΦ.contMDiffAt.comp y (contMDiffAt_tensor_section
      (hs.contMDiffAt (e.open_baseSet.mem_nhds hy.1))
      (ht.contMDiffAt (f.open_baseSet.mem_nhds hy.2)))).contMDiffWithinAt
  have han : ∀ y ∈ U, a y ≠ 0 := by
    intro y hy
    apply (Φ y).map_ne_zero_iff.mpr
    intro hz
    exact (not_or_intro (hsn y hy.1) (htn y hy.2))
      ((binary_zero_iff y (s y) (t y)).mp hz)
  have hr := curvature_localDdc_of_frame h Rh hRh e.open_baseSet s hs hsn hx.1 (v 0) (v 1)
  have hk' := curvature_localDdc_of_frame k Rk hRk f.open_baseSet t ht htn hx.2 (v 0) (v 1)
  have hrt := curvature_localDdc_of_frame target Rt hRt hU a ha han hx (v 0) (v 1)
  have hn (y : M) : target.inner y (a y) (a y) =
      h.inner y (s y) (s y) * k.inner y (t y) (t y) := by
    have he := congrArg Complex.re (hpair y (s y) (s y) (t y) (t y))
    rw [complexPair_diagonal h hh, complexPair_diagonal k hk,
      ← Complex.ofReal_mul, Complex.ofReal_re] at he
    exact he
  have he : (fun y => -Real.log (target.inner y (a y) (a y))) =ᶠ[𝓝 x]
      (fun y => -Real.log (h.inner y (s y) (s y)) + -Real.log (k.inner y (t y) (t y))) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hn]
    exact binary_weight (h.pos y _ (hsn y hy.1)) (k.pos y _ (htn y hy.2))
  have hws := (frameLogWeight_contMDiffOn h (ContinuousLinearEquiv.refl ℂ ℂ) x).mono
    (show U ⊆ e.baseSet from inter_subset_left)
  have hwt := (frameLogWeight_contMDiffOn k (ContinuousLinearEquiv.refl ℂ ℂ) x).mono
    (show U ⊆ f.baseSet from inter_subset_right)
  change Rh x ![v 0, v 1] + Rk x ![v 0, v 1] = Rt x ![v 0, v 1]
  rw [hr, hk', hrt, localDdc_congr he, localDdc_add hU hws hwt hx]
end HermitianCurvatureCandidates
