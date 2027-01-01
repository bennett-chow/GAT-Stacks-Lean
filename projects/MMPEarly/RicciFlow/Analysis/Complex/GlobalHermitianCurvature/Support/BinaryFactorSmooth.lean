/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.BinaryFactorAlgebra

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
local instance factorSmoothRealManifold : IsManifold 𝓘(ℝ, E) ∞ M :=
  HermitianCurvatureGeometry.compatibleRealIsManifold
variable {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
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
local instance factorSmoothTensorNorm : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance factorSmoothTensorSpace : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance factorSmoothFiberTopology (x : M) : TopologicalSpace (V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ V W x
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance factorSmoothTotalTopology : TopologicalSpace
      (TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x)) :=
    Bundle.TensorProduct.tensorTotalSpaceTop
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance factorSmoothFiberBundle : FiberBundle (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.fiberBundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance factorSmoothComplexBundle : VectorBundle ℂ (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.vectorBundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance factorSmoothComplexSmooth : ContMDiffVectorBundle ∞ (ℂ ⊗[ℂ] ℂ)
      (fun x : M => V x ⊗[ℂ] W x) 𝓘(ℂ, E) :=
    (Bundle.TensorProduct.vectorPrebundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
      (E₁ := V) (E₂ := W)).contMDiffVectorBundle 𝓘(ℂ, E)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [∀ x, ContinuousConstSMul ℝ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ ℂ A]
  [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)] in
/-- The positive factor ratio is smooth in the original holomorphic tensor topology. -/
theorem binaryFactorRatio_smooth
    (Φ : ∀ x, (V x ⊗[ℂ] W x) ≃L[ℂ] A x)
    (hΦ : ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ))
      ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x => V x ⊗[ℂ] W x) =>
        TotalSpace.mk' ℂ p.proj (Φ p.proj p.2)))
    (h : LineMetric (E := E) (V := V)) (k : LineMetric (E := E) (V := W))
    (target : LineMetric (E := E) (V := A))
    (hh : IsHermitian h) (hk : IsHermitian k) (ht : IsHermitian target) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (binaryFactorRatio (fun x => (Φ x).toLinearEquiv) h k target) := by
  intro x
  let e := trivializationAt ℂ V x
  let f := trivializationAt ℂ W x
  let s := chartFrame (V := V) (ContinuousLinearEquiv.refl ℂ ℂ) x
  let t := chartFrame (V := W) (ContinuousLinearEquiv.refl ℂ ℂ) x
  let U := e.baseSet ∩ f.baseSet
  have hU : IsOpen U := e.open_baseSet.inter f.open_baseSet
  have hx : x ∈ U := ⟨mem_baseSet_trivializationAt ℂ V x,
    mem_baseSet_trivializationAt ℂ W x⟩
  have hs := chartFrame_contMDiffOn (E := E) (V := V) (ContinuousLinearEquiv.refl ℂ ℂ) x
  have ht' := chartFrame_contMDiffOn (E := E) (V := W) (ContinuousLinearEquiv.refl ℂ ℂ) x
  have hsn : ∀ y ∈ e.baseSet, s y ≠ 0 := fun y hy => chartFrame_ne_zero _ x y hy
  have htn : ∀ y ∈ f.baseSet, t y ≠ 0 := fun y hy => chartFrame_ne_zero _ x y hy
  let a := fun y => Φ y (s y ⊗ₜ[ℂ] t y)
  have ha : ContMDiffOn 𝓘(ℂ, E) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun y => TotalSpace.mk' ℂ y (a y)) U := by
    intro y hy
    exact (hΦ.contMDiffAt.comp y (contMDiffAt_tensor_section
      (hs.contMDiffAt (e.open_baseSet.mem_nhds hy.1))
      (ht'.contMDiffAt (f.open_baseSet.mem_nhds hy.2)))).contMDiffWithinAt
  have har := contMDiffOn_section_real ha
  have hn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun y => target.inner y (a y) (a y)) U := by
    intro y hy
    have hp := (target.contMDiff y).contMDiffWithinAt.clm_bundle_apply₂
      (F₁ := ℂ) (F₂ := ℂ) (har y hy) (har y hy)
    rw [contMDiffWithinAt_totalSpace] at hp
    exact hp.2
  have hv := (chartFrame_inner_contMDiffOn h (ContinuousLinearEquiv.refl ℂ ℂ) x).mono
    (show U ⊆ e.baseSet from inter_subset_left)
  have hw := (chartFrame_inner_contMDiffOn k (ContinuousLinearEquiv.refl ℂ ℂ) x).mono
    (show U ⊆ f.baseSet from inter_subset_right)
  have hq := hn.div₀ (hv.mul hw) (fun y hy =>
    (mul_pos (h.pos y _ (hsn y hy.1)) (k.pos y _ (htn y hy.2))).ne')
  apply (hq.contMDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx] with y hy
  exact binaryFactorRatio_frame (fun z => (Φ z).toLinearEquiv) h k target hh hk ht y
    (s y) (t y) (hsn y hy.1) (htn y hy.2)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ ℂ A]
  [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)] in
/-- The factor map determines an actual smooth positive adjustment of only V. -/
theorem binary_factor_adjustment
    (Φ : ∀ x, (V x ⊗[ℂ] W x) ≃L[ℂ] A x)
    (hΦ : ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ))
      ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x => V x ⊗[ℂ] W x) =>
        TotalSpace.mk' ℂ p.proj (Φ p.proj p.2)))
    (h : LineMetric (E := E) (V := V)) (k : LineMetric (E := E) (V := W))
    (target : LineMetric (E := E) (V := A))
    (hh : IsHermitian h) (hk : IsHermitian k) (ht : IsHermitian target) :
    ∃ c : M → ℝ, ∃ h' : LineMetric (E := E) (V := V),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c ∧ (∀ x, 0 < c x) ∧ IsHermitian h' ∧
      (∀ x v w, h'.inner x v w = c x * h.inner x v w) ∧
      (∀ x v v' w w', complexPair (target.inner x) (Φ x (v ⊗ₜ[ℂ] w))
        (Φ x (v' ⊗ₜ[ℂ] w')) = complexPair (h'.inner x) v v' * complexPair (k.inner x) w w') := by
  let φ := fun x => (Φ x).toLinearEquiv
  let c := binaryFactorRatio φ h k target
  have hc := binaryFactorRatio_smooth Φ hΦ h k target hh hk ht
  have hcpos := binaryFactorRatio_pos φ h k target
  let h' := smoothScaledLineMetric c hcpos hc h
  have hh' : IsHermitian h' := by
    intro x v w
    change c x * h.inner x (Complex.I • v) (Complex.I • w) = c x * h.inner x v w
    rw [hh]
  refine ⟨c, h', hc, hcpos, hh', fun _ _ _ => rfl, ?_⟩
  intro x v v' w w'
  have hi (a b : V x) : h'.inner x a b = c x * h.inner x a b := rfl
  have hp : complexPair (h'.inner x) v v' = (c x : ℂ) * complexPair (h.inner x) v v' := by
    apply Complex.ext <;> simp [complexPair, hi]
  rw [hp, mul_assoc]
  exact binaryFactorRatio_pair φ h k target hh hk ht x v v' w w'
end HermitianCurvatureCandidates
