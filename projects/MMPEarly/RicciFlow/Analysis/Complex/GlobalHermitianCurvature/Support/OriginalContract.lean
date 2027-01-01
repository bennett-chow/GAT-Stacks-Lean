/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.Helpers.NativeGeometry

/-! Entire proposed SOURCE contract; not elaborated. All geometry is native. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity

namespace HermitianLineCurvatureOriginal
universe uE uM uF uV uW uA uE' uN
open HermitianCurvatureGeometry
section Base
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The real smooth structure inherited from the given complex manifold. -/
local instance : IsManifold 𝓘(ℝ, E) ∞ M := HermitianCurvatureGeometry.compatibleRealIsManifold
section RankOne
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]
/-- Generic rank-one model, including the pinned DG tensor model. -/
def CanonicalContract : Prop :=
  Module.finrank ℂ F = 1 →
  ∀ h : Metric (E := E) (F := F) (V := V), Hermitian h →
    ∃ R : DifferentialForm 𝓘(ℝ, E) M 2, CurvatureLaw h R ∧
      ∀ S : DifferentialForm 𝓘(ℝ, E) M 2, FrameLaw h S → S = R
end RankOne

section Lines
variable {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
  {W : M → Type uW} [TopologicalSpace (TotalSpace ℂ W)]
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)]
  [FiberBundle ℂ W] [VectorBundle ℂ ℂ W] [VectorBundle ℝ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)]
  {A : M → Type uA} [TopologicalSpace (TotalSpace ℂ A)]
  [∀ x, TopologicalSpace (A x)] [∀ x, AddCommGroup (A x)]
  [∀ x, Module ℂ (A x)] [∀ x, Module ℝ (A x)]
  [∀ x, IsScalarTower ℝ ℂ (A x)]
  [∀ x, IsTopologicalAddGroup (A x)] [∀ x, ContinuousSMul ℂ (A x)]
  [∀ x, ContinuousConstSMul ℝ (A x)]
  [FiberBundle ℂ A] [VectorBundle ℂ ℂ A] [VectorBundle ℝ ℂ A]
  [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)]
/-- The real metric, topology, all pure pairings and curvature sum are produced together. -/
def BinaryContract : Prop :=
  ∀ (h : LineMetric (E := E) (V := V)) (_hh : IsHermitian h)
    (k : LineMetric (E := E) (V := W)) (_hk : IsHermitian k),
  letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  letI (x : M) : TopologicalSpace (V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ V W x
  letI : TopologicalSpace
      (TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x)) :=
    Bundle.TensorProduct.tensorTotalSpaceTop
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  letI : FiberBundle (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.fiberBundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  letI : VectorBundle ℂ (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.vectorBundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  letI : ContMDiffVectorBundle ∞ (ℂ ⊗[ℂ] ℂ)
      (fun x : M => V x ⊗[ℂ] W x) 𝓘(ℂ, E) :=
    (Bundle.TensorProduct.vectorPrebundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
      (E₁ := V) (E₂ := W)).contMDiffVectorBundle 𝓘(ℂ, E)
  ∃ realBundle : VectorBundle ℝ (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x),
  letI := realBundle
  ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞
      (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x),
  ∃ Rh Rk Rg : DifferentialForm 𝓘(ℝ, E) M 2,
    CurvatureLaw h Rh ∧ CurvatureLaw k Rk ∧ CurvatureLaw g Rg ∧
    Hermitian g ∧ Rg = Rh + Rk ∧
    (∀ x v v' w w', complexPair (g.inner x) (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
      complexPair (h.inner x) v v' * complexPair (k.inner x) w w') ∧
    (∀ x v w, g.inner x (v ⊗ₜ[ℂ] w) (v ⊗ₜ[ℂ] w) =
      h.inner x v v * k.inner x w w)

/-- The SAME already constructed, geometry-first all-degree tensor-power atlas. -/
def PowerContract : Prop :=
  let G := fun m => sharedPowerGeometry (E := E) (V := V) m
  (∀ m, PowerAtlasLaw (G m)) ∧ UnitFirstLaw G ∧
  ∀ (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h),
    let g := fun m => canonicalPowerMetric m h hh
    ∃ Rh : DifferentialForm 𝓘(ℝ, E) M 2,
    ∃ R : ℕ → DifferentialForm 𝓘(ℝ, E) M 2,
      CurvatureLaw h Rh ∧
      (∀ m, PowerMetricLaw (G m) h (g m)) ∧
      (∀ l m, MultiplicationLaw G g l m) ∧
      (∀ m, R m = (m : ℝ) • Rh) ∧ R 0 = 0 ∧ R 1 = Rh ∧
      (∀ m, let G := G m
        letI (x : M) := G.fiberTop x
        letI := G.totalTop
        letI (x : M) := G.addTop x
        letI (x : M) := G.complexScalar x
        letI (x : M) := G.realScalar x
        letI (x : M) := G.t2 x
        letI := G.fiberBundle
        letI := G.complexBundle
        letI := G.realBundle
        letI := G.complexSmooth
        letI := G.realSmooth
        CurvatureLaw (g m) (R m))

/-- Positive scaling and the actual prescribed root are distinct outputs. -/
def ScalingRootContract : Prop :=
  (∀ (h : LineMetric (E := E) (V := V)) (_hh : IsHermitian h)
      (c : M → ℝ) (hc : ∀ x, 0 < c x)
      (hcs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c),
    ∃ hlog : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ c),
    ∃ Rh Rc : DifferentialForm 𝓘(ℝ, E) M 2,
      let h' := smoothScaledLineMetric c hc hcs h
      CurvatureLaw h Rh ∧ CurvatureLaw h' Rc ∧ IsHermitian h' ∧
      (∀ x v w, h'.inner x v w = c x * h.inner x v w) ∧
      Rc = Rh - DifferentialForm.exteriorDerivative
        (HermitianCurvatureGeometry.compatibleDC ⟨Real.log ∘ c, hlog⟩)) ∧
  (∀ (m : ℕ), 0 < m →
    let G := sharedPowerGeometry (E := E) (V := V) m
    letI (x : M) := G.fiberTop x
    letI := G.totalTop
    letI (x : M) := G.addTop x
    letI (x : M) := G.complexScalar x
    letI (x : M) := G.realScalar x
    letI (x : M) := G.t2 x
    letI := G.fiberBundle
    letI := G.complexBundle
    letI := G.realBundle
    letI := G.complexSmooth
    letI := G.realSmooth
    ∀ (h : LineMetric (E := E) (V := V)), IsHermitian h →
    ∀ target : PowerMetric G,
      (∀ x a b, powerInner target x (Complex.I • a) (Complex.I • b) =
        powerInner target x a b) →
      ∃ (c : M → ℝ) (h' : LineMetric (E := E) (V := V)),
      ∃ Rh Rt : DifferentialForm 𝓘(ℝ, E) M 2,
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c ∧ (∀ x, 0 < c x) ∧
        IsHermitian h' ∧ (∀ x v w, h'.inner x v w = c x * h.inner x v w) ∧
        PowerMetricLaw G h' target ∧ CurvatureLaw h' Rh ∧
        CurvatureLaw target Rt ∧ (m : ℝ) • Rh = Rt)

/-- Original V⊗W ≃ A^m factorization: adjust V, preserve W,A and their actual metrics. -/
def QuotientContract : Prop :=
  ∀ m : ℕ, 0 < m →
  let G := sharedPowerGeometry (E := E) (V := A) m
  letI (x : M) := G.fiberTop x
  letI := G.totalTop
  letI (x : M) := G.addTop x
  letI (x : M) := G.complexScalar x
  letI (x : M) := G.realScalar x
  letI (x : M) := G.t2 x
  letI := G.fiberBundle
  letI := G.complexBundle
  letI := G.realBundle
  letI := G.complexSmooth
  letI := G.realSmooth
  letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  letI (x : M) : TopologicalSpace (V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ V W x
  letI : TopologicalSpace
      (TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x)) :=
    Bundle.TensorProduct.tensorTotalSpaceTop
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  letI : FiberBundle (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.fiberBundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  letI : VectorBundle ℂ (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.vectorBundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  letI : ContMDiffVectorBundle ∞ (ℂ ⊗[ℂ] ℂ)
      (fun x : M => V x ⊗[ℂ] W x) 𝓘(ℂ, E) :=
    (Bundle.TensorProduct.vectorPrebundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
      (E₁ := V) (E₂ := W)).contMDiffVectorBundle 𝓘(ℂ, E)
  ∀ Φ : ∀ x, (V x ⊗[ℂ] W x) ≃L[ℂ] GlobalHermitianTensorPower.PowerFiber (V := A) m x,
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ))
      ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x => V x ⊗[ℂ] W x) =>
        TotalSpace.mk' ℂ p.proj (Φ p.proj p.2)) →
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ))
      ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ)) ∞
      (fun p : TotalSpace ℂ (GlobalHermitianTensorPower.PowerFiber (V := A) m) =>
        TotalSpace.mk' (E := fun x => V x ⊗[ℂ] W x)
          (ℂ ⊗[ℂ] ℂ) p.proj ((Φ p.proj).symm p.2)) →
  ∀ (h : LineMetric (E := E) (V := V)) (k : LineMetric (E := E) (V := W))
    (a : LineMetric (E := E) (V := A)),
    IsHermitian h → IsHermitian k → ∀ ha : IsHermitian a,
    ∃ (c : M → ℝ) (h' : LineMetric (E := E) (V := V)),
    ∃ Rh Rk Ra : DifferentialForm 𝓘(ℝ, E) M 2,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c ∧ (∀ x, 0 < c x) ∧
      IsHermitian h' ∧ (∀ x v w, h'.inner x v w = c x * h.inner x v w) ∧
      CurvatureLaw h' Rh ∧ CurvatureLaw k Rk ∧ CurvatureLaw a Ra ∧
      Rh + Rk = (m : ℝ) • Ra ∧
      (∀ x v v' w w', powerPair (canonicalPowerMetric m a ha) x
        (Φ x (v ⊗ₜ[ℂ] w)) (Φ x (v' ⊗ₜ[ℂ] w')) =
        complexPair (h'.inner x) v v' * complexPair (k.inner x) w w')
end Lines

section Pullback
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]
  {E' : Type uE'} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [NormedSpace ℝ E'] [IsScalarTower ℝ ℂ E'] [FiniteDimensional ℂ E']
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E' N]
  [IsManifold 𝓘(ℂ, E') ∞ N]
/-- The real smooth structure inherited from the given complex manifold. -/
local instance : IsManifold 𝓘(ℝ, E') ∞ N := HermitianCurvatureGeometry.compatibleRealIsManifold

/-- No injectivity, submersion or dimension equality is required of p. -/
def PullbackContract : Prop :=
  Module.finrank ℂ F = 1 →
  ∀ (p : C^∞⟮𝓘(ℂ, E'), N; 𝓘(ℂ, E), M⟯)
    (h : Metric (E := E) (F := F) (V := V)), Hermitian h →
    letI (y : N) : AddCommGroup ((p *ᵖ V) y) :=
      inferInstanceAs (AddCommGroup (V (p y)))
    letI (y : N) : IsScalarTower ℝ ℂ ((p *ᵖ V) y) :=
      inferInstanceAs (IsScalarTower ℝ ℂ (V (p y)))
    letI (y : N) : IsTopologicalAddGroup ((p *ᵖ V) y) :=
      inferInstanceAs (IsTopologicalAddGroup (V (p y)))
    letI (y : N) : ContinuousSMul ℂ ((p *ᵖ V) y) :=
      inferInstanceAs (ContinuousSMul ℂ (V (p y)))
    letI (y : N) : ContinuousConstSMul ℝ ((p *ᵖ V) y) :=
      inferInstanceAs (ContinuousConstSMul ℝ (V (p y)))
    letI : VectorBundle ℝ F (p *ᵖ V) :=
      GlobalHermitianTensorMetric.native_vectorBundle_real (p *ᵖ V)
    ∃ hp : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E') ∞ F (p *ᵖ V),
    ∃ R : DifferentialForm 𝓘(ℝ, E) M 2,
    ∃ Rp : DifferentialForm 𝓘(ℝ, E') N 2,
      Hermitian hp ∧ (∀ y v w, hp.inner y v w = h.inner (p y) v w) ∧
      CurvatureLaw h R ∧ CurvatureLaw hp Rp ∧
      (∀ y (v w : TangentSpace 𝓘(ℝ, E') y),
        Rp y ![v,w] = R (p y)
          ![mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) p y v,
            mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) p y w])
end Pullback
end Base

/-- Complete family with independent model/base/fibre universes. -/
def WholeGeometricFamily : Prop :=
  (∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)],
    CanonicalContract (E := E) (F := F) (V := V)) ∧
  (∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
  {W : M → Type uW} [TopologicalSpace (TotalSpace ℂ W)]
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)]
  [FiberBundle ℂ W] [VectorBundle ℂ ℂ W] [VectorBundle ℝ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)]
  {A : M → Type uA} [TopologicalSpace (TotalSpace ℂ A)]
  [∀ x, TopologicalSpace (A x)] [∀ x, AddCommGroup (A x)]
  [∀ x, Module ℂ (A x)] [∀ x, Module ℝ (A x)]
  [∀ x, IsScalarTower ℝ ℂ (A x)]
  [∀ x, IsTopologicalAddGroup (A x)] [∀ x, ContinuousSMul ℂ (A x)]
  [∀ x, ContinuousConstSMul ℝ (A x)]
  [FiberBundle ℂ A] [VectorBundle ℂ ℂ A] [VectorBundle ℝ ℂ A]
  [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)],
    BinaryContract (E := E) (V := V) (W := W) ∧
    PowerContract (E := E) (V := V) ∧
    ScalingRootContract (E := E) (V := V) ∧
    QuotientContract (E := E) (V := V) (W := W) (A := A)) ∧
  (∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]
    {E' : Type uE'} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedSpace ℝ E'] [IsScalarTower ℝ ℂ E'] [FiniteDimensional ℂ E']
    {N : Type uN} [TopologicalSpace N] [ChartedSpace E' N]
    [IsManifold 𝓘(ℂ, E') ∞ N],
    PullbackContract (E := E) (M := M) (F := F) (V := V) (E' := E') (N := N))
end HermitianLineCurvatureOriginal
