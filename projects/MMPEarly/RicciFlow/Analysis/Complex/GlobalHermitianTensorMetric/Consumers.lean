/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianTensorMetric.OriginalProof

/-! The original tensor-metric family and all genuine geometric model consumers. -/
noncomputable section
open Bundle Set Manifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity

namespace GlobalHermitianTensorMetricOriginal
universe uE uM uV uW uA

/-- The actual trivial complex line over the complex plane. -/
abbrev CLine := Bundle.Trivial ℂ ℂ
/-- The native smooth positive real metric type on the model line. -/
abbrev CMetric := LineMetric (E := ℂ) (V := CLine)
/-- The native smooth complex section type on the model line. -/
abbrev CSection := HolSection (E := ℂ) (V := CLine)

/-- Exact model metric equation, not a supplied metric existence assumption. -/
def Weighted (h : CMetric) (ψ : ℂ → ℝ) : Prop :=
  ∀ z v w, h.inner z v w = Real.exp (-ψ z) * (star v * w).re

/-- Genuine variable metrics, two distinct zero divisors, positive off-divisor norm,
and nonconstant holomorphic frame change in the same produced binary metric. -/
def NonconstantBinaryModel : Prop :=
  ∃ (h k : CMetric) (σ τ e f e' : CSection),
  IsHermitian h ∧ IsHermitian k ∧
  Weighted h (fun z => Complex.normSq z) ∧
  Weighted k (fun z => 2 * Complex.normSq z + 1) ∧
  (∀ z, σ z = z ∧ τ z = z - 1 ∧ e z = 1 ∧ f z = 1 ∧ e' z = Complex.exp z) ∧
  letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  letI (z : ℂ) := Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ CLine CLine z
  letI := Bundle.TensorProduct.tensorTotalSpaceTop
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ) (E₁ := CLine) (E₂ := CLine)
  letI := Bundle.TensorProduct.fiberBundle
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ) (E₁ := CLine) (E₂ := CLine)
  letI := Bundle.TensorProduct.vectorBundle
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ) (E₁ := CLine) (E₂ := CLine)
  ∃ R : VectorBundle ℝ (ℂ ⊗[ℂ] ℂ) (fun z : ℂ => CLine z ⊗[ℂ] CLine z),
  letI := R
  ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞
      (ℂ ⊗[ℂ] ℂ) (fun z : ℂ => CLine z ⊗[ℂ] CLine z),
    (∀ z v v' w w', g.inner z (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
      h.inner z v v' * k.inner z w w' -
        h.inner z (Complex.I • v) v' * k.inner z (Complex.I • w) w') ∧
    g.inner 0 ((1 : ℂ) ⊗ₜ[ℂ] Complex.I) (Complex.I ⊗ₜ[ℂ] (1 : ℂ)) = Real.exp (-1) ∧
    g.inner 0 ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (Complex.I ⊗ₜ[ℂ] Complex.I) = -Real.exp (-1) ∧
    (let s := ContMDiffSection.tensorProduct 𝓘(ℂ, ℂ) ∞ σ τ
     let ef := ContMDiffSection.tensorProduct 𝓘(ℂ, ℂ) ∞ e f
     let e'f := ContMDiffSection.tensorProduct 𝓘(ℂ, ℂ) ∞ e' f
     (∀ z, g.inner z (s z) (s z) = Real.exp (-3 * Complex.normSq z - 1) *
       Complex.normSq z * Complex.normSq (z - 1)) ∧
     ({z | s z = 0} = ({0, 1} : Set ℂ)) ∧
     g.inner 2 (s 2) (s 2) = 4 * Real.exp (-13) ∧
     0 < g.inner 2 (s 2) (s 2) ∧
     1 - Real.log (g.inner 2 (s 2) (s 2)) = 14 - Real.log 4 ∧
     (∀ z, -Real.log (g.inner z (e'f z) (e'f z)) =
       -Real.log (g.inner z (ef z) (ef z)) - 2 * z.re) ∧
     (∀ z : Model 1,
       ddC (fun y => -Real.log (g.inner (y 0) (e'f (y 0)) (e'f (y 0)))) z =
         ddC (fun y => -Real.log (g.inner (y 0) (ef (y 0)) (ef (y 0)))) z))

/-- Binary unit and zero section are real produced metrics/sections, not empty domains. -/
def UnitZeroBinaryModel : Prop :=
  ∃ (h k : CMetric) (one zero : CSection),
    IsHermitian h ∧ IsHermitian k ∧ Weighted h (fun _ => 0) ∧
    Weighted k (fun _ => 0) ∧ (∀ z, one z = 1 ∧ zero z = 0) ∧
  letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  letI (z : ℂ) := Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ CLine CLine z
  letI := Bundle.TensorProduct.tensorTotalSpaceTop
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ) (E₁ := CLine) (E₂ := CLine)
  letI := Bundle.TensorProduct.fiberBundle
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ) (E₁ := CLine) (E₂ := CLine)
  letI := Bundle.TensorProduct.vectorBundle
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ) (E₁ := CLine) (E₂ := CLine)
  ∃ R : VectorBundle ℝ (ℂ ⊗[ℂ] ℂ) (fun z : ℂ => CLine z ⊗[ℂ] CLine z),
  letI := R
  ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞
      (ℂ ⊗[ℂ] ℂ) (fun z : ℂ => CLine z ⊗[ℂ] CLine z),
    (∀ z v v' w w', g.inner z (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
      h.inner z v v' * k.inner z w w' -
        h.inner z (Complex.I • v) v' * k.inner z (Complex.I • w) w') ∧
    (let u := ContMDiffSection.tensorProduct 𝓘(ℂ, ℂ) ∞ one one
     let v := ContMDiffSection.tensorProduct 𝓘(ℂ, ℂ) ∞ zero one
     (∀ z, u z = (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) ∧ g.inner z (u z) (u z) = 1 ∧
       1 - Real.log (g.inner z (u z) (u z)) = 1) ∧
     (∀ z, v z = 0 ∧ g.inner z (v z) (v z) = 0) ∧
     {z | v z = 0} = Set.univ)

/-- Positive power, zero power, actual successor, unit and associativity on one system. -/
def NonconstantPowerModel : Prop :=
  ∃ (h : CMetric) (σ : CSection),
    IsHermitian h ∧ Weighted h (fun z => Complex.normSq z) ∧ (∀ z, σ z = z) ∧
  ∃ G : ∀ m, PowerGeometry (E := ℂ) (V := CLine) m,
  ∃ g : ∀ m, PowerMetric (G m),
    (∀ m, PowerAtlasLaw (G m) ∧ PowerMetricLaw (G m) h (g m)) ∧
    UnitFirstLaw G ∧ (∀ l m, MultiplicationLaw G g l m) ∧
    (∀ m z, powerInner (g m) z (powerSection m σ z) (powerSection m σ z) =
      (Real.exp (-Complex.normSq z) * Complex.normSq z) ^ m) ∧
    (∀ m, powerInner (g m) 2 (powerSection m σ 2) (powerSection m σ 2) =
      (4 * Real.exp (-4)) ^ m) ∧
    (∀ z, powerInner (g 0) z (powerSection 0 σ z) (powerSection 0 σ z) = 1) ∧
    (∀ m, 0 < m → {z | powerSection m σ z = 0} = ({0} : Set ℂ)) ∧
    (∀ m z, powerSection (m + 1) σ z = powerMul (powerSection m σ z) (powerSection 1 σ z)) ∧
    (∀ l m n z (a : PowerFiber (V := CLine) l z)
      (b : PowerFiber (V := CLine) m z) (c : PowerFiber (V := CLine) n z),
      TensorPower.cast ℂ (CLine z) (Nat.add_assoc l m n)
        (powerMul (powerMul a b) c) = powerMul a (powerMul b c))

/-- Nonconstant positive root of a prescribed power metric, with a numerical point check.
The target is itself constructed here, so this is a genuine input-producing consumer. -/
def PrescribedPowerModel : Prop :=
  ∀ m : ℕ, 0 < m →
  ∃ (h h' : CMetric) (σ : CSection),
    IsHermitian h ∧ Weighted h (fun _ => 0) ∧ (∀ z, σ z = z) ∧
    IsHermitian h' ∧ Weighted h' (fun z => (Complex.normSq z + 1) / (m : ℝ)) ∧
  ∃ G : PowerGeometry (E := ℂ) (V := CLine) m,
  ∃ target : PowerMetric G,
    PowerAtlasLaw G ∧ PowerMetricLaw G h' target ∧
    (∀ z (v w : Fin m → ℂ),
      powerPair target z (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        (Real.exp (-(Complex.normSq z + 1)) : ℂ) * ∏ i, star (v i) * w i) ∧
    (∀ z, (Real.exp (-(Complex.normSq z + 1) / (m : ℝ))) ^ m =
      Real.exp (-(Complex.normSq z + 1))) ∧
    (∀ z, powerInner target z (powerSection m σ z) (powerSection m σ z) =
      Real.exp (-(Complex.normSq z + 1)) * Complex.normSq z ^ m) ∧
    powerInner target 2 (powerSection m σ 2) (powerSection m σ 2) = Real.exp (-5) * 4 ^ m

/-- Original resolution-type factorization with a nonconstant holomorphic multiplier.
Phi has coefficient exp(z), so the factor correction contains +2 Re(z)/m. -/
def ResolutionFactorModel : Prop :=
  ∀ m : ℕ, 0 < m →
  ∃ (h' k target : CMetric) (σ τ s : CSection),
    IsHermitian h' ∧ IsHermitian k ∧ IsHermitian target ∧
    Weighted k (fun z => 2 * Complex.normSq z + 1) ∧
    Weighted target (fun z => 5 * Complex.normSq z + 3) ∧
    Weighted h' (fun z => (3 * Complex.normSq z + 2 - 2 * z.re) / (m : ℝ)) ∧
    (∀ z, σ z = z ∧ τ z = z - 1 ∧ s z = Complex.exp z * z ^ m * (z - 1)) ∧
    (∀ z, normSquare target s z = normSquare h' σ z ^ m * normSquare k τ z) ∧
    ({z | s z = 0} = ({0, 1} : Set ℂ)) ∧
    (∀ z, z ≠ 0 → z ≠ 1 → sectionLog (normSquare target s) z =
      (m : ℝ) * sectionLog (normSquare h' σ) z +
        sectionLog (normSquare k τ) z - (m : ℝ)) ∧
    normSquare target s 2 = Real.exp (-19) * 4 ^ m ∧
    0 < normSquare target s 2 ∧
  ∃ G : PowerGeometry (E := ℂ) (V := CLine) m,
    PowerAtlasLaw G ∧
  letI (x : ℂ) := G.fiberTop x
  letI := G.totalTop
  letI (x : ℂ) := G.addTop x
  letI (x : ℂ) := G.complexScalar x
  letI (x : ℂ) := G.realScalar x
  letI := G.fiberBundle
  letI := G.complexBundle
  letI := G.realBundle
  letI := G.complexSmooth
  letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  letI (z : ℂ) := Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ
    (PowerFiber (V := CLine) m) CLine z
  letI := Bundle.TensorProduct.tensorTotalSpaceTop
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := CLine) m) (E₂ := CLine)
  letI := Bundle.TensorProduct.fiberBundle
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := CLine) m) (E₂ := CLine)
  letI := Bundle.TensorProduct.vectorBundle
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := CLine) m) (E₂ := CLine)
  ∃ φ : ∀ z, (PowerFiber (V := CLine) m z ⊗[ℂ] CLine z) ≃L[ℂ] CLine z,
    (∀ z (v : Fin m → ℂ) w,
      φ z (PiTensorProduct.tprod ℂ v ⊗ₜ[ℂ] w) = Complex.exp z * (∏ i, v i) * w) ∧
    ContMDiff ((𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ))
      ((𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace (ℂ ⊗[ℂ] ℂ)
        (fun z => PowerFiber (V := CLine) m z ⊗[ℂ] CLine z) =>
          TotalSpace.mk' ℂ p.proj (φ p.proj p.2)) ∧
    ContMDiff ((𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ))
      ((𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ)) ∞
      (fun p : TotalSpace ℂ CLine =>
        TotalSpace.mk' (E := fun z => PowerFiber (V := CLine) m z ⊗[ℂ] CLine z)
          (ℂ ⊗[ℂ] ℂ) p.proj ((φ p.proj).symm p.2)) ∧
    (∀ z, s z = φ z (powerSection m σ z ⊗ₜ[ℂ] τ z)) ∧
    (∀ z (v v' : Fin m → ℂ) (w w' : ℂ),
      complexPair (target.inner z) (φ z (PiTensorProduct.tprod ℂ v ⊗ₜ[ℂ] w))
        (φ z (PiTensorProduct.tprod ℂ v' ⊗ₜ[ℂ] w')) =
        (∏ i, complexPair (h'.inner z) (v i) (v' i)) * complexPair (k.inner z) w w')

/-- Rank zero is a nonempty base with rank ONE line fibres and actual nonzero power norm. -/
def RankZeroModel : Prop :=
  ∃ (h : LineMetric (E := Model 0) (V := Bundle.Trivial (Model 0) ℂ))
    (σ : HolSection (E := Model 0) (V := Bundle.Trivial (Model 0) ℂ)),
    IsHermitian h ∧ (∀ x v w, h.inner x v w = (star v * w).re) ∧ (∀ x, σ x = 2) ∧
  ∃ G : ∀ m, PowerGeometry (E := Model 0) (V := Bundle.Trivial (Model 0) ℂ) m,
  ∃ g : ∀ m, PowerMetric (G m),
    (∀ m, PowerAtlasLaw (G m) ∧ PowerMetricLaw (G m) h (g m)) ∧
    UnitFirstLaw G ∧ (∀ l m, MultiplicationLaw G g l m) ∧
    (∀ m x, powerInner (g m) x (powerSection m σ x) (powerSection m σ x) = 4 ^ m) ∧
    (∃ x : Model 0, powerInner (g 1) x (powerSection 1 σ x) (powerSection 1 σ x) = 4)

/-- Empty base is allowed at every model dimension and every original fibre universe. -/
def EmptyBaseModel : Prop :=
  ∀ {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
 [IsEmpty M],
  PowerSystemContract (E := E) (V := V) ∧ SmoothScaleContract (E := E) (V := V) ∧
  RatioContract (E := E) (V := V) ∧ PrescribedPowerRootContract (E := E) (V := V)

/-- Complete source family; the geometry and consumer universe parameters are explicit
and independent. Nothing is specialized to a single manifold or fibre universe. -/
def CompleteFamily : Prop :=
  WholeGeometricFamily.{uE, uM, uV, uW, uA} ∧
  NonconstantBinaryModel ∧ UnitZeroBinaryModel ∧ NonconstantPowerModel ∧
  PrescribedPowerModel ∧ ResolutionFactorModel ∧ RankZeroModel ∧
  EmptyBaseModel.{uE, uM, uV}

end GlobalHermitianTensorMetricOriginal

namespace GlobalHermitianTensorMetricSource
universe uE uM uV uW uA

/-- The actual trivial complex line over the complex plane. -/
abbrev CLine := Bundle.Trivial ℂ ℂ
/-- The native smooth positive real metric type on the model line. -/
abbrev CMetric := LineMetric (E := ℂ) (V := CLine)
/-- The native smooth complex section type on the model line. -/
abbrev CSection := HolSection (E := ℂ) (V := CLine)

/-- Exact model metric equation, not a supplied metric existence assumption. -/
def Weighted (h : CMetric) (ψ : ℂ → ℝ) : Prop :=
  ∀ z v w, h.inner z v w = Real.exp (-ψ z) * (star v * w).re

/-- Genuine variable metrics, two distinct zero divisors, positive off-divisor norm,
and nonconstant holomorphic frame change in the same produced binary metric. -/
def NonconstantBinaryModel : Prop :=
  ∃ (h k : CMetric) (σ τ e f e' : CSection),
  IsHermitian h ∧ IsHermitian k ∧
  Weighted h (fun z => Complex.normSq z) ∧
  Weighted k (fun z => 2 * Complex.normSq z + 1) ∧
  (∀ z, σ z = z ∧ τ z = z - 1 ∧ e z = 1 ∧ f z = 1 ∧ e' z = Complex.exp z) ∧
  letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  letI (z : ℂ) := Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ CLine CLine z
  letI := Bundle.TensorProduct.tensorTotalSpaceTop
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ) (E₁ := CLine) (E₂ := CLine)
  letI := Bundle.TensorProduct.fiberBundle
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ) (E₁ := CLine) (E₂ := CLine)
  letI := Bundle.TensorProduct.vectorBundle
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ) (E₁ := CLine) (E₂ := CLine)
  ∃ R : VectorBundle ℝ (ℂ ⊗[ℂ] ℂ) (fun z : ℂ => CLine z ⊗[ℂ] CLine z),
  letI := R
  ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞
      (ℂ ⊗[ℂ] ℂ) (fun z : ℂ => CLine z ⊗[ℂ] CLine z),
    (∀ z v v' w w', g.inner z (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
      h.inner z v v' * k.inner z w w' -
        h.inner z (Complex.I • v) v' * k.inner z (Complex.I • w) w') ∧
    g.inner 0 ((1 : ℂ) ⊗ₜ[ℂ] Complex.I) (Complex.I ⊗ₜ[ℂ] (1 : ℂ)) = Real.exp (-1) ∧
    g.inner 0 ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (Complex.I ⊗ₜ[ℂ] Complex.I) = -Real.exp (-1) ∧
    (let s := ContMDiffSection.tensorProduct 𝓘(ℂ, ℂ) ∞ σ τ
     let ef := ContMDiffSection.tensorProduct 𝓘(ℂ, ℂ) ∞ e f
     let e'f := ContMDiffSection.tensorProduct 𝓘(ℂ, ℂ) ∞ e' f
     (∀ z, g.inner z (s z) (s z) = Real.exp (-3 * Complex.normSq z - 1) *
       Complex.normSq z * Complex.normSq (z - 1)) ∧
     ({z | s z = 0} = ({0, 1} : Set ℂ)) ∧
     g.inner 2 (s 2) (s 2) = 4 * Real.exp (-13) ∧
     0 < g.inner 2 (s 2) (s 2) ∧
     1 - Real.log (g.inner 2 (s 2) (s 2)) = 14 - Real.log 4 ∧
     (∀ z, -Real.log (g.inner z (e'f z) (e'f z)) =
       -Real.log (g.inner z (ef z) (ef z)) - 2 * z.re) ∧
     (∀ z : Model 1,
       ddC (fun y => -Real.log (g.inner (y 0) (e'f (y 0)) (e'f (y 0)))) z =
         ddC (fun y => -Real.log (g.inner (y 0) (ef (y 0)) (ef (y 0)))) z))

/-- Binary unit and zero section are real produced metrics/sections, not empty domains. -/
def UnitZeroBinaryModel : Prop :=
  ∃ (h k : CMetric) (one zero : CSection),
    IsHermitian h ∧ IsHermitian k ∧ Weighted h (fun _ => 0) ∧
    Weighted k (fun _ => 0) ∧ (∀ z, one z = 1 ∧ zero z = 0) ∧
  letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  letI (z : ℂ) := Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ CLine CLine z
  letI := Bundle.TensorProduct.tensorTotalSpaceTop
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ) (E₁ := CLine) (E₂ := CLine)
  letI := Bundle.TensorProduct.fiberBundle
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ) (E₁ := CLine) (E₂ := CLine)
  letI := Bundle.TensorProduct.vectorBundle
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ) (E₁ := CLine) (E₂ := CLine)
  ∃ R : VectorBundle ℝ (ℂ ⊗[ℂ] ℂ) (fun z : ℂ => CLine z ⊗[ℂ] CLine z),
  letI := R
  ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞
      (ℂ ⊗[ℂ] ℂ) (fun z : ℂ => CLine z ⊗[ℂ] CLine z),
    (∀ z v v' w w', g.inner z (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
      h.inner z v v' * k.inner z w w' -
        h.inner z (Complex.I • v) v' * k.inner z (Complex.I • w) w') ∧
    (let u := ContMDiffSection.tensorProduct 𝓘(ℂ, ℂ) ∞ one one
     let v := ContMDiffSection.tensorProduct 𝓘(ℂ, ℂ) ∞ zero one
     (∀ z, u z = (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) ∧ g.inner z (u z) (u z) = 1 ∧
       1 - Real.log (g.inner z (u z) (u z)) = 1) ∧
     (∀ z, v z = 0 ∧ g.inner z (v z) (v z) = 0) ∧
     {z | v z = 0} = Set.univ)

/-- Positive power, zero power, actual successor, unit and associativity on one system. -/
def NonconstantPowerModel : Prop :=
  ∃ (h : CMetric) (σ : CSection),
    IsHermitian h ∧ Weighted h (fun z => Complex.normSq z) ∧ (∀ z, σ z = z) ∧
  ∃ G : ∀ m, PowerGeometry (E := ℂ) (V := CLine) m,
  ∃ g : ∀ m, PowerMetric (G m),
    (∀ m, PowerAtlasLaw (G m) ∧ PowerMetricLaw (G m) h (g m)) ∧
    UnitFirstLaw G ∧ (∀ l m, MultiplicationLaw G g l m) ∧
    (∀ m z, powerInner (g m) z (powerSection m σ z) (powerSection m σ z) =
      (Real.exp (-Complex.normSq z) * Complex.normSq z) ^ m) ∧
    (∀ m, powerInner (g m) 2 (powerSection m σ 2) (powerSection m σ 2) =
      (4 * Real.exp (-4)) ^ m) ∧
    (∀ z, powerInner (g 0) z (powerSection 0 σ z) (powerSection 0 σ z) = 1) ∧
    (∀ m, 0 < m → {z | powerSection m σ z = 0} = ({0} : Set ℂ)) ∧
    (∀ m z, powerSection (m + 1) σ z = powerMul (powerSection m σ z) (powerSection 1 σ z)) ∧
    (∀ l m n z (a : PowerFiber (V := CLine) l z)
      (b : PowerFiber (V := CLine) m z) (c : PowerFiber (V := CLine) n z),
      TensorPower.cast ℂ (CLine z) (Nat.add_assoc l m n)
        (powerMul (powerMul a b) c) = powerMul a (powerMul b c))

/-- Nonconstant positive root of a prescribed power metric, with a numerical point check.
The target is itself constructed here, so this is a genuine input-producing consumer. -/
def PrescribedPowerModel : Prop :=
  ∀ m : ℕ, 0 < m →
  ∃ (h h' : CMetric) (σ : CSection),
    IsHermitian h ∧ Weighted h (fun _ => 0) ∧ (∀ z, σ z = z) ∧
    IsHermitian h' ∧ Weighted h' (fun z => (Complex.normSq z + 1) / (m : ℝ)) ∧
  ∃ G : PowerGeometry (E := ℂ) (V := CLine) m,
  ∃ target : PowerMetric G,
    PowerAtlasLaw G ∧ PowerMetricLaw G h' target ∧
    (∀ z (v w : Fin m → ℂ),
      powerPair target z (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        (Real.exp (-(Complex.normSq z + 1)) : ℂ) * ∏ i, star (v i) * w i) ∧
    (∀ z, (Real.exp (-(Complex.normSq z + 1) / (m : ℝ))) ^ m =
      Real.exp (-(Complex.normSq z + 1))) ∧
    (∀ z, powerInner target z (powerSection m σ z) (powerSection m σ z) =
      Real.exp (-(Complex.normSq z + 1)) * Complex.normSq z ^ m) ∧
    powerInner target 2 (powerSection m σ 2) (powerSection m σ 2) = Real.exp (-5) * 4 ^ m

/-- Original resolution-type factorization with a nonconstant holomorphic multiplier.
Phi has coefficient exp(z), so the factor correction contains +2 Re(z)/m. -/
def ResolutionFactorModel : Prop :=
  ∀ m : ℕ, 0 < m →
  ∃ (h' k target : CMetric) (σ τ s : CSection),
    IsHermitian h' ∧ IsHermitian k ∧ IsHermitian target ∧
    Weighted k (fun z => 2 * Complex.normSq z + 1) ∧
    Weighted target (fun z => 5 * Complex.normSq z + 3) ∧
    Weighted h' (fun z => (3 * Complex.normSq z + 2 - 2 * z.re) / (m : ℝ)) ∧
    (∀ z, σ z = z ∧ τ z = z - 1 ∧ s z = Complex.exp z * z ^ m * (z - 1)) ∧
    (∀ z, normSquare target s z = normSquare h' σ z ^ m * normSquare k τ z) ∧
    ({z | s z = 0} = ({0, 1} : Set ℂ)) ∧
    (∀ z, z ≠ 0 → z ≠ 1 → sectionLog (normSquare target s) z =
      (m : ℝ) * sectionLog (normSquare h' σ) z +
        sectionLog (normSquare k τ) z - (m : ℝ)) ∧
    normSquare target s 2 = Real.exp (-19) * 4 ^ m ∧
    0 < normSquare target s 2 ∧
  ∃ G : PowerGeometry (E := ℂ) (V := CLine) m,
    PowerAtlasLaw G ∧
  letI (x : ℂ) := G.fiberTop x
  letI := G.totalTop
  letI (x : ℂ) := G.addTop x
  letI (x : ℂ) := G.complexScalar x
  letI (x : ℂ) := G.realScalar x
  letI := G.fiberBundle
  letI := G.complexBundle
  letI := G.realBundle
  letI := G.complexSmooth
  letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  letI (z : ℂ) := Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ
    (PowerFiber (V := CLine) m) CLine z
  letI := Bundle.TensorProduct.tensorTotalSpaceTop
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := CLine) m) (E₂ := CLine)
  letI := Bundle.TensorProduct.fiberBundle
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := CLine) m) (E₂ := CLine)
  letI := Bundle.TensorProduct.vectorBundle
    (𝕜 := ℂ) (B := ℂ) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := CLine) m) (E₂ := CLine)
  ∃ φ : ∀ z, (PowerFiber (V := CLine) m z ⊗[ℂ] CLine z) ≃L[ℂ] CLine z,
    (∀ z (v : Fin m → ℂ) w,
      φ z (PiTensorProduct.tprod ℂ v ⊗ₜ[ℂ] w) = Complex.exp z * (∏ i, v i) * w) ∧
    ContMDiff ((𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ))
      ((𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace (ℂ ⊗[ℂ] ℂ)
        (fun z => PowerFiber (V := CLine) m z ⊗[ℂ] CLine z) =>
          TotalSpace.mk' ℂ p.proj (φ p.proj p.2)) ∧
    ContMDiff ((𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ))
      ((𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ)) ∞
      (fun p : TotalSpace ℂ CLine =>
        TotalSpace.mk' (E := fun z => PowerFiber (V := CLine) m z ⊗[ℂ] CLine z)
          (ℂ ⊗[ℂ] ℂ) p.proj ((φ p.proj).symm p.2)) ∧
    (∀ z, s z = φ z (powerSection m σ z ⊗ₜ[ℂ] τ z)) ∧
    (∀ z (v v' : Fin m → ℂ) (w w' : ℂ),
      complexPair (target.inner z) (φ z (PiTensorProduct.tprod ℂ v ⊗ₜ[ℂ] w))
        (φ z (PiTensorProduct.tprod ℂ v' ⊗ₜ[ℂ] w')) =
        (∏ i, complexPair (h'.inner z) (v i) (v' i)) * complexPair (k.inner z) w w')

/-- Rank zero is a nonempty base with rank ONE line fibres and actual nonzero power norm. -/
def RankZeroModel : Prop :=
  ∃ (h : LineMetric (E := Model 0) (V := Bundle.Trivial (Model 0) ℂ))
    (σ : HolSection (E := Model 0) (V := Bundle.Trivial (Model 0) ℂ)),
    IsHermitian h ∧ (∀ x v w, h.inner x v w = (star v * w).re) ∧ (∀ x, σ x = 2) ∧
  ∃ G : ∀ m, PowerGeometry (E := Model 0) (V := Bundle.Trivial (Model 0) ℂ) m,
  ∃ g : ∀ m, PowerMetric (G m),
    (∀ m, PowerAtlasLaw (G m) ∧ PowerMetricLaw (G m) h (g m)) ∧
    UnitFirstLaw G ∧ (∀ l m, MultiplicationLaw G g l m) ∧
    (∀ m x, powerInner (g m) x (powerSection m σ x) (powerSection m σ x) = 4 ^ m) ∧
    (∃ x : Model 0, powerInner (g 1) x (powerSection 1 σ x) (powerSection 1 σ x) = 4)

/-- Empty base is allowed at every model dimension and every original fibre universe. -/
def EmptyBaseModel : Prop :=
  ∀ {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
 [IsEmpty M],
  PowerSystemContract (E := E) (V := V) ∧ SmoothScaleContract (E := E) (V := V) ∧
  RatioContract (E := E) (V := V) ∧ PrescribedPowerRootContract (E := E) (V := V)

/-- Complete source family; the geometry and consumer universe parameters are explicit
and independent. Nothing is specialized to a single manifold or fibre universe. -/
def CompleteFamily : Prop :=
  WholeGeometricFamily.{uE, uM, uV, uW, uA} ∧
  NonconstantBinaryModel ∧ UnitZeroBinaryModel ∧ NonconstantPowerModel ∧
  PrescribedPowerModel ∧ ResolutionFactorModel ∧ RankZeroModel ∧
  EmptyBaseModel.{uE, uM, uV}

end GlobalHermitianTensorMetricSource

namespace GlobalTensorMetricCorrespondence
universe uE uM uV uW uA

/-- Full original/native correspondence for `binary_function`. -/
theorem binary_function : @GlobalHermitianTensorMetricOriginal.BinaryContract.{uE, uM, uV, uW} =
    @GlobalHermitianTensorMetricSource.BinaryContract.{uE, uM, uV, uW} := rfl

/-- Full original/native correspondence for `scale_function`. -/
theorem scale_function : @GlobalHermitianTensorMetricOriginal.SmoothScaleContract.{uE, uM, uV} =
    @GlobalHermitianTensorMetricSource.SmoothScaleContract.{uE, uM, uV} := rfl

/-- Full original/native correspondence for `ratio_function`. -/
theorem ratio_function : @GlobalHermitianTensorMetricOriginal.RatioContract.{uE, uM, uV} =
    @GlobalHermitianTensorMetricSource.RatioContract.{uE, uM, uV} := rfl

/-- Full original/native correspondence for `powers_function`. -/
theorem powers_function : @GlobalHermitianTensorMetricOriginal.PowerSystemContract.{uE, uM, uV} =
    @GlobalHermitianTensorMetricSource.PowerSystemContract.{uE, uM, uV} := rfl

/-- Full original/native correspondence for `root_function`. -/
theorem root_function :
    @GlobalHermitianTensorMetricOriginal.PrescribedPowerRootContract.{uE, uM, uV} =
    @GlobalHermitianTensorMetricSource.PrescribedPowerRootContract.{uE, uM, uV} := rfl

/-- Full original/native correspondence for `factor_function`. -/
theorem factor_function :
    @GlobalHermitianTensorMetricOriginal.FactorAdjustmentContract.{uE, uM, uV, uW, uA} =
    @GlobalHermitianTensorMetricSource.FactorAdjustmentContract.{uE, uM, uV, uW, uA} := rfl

/-- Full original/native correspondence for `geometry_function`. -/
theorem geometry_function :
    @GlobalHermitianTensorMetricOriginal.WholeGeometricFamily.{uE, uM, uV, uW, uA} =
    @GlobalHermitianTensorMetricSource.WholeGeometricFamily.{uE, uM, uV, uW, uA} := rfl

/-- Full original/native correspondence for `power_geometry_function`. -/
theorem power_geometry_function : @GlobalHermitianTensorMetricOriginal.PowerGeometry.{uE, uM, uV} =
    @GlobalHermitianTensorMetricSource.PowerGeometry.{uE, uM, uV} := rfl

/-- Full original/native correspondence for `complex_pair_function`. -/
theorem complex_pair_function : @GlobalHermitianTensorMetricOriginal.complexPair.{uV} =
    @GlobalHermitianTensorMetricSource.complexPair.{uV} := rfl

/-- Full original/native correspondence for `power_section_function`. -/
theorem power_section_function : @GlobalHermitianTensorMetricOriginal.powerSection.{uM, uV} =
    @GlobalHermitianTensorMetricSource.powerSection.{uM, uV} := rfl

/-- Full original/native correspondence for `power_mul_function`. -/
theorem power_mul_function : @GlobalHermitianTensorMetricOriginal.powerMul.{uM, uV} =
    @GlobalHermitianTensorMetricSource.powerMul.{uM, uV} := rfl

/-- Full original/native correspondence for `NonconstantBinaryModel_identity`. -/
theorem NonconstantBinaryModel_identity :
    GlobalHermitianTensorMetricOriginal.NonconstantBinaryModel =
    GlobalHermitianTensorMetricSource.NonconstantBinaryModel := rfl

/-- Full original/native correspondence for `UnitZeroBinaryModel_identity`. -/
theorem UnitZeroBinaryModel_identity : GlobalHermitianTensorMetricOriginal.UnitZeroBinaryModel =
    GlobalHermitianTensorMetricSource.UnitZeroBinaryModel := rfl

/-- Full original/native correspondence for `NonconstantPowerModel_identity`. -/
theorem NonconstantPowerModel_identity : GlobalHermitianTensorMetricOriginal.NonconstantPowerModel =
    GlobalHermitianTensorMetricSource.NonconstantPowerModel := rfl

/-- Full original/native correspondence for `PrescribedPowerModel_identity`. -/
theorem PrescribedPowerModel_identity : GlobalHermitianTensorMetricOriginal.PrescribedPowerModel =
    GlobalHermitianTensorMetricSource.PrescribedPowerModel := rfl

/-- Full original/native correspondence for `ResolutionFactorModel_identity`. -/
theorem ResolutionFactorModel_identity : GlobalHermitianTensorMetricOriginal.ResolutionFactorModel =
    GlobalHermitianTensorMetricSource.ResolutionFactorModel := rfl

/-- Full original/native correspondence for `RankZeroModel_identity`. -/
theorem RankZeroModel_identity : GlobalHermitianTensorMetricOriginal.RankZeroModel =
    GlobalHermitianTensorMetricSource.RankZeroModel := rfl

/-- Full original/native correspondence for `empty_identity`. -/
theorem empty_identity : GlobalHermitianTensorMetricOriginal.EmptyBaseModel.{uE, uM, uV} =
    GlobalHermitianTensorMetricSource.EmptyBaseModel.{uE, uM, uV} := rfl

/-- Full original/native correspondence for `complete_family_identity`. -/
theorem complete_family_identity :
    GlobalHermitianTensorMetricOriginal.CompleteFamily.{uE, uM, uV, uW, uA} =
    GlobalHermitianTensorMetricSource.CompleteFamily.{uE, uM, uV, uW, uA} := rfl

end GlobalTensorMetricCorrespondence

namespace GlobalHermitianTensorMetricOriginal
open GlobalHermitianTensorMetric
universe uE uM uV uW uA

/-- A literal smooth function is a section of the original trivial line bundle. -/
def modelSection {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (hf : ContDiff ℂ ∞ f) :
    HolSection (E := E) (V := Bundle.Trivial E ℂ) := ⟨f, by
  intro x
  rw [contMDiffAt_section]
  simpa using hf.contMDiff x⟩

/-- Smoothness of the actual squared complex modulus. -/
theorem model_normSq_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ Complex.normSq := by
  have h : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := contDiff_id.norm_sq ℂ
  convert h.contMDiff using 1
  ext z
  exact Complex.normSq_eq_norm_sq z

/-- The original weighted metric predicate is realized by the public constructor. -/
theorem model_weighted (ψ : ℂ → ℝ) (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ) :
    Weighted (expWeightedLineMetric ψ hψ) ψ := expWeightedLineMetric_inner ψ hψ

/-- Diagonal coefficients are the original complex modulus, with no factor two. -/
theorem model_norm (ψ : ℂ → ℝ) (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ)
    (σ : CSection) (z : ℂ) :
    normSquare (expWeightedLineMetric ψ hψ) σ z = Real.exp (-ψ z) * Complex.normSq (σ z) := by
  change (expWeightedLineMetric ψ hψ).inner z (σ z) (σ z) = _
  rw [expWeightedLineMetric_inner, ← model_real_inner, real_inner_self_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]

/-- Full model pairing retains the actual conjugate-linear first convention. -/
theorem model_pair (ψ : ℂ → ℝ) (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ)
    (z v w : ℂ) :
    GlobalHermitianTensorMetric.complexPair ((expWeightedLineMetric ψ hψ).inner z) v w =
      (Real.exp (-ψ z) : ℂ) * (star v * w) := by
  rw [complexPair_coordinate (expWeightedLineMetric ψ hψ)
    (expWeightedLineMetric_hermitian ψ hψ) z (LinearEquiv.refl ℂ ℂ)]
  simp [expWeightedLineMetric_inner]

/-- The actual variable Gaussian line and its all-degree tensor system. -/
theorem nonconstant_power_model : NonconstantPowerModel := by
  let h := expWeightedLineMetric Complex.normSq model_normSq_smooth
  let σ : CSection := modelSection id contDiff_id
  have hh := expWeightedLineMetric_hermitian Complex.normSq model_normSq_smooth
  obtain ⟨G, hG, hunit, hsystem⟩ := power_system (E := ℂ) (V := CLine)
  obtain ⟨g, hg, hmul, hassoc, hsucc, _hunit, _hscale⟩ := hsystem h hh
  have hn (m : ℕ) (z : ℂ) : GlobalHermitianTensorMetric.powerInner (g m) z
      (GlobalHermitianTensorMetric.powerSection m σ z)
      (GlobalHermitianTensorMetric.powerSection m σ z) =
      (Real.exp (-Complex.normSq z) * Complex.normSq z) ^ m := by
    have he := ((hg m).2.2.2.1 σ).2.1 z
    change GlobalHermitianTensorMetric.powerInner _ _ _ _ = _ at he
    rw [model_norm] at he
    exact he
  refine ⟨h, σ, hh, model_weighted _ _, fun _ => rfl, G, g,
    fun m => ⟨hG m, hg m⟩, hunit, hmul, hn, ?_, ?_, ?_, hsucc σ, hassoc⟩
  · intro m
    change GlobalHermitianTensorMetric.powerInner (g m) 2
      (GlobalHermitianTensorMetric.powerSection m σ 2)
      (GlobalHermitianTensorMetric.powerSection m σ 2) = _
    rw [hn]
    norm_num [Complex.normSq_apply]
    ring
  · intro z
    change GlobalHermitianTensorMetric.powerInner (g 0) z
      (GlobalHermitianTensorMetric.powerSection 0 σ z)
      (GlobalHermitianTensorMetric.powerSection 0 σ z) = _
    rw [hn]
    simp
  · intro m hm
    have he := ((hg m).2.2.2.1 σ).2.2.1
    change {z | GlobalHermitianTensorMetric.powerSection m σ z = 0} = {0}
    rw [he]
    simp only [Nat.ne_of_gt hm]
    rfl

/-- The empty base still admits the same unrestricted native producer family. -/
theorem empty_base_model : EmptyBaseModel.{uE, uM, uV} := by
  unfold EmptyBaseModel
  intros
  exact ⟨power_system, smooth_scale, metric_ratio, prescribed_power_root⟩

/-- A nonempty zero-dimensional base retains rank-one fibres and nonzero tensor norms. -/
theorem rank_zero_model : RankZeroModel := by
  let h : LineMetric (E := Model 0) (V := Bundle.Trivial (Model 0) ℂ) := flatLineMetric
  let σ : HolSection (E := Model 0) (V := Bundle.Trivial (Model 0) ℂ) :=
    modelSection (fun _ => 2) contDiff_const
  have hh : IsHermitian h := flatLineMetric_hermitian
  obtain ⟨G, hG, hunit, hsystem⟩ :=
    power_system (E := Model 0) (V := Bundle.Trivial (Model 0) ℂ)
  obtain ⟨g, hg, hmul, _hassoc, _hsucc, _hunit, _hscale⟩ := hsystem h hh
  have hn (m : ℕ) (x : Model 0) :
      GlobalHermitianTensorMetric.powerInner (g m) x
        (GlobalHermitianTensorMetric.powerSection m σ x)
        (GlobalHermitianTensorMetric.powerSection m σ x) = 4 ^ m := by
    have he := ((hg m).2.2.2.1 σ).2.1 x
    change GlobalHermitianTensorMetric.powerInner _ _ _ _ = _ at he
    rw [he]
    congr 1
    change (flatLineMetric.inner x (2 : ℂ) 2) = 4
    change inner ℝ (2 : ℂ) 2 = 4
    rw [model_real_inner]
    norm_num
  refine ⟨h, σ, hh, ?_, fun _ => rfl, G, g, fun m => ⟨hG m, hg m⟩,
    hunit, hmul, hn, ⟨0, ?_⟩⟩
  · intro x v w
    exact model_real_inner v w
  · change GlobalHermitianTensorMetric.powerInner (g 1) 0
      (GlobalHermitianTensorMetric.powerSection 1 σ 0)
      (GlobalHermitianTensorMetric.powerSection 1 σ 0) = _
    simpa using hn 1 0

/-- The exact positive exponential root, with actual natural degree. -/
theorem model_exp_root_pow (m : ℕ) (hm : 0 < m) (a : ℝ) :
    Real.exp (a / (m : ℝ)) ^ m = Real.exp a := by
  rw [← Real.exp_nat_mul]
  congr 1
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp

/-- A nonconstant prescribed power weight is produced and realized on the original plane. -/
theorem prescribed_power_model : PrescribedPowerModel := by
  intro m hm
  let h : CMetric := expWeightedLineMetric (fun _ => 0) contMDiff_const
  let ψ := fun z : ℂ => (Complex.normSq z + 1) / (m : ℝ)
  have hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ :=
    (model_normSq_smooth.add contMDiff_const).div_const _
  let h' : CMetric := expWeightedLineMetric ψ hψ
  let σ : CSection := modelSection id contDiff_id
  have hh' : IsHermitian h' := expWeightedLineMetric_hermitian ψ hψ
  let G := sharedPowerGeometry (E := ℂ) (V := CLine) m
  let target := canonicalPowerMetric m h' hh'
  have hpow (z : ℂ) : Real.exp (-ψ z) ^ m = Real.exp (-(Complex.normSq z + 1)) := by
    change Real.exp (-((Complex.normSq z + 1) / (m : ℝ))) ^ m = _
    rw [← neg_div]
    exact model_exp_root_pow m hm _
  have hp (z : ℂ) (v w : Fin m → ℂ) :
      GlobalHermitianTensorMetric.powerPair target z
      (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        (Real.exp (-(Complex.normSq z + 1)) : ℂ) * ∏ i, star (v i) * w i := by
    have he := (canonicalPowerMetric_law m h' hh').1 z v w
    change GlobalHermitianTensorMetric.powerPair _ _ _ _ = _ at he
    change GlobalHermitianTensorMetric.powerPair
      (canonicalPowerMetric m h' hh') _ _ _ = _
    rw [he]
    simp only [h', model_pair, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_pow, hpow]
  have hn (z : ℂ) : GlobalHermitianTensorMetric.powerInner target z
      (GlobalHermitianTensorMetric.powerSection m σ z)
      (GlobalHermitianTensorMetric.powerSection m σ z) =
      Real.exp (-(Complex.normSq z + 1)) * Complex.normSq z ^ m := by
    have he := canonicalPowerMetric_norm m h' hh' σ z
    change GlobalHermitianTensorMetric.powerInner _ _ _ _ = _ at he
    rw [model_norm, mul_pow, hpow] at he
    exact he
  refine ⟨h, h', σ, expWeightedLineMetric_hermitian _ _, model_weighted _ _, fun _ => rfl,
    hh', model_weighted _ _, G, target, sharedPowerGeometry_atlas m,
    canonicalPowerMetric_law m h' hh', hp, ?_, hn, ?_⟩
  · intro z
    exact model_exp_root_pow m hm _
  · change GlobalHermitianTensorMetric.powerInner target 2
      (GlobalHermitianTensorMetric.powerSection m σ 2)
      (GlobalHermitianTensorMetric.powerSection m σ 2) = _
    rw [hn]
    norm_num [Complex.normSq_apply]


/-- The exponential frame has its literal real squared modulus. -/
theorem model_normSq_exp (z : ℂ) : Complex.normSq (Complex.exp z) = Real.exp (2 * z.re) := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, ← Real.exp_nat_mul]
  norm_num

/-- Negative logarithmic curvature is independent of a nowhere-zero holomorphic factor. -/
theorem model_negative_log_ddC {f : Model 1 → ℂ} {ψ : Model 1 → ℝ}
    (hf : ContDiff ℂ ∞ f) (hψ : ContDiff ℝ ∞ ψ) (z : Model 1) (hne : f z ≠ 0) :
    ddC (fun y => -Real.log (weightedNorm f ψ y)) z = ddC ψ z := by
  have he := ddC_smul (-1) (fun y => Real.log (weightedNorm f ψ y)) z
  rw [ddC_log_weightedNorm isOpen_univ hf.contDiffOn hψ.contDiffOn
    (mem_univ z) hne] at he
  have hfun : (-1 : ℝ) • (fun y => Real.log (weightedNorm f ψ y)) =
      (fun y => -Real.log (weightedNorm f ψ y)) := by
    funext y
    simp
  rw [hfun] at he
  simpa using he

section BinaryModels
/-- Native consumer tensor norm instance for the actual bundle. -/
local instance modelTensorNorm : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
  DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
/-- Native consumer tensor space instance for the actual bundle. -/
local instance modelTensorSpace : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
  DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
/-- Native consumer tensor real space instance for the actual bundle. -/
local instance modelTensorRealSpace : NormedSpace ℝ (ℂ ⊗[ℂ] ℂ) := NormedSpace.complexToReal
/-- Native consumer tensor fiber instance for the actual bundle. -/
local instance modelTensorFiber (x : ℂ) : TopologicalSpace (CLine x ⊗[ℂ] CLine x) :=
  Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ CLine CLine x
/-- Native consumer tensor total instance for the actual bundle. -/
local instance modelTensorTotal :
    TopologicalSpace (TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x => CLine x ⊗[ℂ] CLine x)) :=
  Bundle.TensorProduct.tensorTotalSpaceTop (𝕜 := ℂ) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := CLine) (E₂ := CLine)
/-- Native consumer tensor fiber bundle instance for the actual bundle. -/
local instance modelTensorFiberBundle :
    FiberBundle (ℂ ⊗[ℂ] ℂ) (fun x => CLine x ⊗[ℂ] CLine x) :=
  Bundle.TensorProduct.fiberBundle (𝕜 := ℂ) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := CLine) (E₂ := CLine)
/-- Native consumer tensor bundle instance for the actual bundle. -/
local instance modelTensorBundle :
    VectorBundle ℂ (ℂ ⊗[ℂ] ℂ) (fun x => CLine x ⊗[ℂ] CLine x) :=
  Bundle.TensorProduct.vectorBundle (𝕜 := ℂ) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := CLine) (E₂ := CLine)
/-- Native consumer tensor real bundle instance for the actual bundle. -/
local instance modelTensorRealBundle :
    VectorBundle ℝ (ℂ ⊗[ℂ] ℂ) (fun x => CLine x ⊗[ℂ] CLine x) :=
  binaryRealBundle (V := CLine) (W := CLine)

/-- A produced binary metric on the flat unit/zero sections, including nonempty base. -/
theorem unit_zero_binary_model : UnitZeroBinaryModel := by
  let h : CMetric := expWeightedLineMetric (fun _ => 0) contMDiff_const
  let one : CSection := modelSection (fun _ => 1) contDiff_const
  let zero : CSection := modelSection (fun _ => 0) contDiff_const
  have hh : IsHermitian h := expWeightedLineMetric_hermitian _ _
  let g := canonicalBinaryMetric h hh h hh
  have hn (z v w : ℂ) : g.inner z (v ⊗ₜ[ℂ] w) (v ⊗ₜ[ℂ] w) =
      Complex.normSq v * Complex.normSq w := by
    rw [canonicalBinaryMetric_norm]
    simp only [h, expWeightedLineMetric_inner, neg_zero, Real.exp_zero, one_mul]
    rw [← model_real_inner v v, ← model_real_inner w w,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  refine ⟨h, h, one, zero, hh, hh, model_weighted _ _, model_weighted _ _,
    fun _ => ⟨rfl, rfl⟩, modelTensorRealBundle, g,
    canonicalBinaryMetric_tmul h hh h hh, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro z
    change (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) = _ ∧ _ ∧ _
    refine ⟨rfl, ?_, ?_⟩
    · change g.inner z ((1 : ℂ) ⊗ₜ[ℂ] 1) (1 ⊗ₜ[ℂ] 1) = _
      simpa using hn z 1 1
    · change 1 - Real.log (g.inner z ((1 : ℂ) ⊗ₜ[ℂ] 1) (1 ⊗ₜ[ℂ] 1)) = _
      rw [hn]
      simp
  · intro z
    change (0 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) = 0 ∧ _
    constructor
    · simp
    · change g.inner z ((0 : ℂ) ⊗ₜ[ℂ] 1) (0 ⊗ₜ[ℂ] 1) = _
      rw [hn]
      simp
  · ext z
    change (0 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) = 0 ↔ True
    simp

/-- The non-diagonal signs, genuine divisor and frame curvature share one produced metric. -/
theorem nonconstant_binary_model : NonconstantBinaryModel := by
  let ψ : ℂ → ℝ := Complex.normSq
  let χ : ℂ → ℝ := fun z => 2 * Complex.normSq z + 1
  have hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ := model_normSq_smooth
  have hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ :=
    (contMDiff_const.mul model_normSq_smooth).add contMDiff_const
  let h := expWeightedLineMetric ψ hψ
  let k := expWeightedLineMetric χ hχ
  have hh : IsHermitian h := expWeightedLineMetric_hermitian _ _
  have hk : IsHermitian k := expWeightedLineMetric_hermitian _ _
  let σ : CSection := modelSection id contDiff_id
  let τ : CSection := modelSection (fun z => z - 1) (contDiff_id.sub contDiff_const)
  let one : CSection := modelSection (fun _ => 1) contDiff_const
  let e' : CSection := modelSection Complex.exp Complex.contDiff_exp
  let g := canonicalBinaryMetric h hh k hk
  have hn (z v w : ℂ) : g.inner z (v ⊗ₜ[ℂ] w) (v ⊗ₜ[ℂ] w) =
      Real.exp (-3 * Complex.normSq z - 1) * Complex.normSq v * Complex.normSq w := by
    rw [canonicalBinaryMetric_norm]
    simp only [h, k, expWeightedLineMetric_inner]
    rw [← model_real_inner v v, ← model_real_inner w w,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have he : -ψ z + -χ z = -3 * Complex.normSq z - 1 := by
      dsimp [ψ, χ]
      ring
    rw [mul_mul_mul_comm, ← Real.exp_add, he]
    ring
  have hn2 : g.inner 2 ((2 : ℂ) ⊗ₜ[ℂ] (2 - 1)) (2 ⊗ₜ[ℂ] (2 - 1)) =
      4 * Real.exp (-13) := by
    rw [hn]
    norm_num [Complex.normSq_apply, mul_comm]
  have hf (z : ℂ) : g.inner z (Complex.exp z ⊗ₜ[ℂ] (1 : ℂ))
      (Complex.exp z ⊗ₜ[ℂ] (1 : ℂ)) =
      Real.exp (-3 * Complex.normSq z - 1 + 2 * z.re) := by
    rw [hn, model_normSq_exp]
    simp only [Complex.normSq_one, mul_one, ← Real.exp_add]
  have hu (z : ℂ) : g.inner z ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (1 ⊗ₜ[ℂ] 1) =
      Real.exp (-3 * Complex.normSq z - 1) := by
    rw [hn]
    simp
  refine ⟨h, k, σ, τ, one, one, e', hh, hk, model_weighted _ _, model_weighted _ _,
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, modelTensorRealBundle, g,
    canonicalBinaryMetric_tmul h hh k hk, ?_, ?_, ?_⟩
  · rw [canonicalBinaryMetric_tmul]
    norm_num [h, k, expWeightedLineMetric_inner, ψ, χ, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, smul_eq_mul]
  · rw [canonicalBinaryMetric_tmul]
    norm_num [h, k, expWeightedLineMetric_inner, ψ, χ, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, smul_eq_mul]
  · dsimp only
    refine ⟨fun z => hn z z (z - 1), ?_, hn2,
      by
        change 0 < g.inner 2 ((2 : ℂ) ⊗ₜ[ℂ] (2 - 1)) (2 ⊗ₜ[ℂ] (2 - 1))
        rw [hn2]
        exact mul_pos (by norm_num) (Real.exp_pos (-13)),
      ?_, ?_, ?_⟩
    · ext z
      change z ⊗ₜ[ℂ] (z - 1) = 0 ↔ _
      rw [binary_zero_iff (V := CLine) (W := CLine) z]
      simp [sub_eq_zero]
    · change 1 - Real.log (g.inner 2 ((2 : ℂ) ⊗ₜ[ℂ] (2 - 1))
        (2 ⊗ₜ[ℂ] (2 - 1))) = _
      rw [hn2, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp]
      ring
    · intro z
      change -Real.log (g.inner z (Complex.exp z ⊗ₜ[ℂ] (1 : ℂ))
        (Complex.exp z ⊗ₜ[ℂ] (1 : ℂ))) =
        -Real.log (g.inner z ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (1 ⊗ₜ[ℂ] 1)) - _
      rw [hf, hu, Real.log_exp, Real.log_exp]
      ring
    · intro z
      let Ψ : Model 1 → ℝ := fun y => 3 * Complex.normSq (y 0) + 1
      have hΨ : ContDiff ℝ ∞ Ψ := by
        dsimp [Ψ]
        have hv : ContDiff ℝ ∞ (fun y : Model 1 => y 0) :=
          (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 1 => ℂ) 0).contDiff
        have hq := hv.norm_sq ℂ
        have hq' : ContDiff ℝ ∞ (fun y : Model 1 => Complex.normSq (y 0)) := by
          convert hq using 1
          ext y
          exact Complex.normSq_eq_norm_sq (y 0)
        exact (contDiff_const.mul hq').add contDiff_const
      have hleft (y : Model 1) :
          g.inner (y 0) (Complex.exp (y 0) ⊗ₜ[ℂ] (1 : ℂ))
            (Complex.exp (y 0) ⊗ₜ[ℂ] (1 : ℂ)) =
            weightedNorm (fun y : Model 1 => Complex.exp (y 0)) Ψ y := by
        rw [hn]
        simp only [weightedNorm, Complex.normSq_one, mul_one, Ψ]
        congr 1
        ring_nf
      have hright (y : Model 1) :
          g.inner (y 0) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (1 ⊗ₜ[ℂ] 1) =
            weightedNorm (fun _ : Model 1 => 1) Ψ y := by
        rw [hu]
        simp only [weightedNorm, Complex.normSq_one, Ψ]
        ring_nf
      change ddC (fun y => -Real.log (g.inner (y 0)
        (Complex.exp (y 0) ⊗ₜ[ℂ] (1 : ℂ)) (Complex.exp (y 0) ⊗ₜ[ℂ] (1 : ℂ)))) z =
        ddC (fun y => -Real.log (g.inner (y 0) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))
          (1 ⊗ₜ[ℂ] 1))) z
      simp_rw [hleft, hright]
      have hv : ContDiff ℂ ∞ (fun y : Model 1 => y 0) :=
        (PiLp.proj (𝕜 := ℂ) (p := 2) (β := fun _ : Fin 1 => ℂ) 0).contDiff
      exact (model_negative_log_ddC (Complex.contDiff_exp.comp hv) hΨ z
        (Complex.exp_ne_zero _)).trans
          (model_negative_log_ddC contDiff_const hΨ z one_ne_zero).symm

end BinaryModels


/-- The original trivial line has the identity coordinate in every preferred chart. -/
theorem model_line_coordinate (y x : ℂ) :
    extendedLineCoordinate (trivializationAt ℂ CLine y) x = LinearEquiv.refl ℂ ℂ := by
  rw [extendedLineCoordinate_of_mem _ (show x ∈ (trivializationAt ℂ CLine y).baseSet from
    Set.mem_univ x)]
  apply LinearEquiv.ext
  intro v
  rw [Trivialization.linearEquivAt_apply]
  rfl

section ResolutionGeometry
variable (m : ℕ)
/-- Native resolution model power fiber instance for the actual bundle. -/
local instance resolutionPowerFiber (x : ℂ) :
    TopologicalSpace (PowerFiber (V := CLine) m x) :=
  (sharedPowerGeometry (E := ℂ) (V := CLine) m).fiberTop x
/-- Native resolution model power total instance for the actual bundle. -/
local instance resolutionPowerTotal :
    TopologicalSpace (TotalSpace ℂ (PowerFiber (V := CLine) m)) :=
  (sharedPowerGeometry (E := ℂ) (V := CLine) m).totalTop
/-- Native resolution model power add instance for the actual bundle. -/
local instance resolutionPowerAdd (x : ℂ) :
    IsTopologicalAddGroup (PowerFiber (V := CLine) m x) :=
  (sharedPowerGeometry (E := ℂ) (V := CLine) m).addTop x
/-- Native resolution model power s mul instance for the actual bundle. -/
local instance resolutionPowerSMul (x : ℂ) :
    ContinuousSMul ℂ (PowerFiber (V := CLine) m x) :=
  (sharedPowerGeometry (E := ℂ) (V := CLine) m).complexScalar x
/-- Native resolution model power real s mul instance for the actual bundle. -/
local instance resolutionPowerRealSMul (x : ℂ) :
    ContinuousConstSMul ℝ (PowerFiber (V := CLine) m x) :=
  (sharedPowerGeometry (E := ℂ) (V := CLine) m).realScalar x
/-- Native resolution model power t2 instance for the actual bundle. -/
local instance resolutionPowerT2 (x : ℂ) :
    T2Space (PowerFiber (V := CLine) m x) :=
  (sharedPowerGeometry (E := ℂ) (V := CLine) m).t2 x
/-- Native resolution model power bundle instance for the actual bundle. -/
local instance resolutionPowerBundle : FiberBundle ℂ (PowerFiber (V := CLine) m) :=
  (sharedPowerGeometry (E := ℂ) (V := CLine) m).fiberBundle
/-- Native resolution model power complex instance for the actual bundle. -/
local instance resolutionPowerComplex : VectorBundle ℂ ℂ (PowerFiber (V := CLine) m) :=
  (sharedPowerGeometry (E := ℂ) (V := CLine) m).complexBundle
/-- Native resolution model power real instance for the actual bundle. -/
local instance resolutionPowerReal : VectorBundle ℝ ℂ (PowerFiber (V := CLine) m) :=
  (sharedPowerGeometry (E := ℂ) (V := CLine) m).realBundle
/-- Native resolution model power smooth instance for the actual bundle. -/
local instance resolutionPowerSmooth :
    ContMDiffVectorBundle ∞ ℂ (PowerFiber (V := CLine) m) 𝓘(ℂ, ℂ) :=
  (sharedPowerGeometry (E := ℂ) (V := CLine) m).complexSmooth

/-- A power of the globally trivial line has one constant actual atlas coordinate. -/
theorem model_power_coordinate (y x : ℂ) :
    extendedLineCoordinate (trivializationAt ℂ (PowerFiber (V := CLine) m) y) x =
      coordinate m (LinearEquiv.refl ℂ ℂ) := by
  rw [extendedLineCoordinate_of_mem _
    (show x ∈ (trivializationAt ℂ (PowerFiber (V := CLine) m) y).baseSet from Set.mem_univ x)]
  apply LinearEquiv.ext
  intro a
  change coordinate m (extendedLineCoordinate (trivializationAt ℂ CLine y) x) a = _
  rw [model_line_coordinate]

attribute [local instance] modelTensorNorm modelTensorSpace modelTensorRealSpace
/-- Native resolution model tensor fiber instance for the actual bundle. -/
local instance resolutionTensorFiber (x : ℂ) :
    TopologicalSpace (PowerFiber (V := CLine) m x ⊗[ℂ] CLine x) :=
  Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ (PowerFiber (V := CLine) m) CLine x
/-- Native resolution model tensor total instance for the actual bundle. -/
local instance resolutionTensorTotal : TopologicalSpace (TotalSpace (ℂ ⊗[ℂ] ℂ)
    (fun x => PowerFiber (V := CLine) m x ⊗[ℂ] CLine x)) :=
  Bundle.TensorProduct.tensorTotalSpaceTop (𝕜 := ℂ) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := CLine) m) (E₂ := CLine)
/-- Native resolution model tensor bundle instance for the actual bundle. -/
local instance resolutionTensorBundle :
    FiberBundle (ℂ ⊗[ℂ] ℂ) (fun x => PowerFiber (V := CLine) m x ⊗[ℂ] CLine x) :=
  Bundle.TensorProduct.fiberBundle (𝕜 := ℂ) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := CLine) m) (E₂ := CLine)
/-- Native resolution model tensor complex instance for the actual bundle. -/
local instance resolutionTensorComplex :
    VectorBundle ℂ (ℂ ⊗[ℂ] ℂ) (fun x => PowerFiber (V := CLine) m x ⊗[ℂ] CLine x) :=
  Bundle.TensorProduct.vectorBundle (𝕜 := ℂ) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := CLine) m) (E₂ := CLine)

/-- The actual fibre equivalence on the resolution-type tensor line. -/
def resolutionCoordinate (x : ℂ) :
    (PowerFiber (V := CLine) m x ⊗[ℂ] CLine x) ≃L[ℂ] ℂ :=
  binaryCoordinateContinuous (V := PowerFiber (V := CLine) m) (W := CLine)
    x (coordinate m (LinearEquiv.refl ℂ ℂ)) (LinearEquiv.refl ℂ ℂ)

/-- This coordinate is the original tensor bundle chart, rather than a surrogate topology. -/
theorem resolutionCoordinate_chart (y x : ℂ)
    (a : PowerFiber (V := CLine) m x ⊗[ℂ] CLine x) :
    resolutionCoordinate m x a = binaryModelCoordinate
      ((trivializationAt (ℂ ⊗[ℂ] ℂ)
        (fun z => PowerFiber (V := CLine) m z ⊗[ℂ] CLine z) y)
        (TotalSpace.mk' (ℂ ⊗[ℂ] ℂ) x a)).2 := by
  have he := binary_trivialization_coordinate
    (V := PowerFiber (V := CLine) m) (W := CLine) y x
    (show x ∈ (trivializationAt ℂ (PowerFiber (V := CLine) m) y).baseSet ∩
      (trivializationAt ℂ CLine y).baseSet from ⟨Set.mem_univ x, Set.mem_univ x⟩) a
  rw [model_power_coordinate, model_line_coordinate] at he
  exact he

/-- Nonconstant multiplication is an actual continuous complex line equivalence. -/
def modelExpEquiv (z : ℂ) : ℂ ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ)
    (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z))

/-- The nonconstant resolution isomorphism on the original total spaces. -/
def resolutionIso (z : ℂ) :
    (PowerFiber (V := CLine) m z ⊗[ℂ] CLine z) ≃L[ℂ] CLine z :=
  (resolutionCoordinate m z).trans (modelExpEquiv z)

/-- The isomorphism has the exact exp(z) coefficient on original pure vectors. -/
theorem resolutionIso_pure (z : ℂ) (v : Fin m → ℂ) (w : ℂ) :
    resolutionIso m z (PiTensorProduct.tprod ℂ v ⊗ₜ[ℂ] w) =
      Complex.exp z * (∏ i, v i) * w := by
  change Complex.exp z * (coordinate m (LinearEquiv.refl ℂ ℂ)
    (PiTensorProduct.tprod ℂ v) * w) = _
  rw [coordinate_tprod]
  simp only [LinearEquiv.refl_apply]
  ring

/-- Forward smoothness is derived in the actual tensor chart. -/
theorem resolutionIso_smooth :
    ContMDiff ((𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ))
      ((𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace (ℂ ⊗[ℂ] ℂ)
        (fun z => PowerFiber (V := CLine) m z ⊗[ℂ] CLine z) =>
          TotalSpace.mk' ℂ p.proj (resolutionIso m p.proj p.2)) := by
  intro p
  have hi := contMDiffAt_totalSpace.mp
    (show ContMDiffAt ((𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ))
      ((𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ)) ∞ (id : TotalSpace (ℂ ⊗[ℂ] ℂ)
        (fun z => PowerFiber (V := CLine) m z ⊗[ℂ] CLine z) → _) p from contMDiffAt_id)
  rw [contMDiffAt_totalSpace]
  refine ⟨hi.1, ?_⟩
  have hc := binaryModelCoordinate.toContinuousLinearMap.contMDiff.contMDiffAt.comp p hi.2
  have hs := (Complex.contDiff_exp.contMDiff.contMDiffAt.comp p hi.1).mul hc
  refine hs.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  intro q
  change Complex.exp q.proj * resolutionCoordinate m q.proj q.2 = _
  rw [resolutionCoordinate_chart m p.proj]
  rfl

/-- Inverse smoothness is proved from the inverse chart and the nonzero exponential. -/
theorem resolutionIso_inverse_smooth :
    ContMDiff ((𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ))
      ((𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ)) ∞
      (fun p : TotalSpace ℂ CLine =>
        TotalSpace.mk' (E := fun z => PowerFiber (V := CLine) m z ⊗[ℂ] CLine z)
          (ℂ ⊗[ℂ] ℂ) p.proj ((resolutionIso m p.proj).symm p.2)) := by
  intro p
  have hi := contMDiffAt_totalSpace.mp
    (show ContMDiffAt ((𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ))
      ((𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) ∞ (id : TotalSpace ℂ CLine → _) p from contMDiffAt_id)
  rw [contMDiffAt_totalSpace]
  refine ⟨hi.1, ?_⟩
  have hs := (Complex.contDiff_exp.contMDiff.contMDiffAt.comp p hi.1.neg).mul hi.2
  refine (binaryModelCoordinate.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp p hs)
    |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall ?_)
  intro q
  apply binaryModelCoordinate.injective
  rw [← resolutionCoordinate_chart]
  change resolutionCoordinate m q.proj ((resolutionCoordinate m q.proj).symm
    ((Complex.exp q.proj)⁻¹ * q.2)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (Complex.exp q.proj)⁻¹ * q.2 =
    binaryModelCoordinate (binaryModelCoordinate.symm (Complex.exp (-q.proj) * q.2))
  rw [ContinuousLinearEquiv.apply_symm_apply, Complex.exp_neg]

end ResolutionGeometry


/-- The original resolution-type model produces its metrics, divisor, logarithm and smooth map. -/
theorem resolution_factor_model : ResolutionFactorModel := by
  intro m hm
  let ψ : ℂ → ℝ := fun z => (3 * Complex.normSq z + 2 - 2 * z.re) / (m : ℝ)
  let χ : ℂ → ℝ := fun z => 2 * Complex.normSq z + 1
  let ξ : ℂ → ℝ := fun z => 5 * Complex.normSq z + 3
  have hre : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z : ℂ => z.re) :=
    Complex.reCLM.contMDiff
  have hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ :=
    (((contMDiff_const.mul model_normSq_smooth).add contMDiff_const).sub
      (contMDiff_const.mul hre)).div_const _
  have hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ :=
    (contMDiff_const.mul model_normSq_smooth).add contMDiff_const
  have hξ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ξ :=
    (contMDiff_const.mul model_normSq_smooth).add contMDiff_const
  let h' : CMetric := expWeightedLineMetric ψ hψ
  let k : CMetric := expWeightedLineMetric χ hχ
  let target : CMetric := expWeightedLineMetric ξ hξ
  have hh' : IsHermitian h' := expWeightedLineMetric_hermitian _ _
  have hk : IsHermitian k := expWeightedLineMetric_hermitian _ _
  have ht : IsHermitian target := expWeightedLineMetric_hermitian _ _
  let σ : CSection := modelSection id contDiff_id
  let τ : CSection := modelSection (fun z => z - 1) (contDiff_id.sub contDiff_const)
  let s : CSection := modelSection (fun z => Complex.exp z * z ^ m * (z - 1))
    ((Complex.contDiff_exp.mul (contDiff_id.pow m)).mul (contDiff_id.sub contDiff_const))
  have hpow (z : ℂ) : Real.exp (-ψ z) ^ m =
      Real.exp (-(3 * Complex.normSq z + 2 - 2 * z.re)) := by
    change Real.exp (-((3 * Complex.normSq z + 2 - 2 * z.re) / (m : ℝ))) ^ m = _
    rw [← neg_div]
    exact model_exp_root_pow m hm _
  have hc (z : ℂ) : Real.exp (-ξ z) * Real.exp (2 * z.re) =
      Real.exp (-ψ z) ^ m * Real.exp (-χ z) := by
    rw [hpow, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [ξ, χ]
    ring
  have hs (z : ℂ) : normSquare target s z =
      Real.exp (-ξ z + 2 * z.re) * Complex.normSq z ^ m * Complex.normSq (z - 1) := by
    rw [model_norm]
    change Real.exp (-ξ z) * Complex.normSq (Complex.exp z * z ^ m * (z - 1)) = _
    simp only [map_mul, map_pow, model_normSq_exp]
    rw [Real.exp_add]
    ring
  have hn (z : ℂ) : normSquare target s z =
      normSquare h' σ z ^ m * normSquare k τ z := by
    rw [hs, model_norm, model_norm]
    change Real.exp (-ξ z + 2 * z.re) * Complex.normSq z ^ m * Complex.normSq (z - 1) =
      (Real.exp (-ψ z) * Complex.normSq z) ^ m *
        (Real.exp (-χ z) * Complex.normSq (z - 1))
    rw [Real.exp_add, hc, mul_pow]
    ring
  have hn2 : normSquare target s 2 = Real.exp (-19) * 4 ^ m := by
    rw [hs]
    norm_num [ξ, Complex.normSq_apply]
  refine ⟨h', k, target, σ, τ, s, hh', hk, ht, model_weighted _ _, model_weighted _ _,
    model_weighted _ _, fun _ => ⟨rfl, rfl, rfl⟩, hn, ?_, ?_, hn2, ?_,
    sharedPowerGeometry (E := ℂ) (V := CLine) m, sharedPowerGeometry_atlas m, ?_⟩
  · ext z
    change Complex.exp z * z ^ m * (z - 1) = 0 ↔ _
    simp [Complex.exp_ne_zero, Nat.ne_of_gt hm, sub_eq_zero]
  · intro z hz hz1
    have hp : normSquare h' σ z ≠ 0 := (h'.pos z _ hz).ne'
    have hq : normSquare k τ z ≠ 0 := (k.pos z _ (sub_ne_zero.mpr hz1)).ne'
    change 1 - Real.log (normSquare target s z) =
      (m : ℝ) * (1 - Real.log (normSquare h' σ z)) +
        (1 - Real.log (normSquare k τ z)) - (m : ℝ)
    rw [hn, Real.log_mul (pow_ne_zero m hp) hq, Real.log_pow]
    ring
  · rw [hn2]
    exact mul_pos (Real.exp_pos _) (pow_pos (by norm_num) m)
  · refine ⟨resolutionIso m, resolutionIso_pure m, resolutionIso_smooth m,
      resolutionIso_inverse_smooth m, ?_, ?_⟩
    · intro z
      change Complex.exp z * z ^ m * (z - 1) =
        resolutionIso m z (PiTensorProduct.tprod ℂ (fun _ : Fin m => z) ⊗ₜ[ℂ] (z - 1))
      rw [resolutionIso_pure]
      simp
    · intro z v v' w w'
      change GlobalHermitianTensorMetric.complexPair (target.inner z)
        (resolutionIso m z (PiTensorProduct.tprod ℂ v ⊗ₜ[ℂ] w))
        (resolutionIso m z (PiTensorProduct.tprod ℂ v' ⊗ₜ[ℂ] w')) =
        (∏ i, GlobalHermitianTensorMetric.complexPair (h'.inner z) (v i) (v' i)) *
          GlobalHermitianTensorMetric.complexPair (k.inner z) w w'
      rw [resolutionIso_pure, resolutionIso_pure, model_pair, model_pair]
      simp only [h', model_pair, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      have hexp : star (Complex.exp z) * Complex.exp z = (Real.exp (2 * z.re) : ℂ) := by
        change (starRingEnd ℂ) (Complex.exp z) * Complex.exp z = _
        rw [← Complex.normSq_eq_conj_mul_self, model_normSq_exp]
      have hcc : (Real.exp (-ξ z) : ℂ) * Real.exp (2 * z.re) =
          (Real.exp (-ψ z) : ℂ) ^ m * Real.exp (-χ z) := by
        exact_mod_cast hc z
      simp only [star_mul, star_prod]
      calc
        _ = ((Real.exp (-ξ z) : ℂ) * (star (Complex.exp z) * Complex.exp z)) *
            ((∏ i, star (v i)) * (∏ i, v' i)) * (star w * w') := by ring
        _ = _ := by rw [hexp, hcc]; ring

/-- Every original conclusion and every genuine model holds in one independent-universe family. -/
theorem complete_family : CompleteFamily.{uE, uM, uV, uW, uA} :=
  ⟨TensorOriginalProof.original_geometric_family, nonconstant_binary_model,
    unit_zero_binary_model, nonconstant_power_model, prescribed_power_model,
    resolution_factor_model, rank_zero_model, empty_base_model⟩

end GlobalHermitianTensorMetricOriginal
