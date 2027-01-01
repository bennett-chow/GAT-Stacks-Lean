/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianTensorMetric

/-! The complete original geometric tensor-metric construction in independent universes. -/
noncomputable section
open Bundle Set Manifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity

namespace GlobalHermitianTensorMetricOriginal
universe uE uM uV uW uA

/-- Mathlib convention: conjugate-linear first argument, linear second argument. -/
def complexPair {V : Type uV} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] [Module ℂ V] (b : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) : ℂ :=
  ⟨b v w, b (Complex.I • v) w⟩

section OriginalBundles
variable {E : Type uE} [NormedAddCommGroup E]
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
  {W : M → Type uW} [TopologicalSpace (TotalSpace ℂ W)]
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)]
  [FiberBundle ℂ W] [VectorBundle ℂ ℂ W] [VectorBundle ℝ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)]

/-- Native topology is fixed FIRST; the real bundle and positive smooth metric are outputs.
All topology/instance obligations in this source expression remain unelaborated. -/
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
    (∀ x (v v' : V x) (w w' : W x),
      g.inner x (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
        h.inner x v v' * k.inner x w w' -
          h.inner x (Complex.I • v) v' * k.inner x (Complex.I • w) w') ∧
    (∀ x (a b : V x ⊗[ℂ] W x),
      g.inner x (Complex.I • a) (Complex.I • b) = g.inner x a b) ∧
    (∀ g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞
        (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x),
      (∀ x (v v' : V x) (w w' : W x),
        g'.inner x (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
          h.inner x v v' * k.inner x w w' -
            h.inner x (Complex.I • v) v' * k.inner x (Complex.I • w) w') → g' = g) ∧
    (∀ (σ : HolSection (E := E) (V := V)) (τ : HolSection (E := E) (V := W)),
      let s := ContMDiffSection.tensorProduct 𝓘(ℂ, E) ∞ σ τ
      (∀ x, s x = σ x ⊗ₜ[ℂ] τ x) ∧
      (∀ x, g.inner x (s x) (s x) = normSquare h σ x * normSquare k τ x) ∧
      ({x | s x = 0} = {x | σ x = 0} ∪ {x | τ x = 0}) ∧
      (∀ x, σ x ≠ 0 → τ x ≠ 0 →
        1 - Real.log (g.inner x (s x) (s x)) =
          (1 - Real.log (normSquare h σ x)) +
            (1 - Real.log (normSquare k τ x)) - 1)) ∧
    (∀ (e : HolSection (E := E) (V := V)) (f : HolSection (E := E) (V := W)),
      let s := ContMDiffSection.tensorProduct 𝓘(ℂ, E) ∞ e f
      (∀ x, e x ≠ 0 → f x ≠ 0 →
        -Real.log (g.inner x (s x) (s x)) = frameWeight h e x + frameWeight k f x) ∧
      (∀ (n : ℕ) (U : Set (Model n)), IsOpen U →
        ∀ a : Model n → M,
        ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, E) ∞ a U →
        (∀ z ∈ U, e (a z) ≠ 0 ∧ f (a z) ≠ 0) →
        ∀ z ∈ U,
          ddC (fun y => -Real.log (g.inner (a y) (s (a y)) (s (a y)))) z =
            ddC (fun y => frameWeight h e (a y)) z +
              ddC (fun y => frameWeight k f (a y)) z))


/-- The logarithm of the same actual norm function; zero points are excluded in its laws. -/
def sectionLog {X : Type*} (q : X → ℝ) (x : X) : ℝ := 1 - Real.log (q x)

/-- Smooth scaling on the ORIGINAL bundle; the metric and all native fields are produced. -/
def SmoothScaleContract : Prop :=
  ∀ (h : LineMetric (E := E) (V := V)), IsHermitian h →
  ∀ (c : M → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c → (∀ x, 0 < c x) →
  ∃ h' : LineMetric (E := E) (V := V), IsHermitian h' ∧
    (∀ x v w, h'.inner x v w = c x * h.inner x v w) ∧
    (∀ (σ : HolSection (E := E) (V := V)) x,
      normSquare h' σ x = c x * normSquare h σ x) ∧
    (∀ (σ : HolSection (E := E) (V := V)) x, σ x ≠ 0 →
      sectionLog (normSquare h' σ) x = sectionLog (normSquare h σ) x - Real.log (c x)) ∧
    (∀ (e : HolSection (E := E) (V := V)) (n : ℕ) (U : Set (Model n)),
      IsOpen U → ∀ a : Model n → M,
      ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, E) ∞ a U →
      (∀ z ∈ U, e (a z) ≠ 0) → ∀ z ∈ U,
      ddC (fun y => frameWeight h' e (a y)) z =
        ddC (fun y => frameWeight h e (a y)) z - ddC (fun y => Real.log (c (a y))) z)

/-- The transition-invariant ratio is produced from the two actual metrics. -/
def RatioContract : Prop :=
  ∀ (h k : LineMetric (E := E) (V := V)), IsHermitian h → IsHermitian k →
  ∃ r : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r ∧ (∀ x, 0 < r x) ∧
    (∀ x v w, k.inner x v w = r x * h.inner x v w) ∧
    (∀ x (v : V x), v ≠ 0 → r x = k.inner x v v / h.inner x v v) ∧
    (∀ r' : M → ℝ, (∀ x v w, k.inner x v w = r' x * h.inner x v w) → r' = r)

/-- This is the native algebraic power, including its universe-preserving degree zero. -/
abbrev PowerFiber (m : ℕ) (x : M) := TensorPower ℂ m (V x)

/-- The literal pointwise pure tensor power of the given section. -/
def powerSection (m : ℕ) (σ : ∀ x, V x) (x : M) : PowerFiber (V := V) m x :=
  PiTensorProduct.tprod ℂ (fun _ : Fin m => σ x)

/-- The actual algebraic tensor-power multiplication map. -/
def powerMul {l m : ℕ} {x : M} (a : PowerFiber (V := V) l x)
    (b : PowerFiber (V := V) m x) : PowerFiber (V := V) (l + m) x :=
  TensorPower.mulEquiv (R := ℂ) (M := V x) (a ⊗ₜ[ℂ] b)

/-- Shared native output type; original/native contracts use the very same structure. -/
abbrev PowerGeometry (m : ℕ) := GlobalHermitianTensorPower.PowerGeometry (E := E) (V := V) m

/-- The metric type is the existing native smooth positive real bilinear metric. -/
def PowerMetric {m : ℕ} (G : PowerGeometry (E := E) (V := V) m) : Type _ :=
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
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ ℂ (PowerFiber (V := V) m)

/-- The real inner product of the produced native power metric. -/
def powerInner {m : ℕ} {G : PowerGeometry (E := E) (V := V) m}
    (g : PowerMetric G) (x : M) (a b : PowerFiber (V := V) m x) : ℝ :=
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
  g.inner x a b

/-- The Hermitian pairing determined by the produced real power metric. -/
def powerPair {m : ℕ} {G : PowerGeometry (E := E) (V := V) m}
    (g : PowerMetric G) (x : M) (a b : PowerFiber (V := V) m x) : ℂ :=
  ⟨powerInner g x a b, powerInner g x (Complex.I • a) b⟩

/-- Smoothness of the actual power section in the produced total-space geometry. -/
def PowerSectionSmooth {m : ℕ} (G : PowerGeometry (E := E) (V := V) m)
    (s : ∀ x, PowerFiber (V := V) m x) : Prop :=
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
  ContMDiff 𝓘(ℂ, E) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
    (fun x => TotalSpace.mk' ℂ x (s x))

/-- Literal original chart coordinates determine the produced tensor-power atlas. -/
def PowerAtlasLaw {m : ℕ} (G : PowerGeometry (E := E) (V := V) m) : Prop :=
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
  (∀ y : M, (trivializationAt ℂ (PowerFiber (V := V) m) y).baseSet =
      (trivializationAt ℂ V y).baseSet) ∧
  (∀ y x, x ∈ (trivializationAt ℂ V y).baseSet → ∀ v : Fin m → V x,
    (trivializationAt ℂ (PowerFiber (V := V) m) y
      (TotalSpace.mk' ℂ x (PiTensorProduct.tprod ℂ v))).2 =
      ∏ i, (trivializationAt ℂ V y (TotalSpace.mk' ℂ x (v i))).2)

/-- The complete metric, uniqueness, section, zero-set, logarithm and curvature laws. -/
def PowerMetricLaw {m : ℕ} (G : PowerGeometry (E := E) (V := V) m)
    (h : LineMetric (E := E) (V := V)) (g : PowerMetric G) : Prop :=
  (∀ x (v w : Fin m → V x),
    powerPair g x (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
      ∏ i, complexPair (h.inner x) (v i) (w i)) ∧
  (∀ x (a b : PowerFiber (V := V) m x),
    powerInner g x (Complex.I • a) (Complex.I • b) = powerInner g x a b) ∧
  (∀ g' : PowerMetric G,
    (∀ x a b, powerInner g' x (Complex.I • a) (Complex.I • b) = powerInner g' x a b) →
    (∀ x (v w : Fin m → V x),
      powerPair g' x (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        ∏ i, complexPair (h.inner x) (v i) (w i)) → g' = g) ∧
  (∀ σ : HolSection (E := E) (V := V),
    PowerSectionSmooth G (powerSection m σ) ∧
    (∀ x, powerInner g x (powerSection m σ x) (powerSection m σ x) =
      normSquare h σ x ^ m) ∧
    ({x | powerSection m σ x = 0} = if m = 0 then ∅ else {x | σ x = 0}) ∧
    (∀ x, σ x ≠ 0 →
      1 - Real.log (powerInner g x (powerSection m σ x) (powerSection m σ x)) =
        (m : ℝ) * sectionLog (normSquare h σ) x - ((m : ℝ) - 1))) ∧
  (∀ (e : HolSection (E := E) (V := V)) (n : ℕ) (U : Set (Model n)),
    IsOpen U → ∀ a : Model n → M,
    ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, E) ∞ a U →
    (∀ z ∈ U, e (a z) ≠ 0) → ∀ z ∈ U,
    ddC (fun y => -Real.log (powerInner g (a y)
      (powerSection m e (a y)) (powerSection m e (a y)))) z =
      (m : ℝ) • ddC (fun y => frameWeight h e (a y)) z)

/-- Degree zero and one are the actual native algebraic equivalences, upgraded
continuously and smoothly on the original total spaces, not replaced carriers. -/
def UnitFirstLaw (G : ∀ m, PowerGeometry (E := E) (V := V) m) : Prop :=
  letI (x : M) := (G 0).fiberTop x
  letI := (G 0).totalTop
  letI (x : M) := (G 0).addTop x
  letI (x : M) := (G 0).complexScalar x
  letI (x : M) := (G 0).realScalar x
  letI (x : M) := (G 0).t2 x
  letI := (G 0).fiberBundle
  letI := (G 0).complexBundle
  letI := (G 0).realBundle
  letI := (G 0).complexSmooth
  letI := (G 0).realSmooth
  letI (x : M) := (G 1).fiberTop x
  letI := (G 1).totalTop
  letI (x : M) := (G 1).addTop x
  letI (x : M) := (G 1).complexScalar x
  letI (x : M) := (G 1).realScalar x
  letI (x : M) := (G 1).t2 x
  letI := (G 1).fiberBundle
  letI := (G 1).complexBundle
  letI := (G 1).realBundle
  letI := (G 1).complexSmooth
  letI := (G 1).realSmooth
  (∃ e : ∀ x, PowerFiber (V := V) 0 x ≃L[ℂ] ℂ,
    (∀ x, (e x).toLinearEquiv =
      PiTensorProduct.isEmptyEquiv (R := ℂ) (s := fun _ : Fin 0 => V x) (Fin 0)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace ℂ (PowerFiber (V := V) 0) => (p.proj, e p.proj p.2)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : M × ℂ => TotalSpace.mk' ℂ p.1 ((e p.1).symm p.2))) ∧
  (∃ e : ∀ x, PowerFiber (V := V) 1 x ≃L[ℂ] V x,
    (∀ x, (e x).toLinearEquiv =
      PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin 1 => V x) 0) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace ℂ (PowerFiber (V := V) 1) =>
        TotalSpace.mk' ℂ p.proj (e p.proj p.2)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace ℂ V => TotalSpace.mk' ℂ p.proj ((e p.proj).symm p.2)))

/-- Compatibility with the PINNED DG binary topology, rather than a Hilbert tensor norm. -/
def MultiplicationLaw (G : ∀ m, PowerGeometry (E := E) (V := V) m)
    (g : ∀ m, PowerMetric (G m)) (l m : ℕ) : Prop :=
  letI (x : M) := (G l).fiberTop x
  letI := (G l).totalTop
  letI (x : M) := (G l).addTop x
  letI (x : M) := (G l).complexScalar x
  letI (x : M) := (G l).realScalar x
  letI (x : M) := (G l).t2 x
  letI := (G l).fiberBundle
  letI := (G l).complexBundle
  letI := (G l).realBundle
  letI := (G l).complexSmooth
  letI := (G l).realSmooth
  letI (x : M) := (G m).fiberTop x
  letI := (G m).totalTop
  letI (x : M) := (G m).addTop x
  letI (x : M) := (G m).complexScalar x
  letI (x : M) := (G m).realScalar x
  letI (x : M) := (G m).t2 x
  letI := (G m).fiberBundle
  letI := (G m).complexBundle
  letI := (G m).realBundle
  letI := (G m).complexSmooth
  letI := (G m).realSmooth
  letI (x : M) := (G (l + m)).fiberTop x
  letI := (G (l + m)).totalTop
  letI (x : M) := (G (l + m)).addTop x
  letI (x : M) := (G (l + m)).complexScalar x
  letI (x : M) := (G (l + m)).realScalar x
  letI (x : M) := (G (l + m)).t2 x
  letI := (G (l + m)).fiberBundle
  letI := (G (l + m)).complexBundle
  letI := (G (l + m)).realBundle
  letI := (G (l + m)).complexSmooth
  letI := (G (l + m)).realSmooth
  letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  letI (x : M) := Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ
    (PowerFiber (V := V) l) (PowerFiber (V := V) m) x
  letI := Bundle.TensorProduct.tensorTotalSpaceTop
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) l) (E₂ := PowerFiber (V := V) m)
  letI := Bundle.TensorProduct.fiberBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) l) (E₂ := PowerFiber (V := V) m)
  letI := Bundle.TensorProduct.vectorBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) l) (E₂ := PowerFiber (V := V) m)
  ∃ e : ∀ x, (PowerFiber (V := V) l x ⊗[ℂ] PowerFiber (V := V) m x)
      ≃L[ℂ] PowerFiber (V := V) (l + m) x,
    (∀ x, (e x).toLinearEquiv = TensorPower.mulEquiv (R := ℂ) (M := V x)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ))
      ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace (ℂ ⊗[ℂ] ℂ)
        (fun x => PowerFiber (V := V) l x ⊗[ℂ] PowerFiber (V := V) m x) =>
          TotalSpace.mk' ℂ p.proj (e p.proj p.2)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ))
      ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ)) ∞
      (fun p : TotalSpace ℂ (PowerFiber (V := V) (l + m)) =>
        TotalSpace.mk' (E := fun x => PowerFiber (V := V) l x ⊗[ℂ] PowerFiber (V := V) m x)
          (ℂ ⊗[ℂ] ℂ) p.proj ((e p.proj).symm p.2)) ∧
    (∀ x a a' b b',
      powerPair (g (l + m)) x (powerMul a b) (powerMul a' b') =
        powerPair (g l) x a a' * powerPair (g m) x b b')

/-- Geometry is chosen ONCE before every metric and section. -/
def PowerSystemContract : Prop :=
  ∃ G : ∀ m, PowerGeometry (E := E) (V := V) m,
    (∀ m, PowerAtlasLaw (G m)) ∧ UnitFirstLaw G ∧
    (∀ (h : LineMetric (E := E) (V := V)), IsHermitian h →
      ∃ g : ∀ m, PowerMetric (G m),
        (∀ m, PowerMetricLaw (G m) h (g m)) ∧
        (∀ l m, MultiplicationLaw G g l m) ∧
        (∀ l m n x (a : PowerFiber (V := V) l x)
          (b : PowerFiber (V := V) m x) (c : PowerFiber (V := V) n x),
          TensorPower.cast ℂ (V x) (Nat.add_assoc l m n)
            (powerMul (powerMul a b) c) = powerMul a (powerMul b c)) ∧
        (∀ (σ : HolSection (E := E) (V := V)) m x,
          powerSection (m + 1) σ x = powerMul (powerSection m σ x) (powerSection 1 σ x)) ∧
        (∀ m x (a : PowerFiber (V := V) m x),
          TensorPower.cast ℂ (V x) (Nat.zero_add m)
            (powerMul (PiTensorProduct.tprod ℂ (fun i : Fin 0 => Fin.elim0 i)) a) = a ∧
          TensorPower.cast ℂ (V x) (Nat.add_zero m)
            (powerMul a (PiTensorProduct.tprod ℂ (fun i : Fin 0 => Fin.elim0 i))) = a) ∧
        (∀ (h' : LineMetric (E := E) (V := V)) (c : M → ℝ),
          IsHermitian h' → (∀ x, 0 < c x) →
          (∀ x v w, h'.inner x v w = c x * h.inner x v w) →
          ∀ g' : ∀ m, PowerMetric (G m),
          (∀ m, PowerMetricLaw (G m) h' (g' m)) →
          ∀ m x (a b : PowerFiber (V := V) m x),
            powerInner (g' m) x a b = c x ^ m * powerInner (g m) x a b))

/-- Any produced power geometry with its literal atlas supports the prescribed metric root.
The target metric is chosen geometric DATA; realization by a metric on V is the conclusion. -/
def PrescribedPowerRootContract : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ G : PowerGeometry (E := E) (V := V) m,
  PowerAtlasLaw G → ∀ (h : LineMetric (E := E) (V := V)), IsHermitian h →
  ∀ target : PowerMetric G,
  (∀ x a b, powerInner target x (Complex.I • a) (Complex.I • b) = powerInner target x a b) →
  ∃ (r c : M → ℝ) (h' : LineMetric (E := E) (V := V)),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c ∧
    (∀ x, 0 < r x ∧ 0 < c x ∧ c x = Real.exp (Real.log (r x) / (m : ℝ)) ∧
      c x ^ m = r x) ∧ IsHermitian h' ∧
    (∀ x v w, h'.inner x v w = c x * h.inner x v w) ∧
    (∀ x (v w : Fin m → V x),
      powerPair target x (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        (r x : ℂ) * ∏ i, complexPair (h.inner x) (v i) (w i)) ∧
    PowerMetricLaw G h' target

variable {A : M → Type uA} [TopologicalSpace (TotalSpace ℂ A)]
  [∀ x, TopologicalSpace (A x)] [∀ x, AddCommGroup (A x)]
  [∀ x, Module ℂ (A x)] [∀ x, Module ℝ (A x)]
  [∀ x, IsScalarTower ℝ ℂ (A x)]
  [∀ x, IsTopologicalAddGroup (A x)] [∀ x, ContinuousSMul ℂ (A x)]
  [∀ x, ContinuousConstSMul ℝ (A x)]
  [FiberBundle ℂ A] [VectorBundle ℂ ℂ A] [VectorBundle ℝ ℂ A]
  [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)]

/-- The actual main12 one-factor adjustment. Phi is the given holomorphic bundle
factorization V^m tensor W = A, NOT a metric identity. The selected metric on A is
preserved exactly; its realization by an adjusted factor metric is produced. -/
def FactorAdjustmentContract : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ G : PowerGeometry (E := E) (V := V) m,
  PowerAtlasLaw G →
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
  letI (x : M) := Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ
    (PowerFiber (V := V) m) W x
  letI := Bundle.TensorProduct.tensorTotalSpaceTop
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) m) (E₂ := W)
  letI := Bundle.TensorProduct.fiberBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) m) (E₂ := W)
  letI := Bundle.TensorProduct.vectorBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) m) (E₂ := W)
  ∀ φ : ∀ x, (PowerFiber (V := V) m x ⊗[ℂ] W x) ≃L[ℂ] A x,
  ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ))
    ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
    (fun p : TotalSpace (ℂ ⊗[ℂ] ℂ)
      (fun x => PowerFiber (V := V) m x ⊗[ℂ] W x) =>
        TotalSpace.mk' ℂ p.proj (φ p.proj p.2)) →
  ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ))
    ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ)) ∞
    (fun p : TotalSpace ℂ A =>
      TotalSpace.mk' (E := fun x => PowerFiber (V := V) m x ⊗[ℂ] W x)
        (ℂ ⊗[ℂ] ℂ) p.proj ((φ p.proj).symm p.2)) →
  ∀ (h : LineMetric (E := E) (V := V)) (k : LineMetric (E := E) (V := W))
    (target : LineMetric (E := E) (V := A)),
  IsHermitian h → IsHermitian k → IsHermitian target →
  ∃ (r c : M → ℝ) (h' : LineMetric (E := E) (V := V)),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c ∧
    (∀ x, 0 < r x ∧ 0 < c x ∧ c x = Real.exp (Real.log (r x) / (m : ℝ)) ∧
      c x ^ m = r x) ∧ IsHermitian h' ∧
    (∀ x v w, h'.inner x v w = c x * h.inner x v w) ∧
    (∀ x (v w : Fin m → V x) (b b' : W x),
      complexPair (target.inner x)
        (φ x (PiTensorProduct.tprod ℂ v ⊗ₜ[ℂ] b))
        (φ x (PiTensorProduct.tprod ℂ w ⊗ₜ[ℂ] b')) =
        (∏ i, complexPair (h'.inner x) (v i) (w i)) * complexPair (k.inner x) b b') ∧
    (∀ (σ : HolSection (E := E) (V := V)) (τ : HolSection (E := E) (V := W)),
      ∃ s : HolSection (E := E) (V := A),
        (∀ x, s x = φ x (powerSection m σ x ⊗ₜ[ℂ] τ x)) ∧
        (∀ x, normSquare target s x = normSquare h' σ x ^ m * normSquare k τ x) ∧
        ({x | s x = 0} = {x | σ x = 0} ∪ {x | τ x = 0}) ∧
        (∀ x, σ x ≠ 0 → τ x ≠ 0 →
          sectionLog (normSquare target s) x =
            (m : ℝ) * sectionLog (normSquare h' σ) x +
              sectionLog (normSquare k τ) x - (m : ℝ)) ∧
        (∀ (n : ℕ) (U : Set (Model n)), IsOpen U → ∀ a : Model n → M,
          ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, E) ∞ a U →
          (∀ z ∈ U, σ (a z) ≠ 0 ∧ τ (a z) ≠ 0) → ∀ z ∈ U,
          ddC (fun y => frameWeight target s (a y)) z =
            (m : ℝ) • ddC (fun y => frameWeight h' σ (a y)) z +
              ddC (fun y => frameWeight k τ (a y)) z))

end OriginalBundles

/-- All six geometric producers, with independent model/base/fibre universes.
This is a proposed proposition, not a checked theorem or a declaration of instances. -/
def WholeGeometricFamily : Prop :=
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
  SmoothScaleContract (E := E) (V := V) ∧
  RatioContract (E := E) (V := V) ∧
  PowerSystemContract (E := E) (V := V) ∧
  PrescribedPowerRootContract (E := E) (V := V) ∧
  FactorAdjustmentContract (E := E) (V := V) (W := W) (A := A)

end GlobalHermitianTensorMetricOriginal

namespace GlobalHermitianTensorMetricSource
universe uE uM uV uW uA

/-- Mathlib convention: conjugate-linear first argument, linear second argument. -/
def complexPair {V : Type uV} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] [Module ℂ V] (b : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) : ℂ :=
  ⟨b v w, b (Complex.I • v) w⟩

section OriginalBundles
variable {E : Type uE} [NormedAddCommGroup E]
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
  {W : M → Type uW} [TopologicalSpace (TotalSpace ℂ W)]
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)]
  [FiberBundle ℂ W] [VectorBundle ℂ ℂ W] [VectorBundle ℝ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)]

/-- Native topology is fixed FIRST; the real bundle and positive smooth metric are outputs.
All topology/instance obligations in this source expression remain unelaborated. -/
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
    (∀ x (v v' : V x) (w w' : W x),
      g.inner x (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
        h.inner x v v' * k.inner x w w' -
          h.inner x (Complex.I • v) v' * k.inner x (Complex.I • w) w') ∧
    (∀ x (a b : V x ⊗[ℂ] W x),
      g.inner x (Complex.I • a) (Complex.I • b) = g.inner x a b) ∧
    (∀ g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞
        (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x),
      (∀ x (v v' : V x) (w w' : W x),
        g'.inner x (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
          h.inner x v v' * k.inner x w w' -
            h.inner x (Complex.I • v) v' * k.inner x (Complex.I • w) w') → g' = g) ∧
    (∀ (σ : HolSection (E := E) (V := V)) (τ : HolSection (E := E) (V := W)),
      let s := ContMDiffSection.tensorProduct 𝓘(ℂ, E) ∞ σ τ
      (∀ x, s x = σ x ⊗ₜ[ℂ] τ x) ∧
      (∀ x, g.inner x (s x) (s x) = normSquare h σ x * normSquare k τ x) ∧
      ({x | s x = 0} = {x | σ x = 0} ∪ {x | τ x = 0}) ∧
      (∀ x, σ x ≠ 0 → τ x ≠ 0 →
        1 - Real.log (g.inner x (s x) (s x)) =
          (1 - Real.log (normSquare h σ x)) +
            (1 - Real.log (normSquare k τ x)) - 1)) ∧
    (∀ (e : HolSection (E := E) (V := V)) (f : HolSection (E := E) (V := W)),
      let s := ContMDiffSection.tensorProduct 𝓘(ℂ, E) ∞ e f
      (∀ x, e x ≠ 0 → f x ≠ 0 →
        -Real.log (g.inner x (s x) (s x)) = frameWeight h e x + frameWeight k f x) ∧
      (∀ (n : ℕ) (U : Set (Model n)), IsOpen U →
        ∀ a : Model n → M,
        ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, E) ∞ a U →
        (∀ z ∈ U, e (a z) ≠ 0 ∧ f (a z) ≠ 0) →
        ∀ z ∈ U,
          ddC (fun y => -Real.log (g.inner (a y) (s (a y)) (s (a y)))) z =
            ddC (fun y => frameWeight h e (a y)) z +
              ddC (fun y => frameWeight k f (a y)) z))


/-- The logarithm of the same actual norm function; zero points are excluded in its laws. -/
def sectionLog {X : Type*} (q : X → ℝ) (x : X) : ℝ := 1 - Real.log (q x)

/-- Smooth scaling on the ORIGINAL bundle; the metric and all native fields are produced. -/
def SmoothScaleContract : Prop :=
  ∀ (h : LineMetric (E := E) (V := V)), IsHermitian h →
  ∀ (c : M → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c → (∀ x, 0 < c x) →
  ∃ h' : LineMetric (E := E) (V := V), IsHermitian h' ∧
    (∀ x v w, h'.inner x v w = c x * h.inner x v w) ∧
    (∀ (σ : HolSection (E := E) (V := V)) x,
      normSquare h' σ x = c x * normSquare h σ x) ∧
    (∀ (σ : HolSection (E := E) (V := V)) x, σ x ≠ 0 →
      sectionLog (normSquare h' σ) x = sectionLog (normSquare h σ) x - Real.log (c x)) ∧
    (∀ (e : HolSection (E := E) (V := V)) (n : ℕ) (U : Set (Model n)),
      IsOpen U → ∀ a : Model n → M,
      ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, E) ∞ a U →
      (∀ z ∈ U, e (a z) ≠ 0) → ∀ z ∈ U,
      ddC (fun y => frameWeight h' e (a y)) z =
        ddC (fun y => frameWeight h e (a y)) z - ddC (fun y => Real.log (c (a y))) z)

/-- The transition-invariant ratio is produced from the two actual metrics. -/
def RatioContract : Prop :=
  ∀ (h k : LineMetric (E := E) (V := V)), IsHermitian h → IsHermitian k →
  ∃ r : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r ∧ (∀ x, 0 < r x) ∧
    (∀ x v w, k.inner x v w = r x * h.inner x v w) ∧
    (∀ x (v : V x), v ≠ 0 → r x = k.inner x v v / h.inner x v v) ∧
    (∀ r' : M → ℝ, (∀ x v w, k.inner x v w = r' x * h.inner x v w) → r' = r)

/-- This is the native algebraic power, including its universe-preserving degree zero. -/
abbrev PowerFiber (m : ℕ) (x : M) := TensorPower ℂ m (V x)

/-- The literal pointwise pure tensor power of the given section. -/
def powerSection (m : ℕ) (σ : ∀ x, V x) (x : M) : PowerFiber (V := V) m x :=
  PiTensorProduct.tprod ℂ (fun _ : Fin m => σ x)

/-- The actual algebraic tensor-power multiplication map. -/
def powerMul {l m : ℕ} {x : M} (a : PowerFiber (V := V) l x)
    (b : PowerFiber (V := V) m x) : PowerFiber (V := V) (l + m) x :=
  TensorPower.mulEquiv (R := ℂ) (M := V x) (a ⊗ₜ[ℂ] b)

/-- Shared native output type; original/native contracts use the very same structure. -/
abbrev PowerGeometry (m : ℕ) := GlobalHermitianTensorPower.PowerGeometry (E := E) (V := V) m

/-- The metric type is the existing native smooth positive real bilinear metric. -/
def PowerMetric {m : ℕ} (G : PowerGeometry (E := E) (V := V) m) : Type _ :=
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
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ ℂ (PowerFiber (V := V) m)

/-- The real inner product of the produced native power metric. -/
def powerInner {m : ℕ} {G : PowerGeometry (E := E) (V := V) m}
    (g : PowerMetric G) (x : M) (a b : PowerFiber (V := V) m x) : ℝ :=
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
  g.inner x a b

/-- The Hermitian pairing determined by the produced real power metric. -/
def powerPair {m : ℕ} {G : PowerGeometry (E := E) (V := V) m}
    (g : PowerMetric G) (x : M) (a b : PowerFiber (V := V) m x) : ℂ :=
  ⟨powerInner g x a b, powerInner g x (Complex.I • a) b⟩

/-- Smoothness of the actual power section in the produced total-space geometry. -/
def PowerSectionSmooth {m : ℕ} (G : PowerGeometry (E := E) (V := V) m)
    (s : ∀ x, PowerFiber (V := V) m x) : Prop :=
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
  ContMDiff 𝓘(ℂ, E) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
    (fun x => TotalSpace.mk' ℂ x (s x))

/-- Literal original chart coordinates determine the produced tensor-power atlas. -/
def PowerAtlasLaw {m : ℕ} (G : PowerGeometry (E := E) (V := V) m) : Prop :=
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
  (∀ y : M, (trivializationAt ℂ (PowerFiber (V := V) m) y).baseSet =
      (trivializationAt ℂ V y).baseSet) ∧
  (∀ y x, x ∈ (trivializationAt ℂ V y).baseSet → ∀ v : Fin m → V x,
    (trivializationAt ℂ (PowerFiber (V := V) m) y
      (TotalSpace.mk' ℂ x (PiTensorProduct.tprod ℂ v))).2 =
      ∏ i, (trivializationAt ℂ V y (TotalSpace.mk' ℂ x (v i))).2)

/-- The complete metric, uniqueness, section, zero-set, logarithm and curvature laws. -/
def PowerMetricLaw {m : ℕ} (G : PowerGeometry (E := E) (V := V) m)
    (h : LineMetric (E := E) (V := V)) (g : PowerMetric G) : Prop :=
  (∀ x (v w : Fin m → V x),
    powerPair g x (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
      ∏ i, complexPair (h.inner x) (v i) (w i)) ∧
  (∀ x (a b : PowerFiber (V := V) m x),
    powerInner g x (Complex.I • a) (Complex.I • b) = powerInner g x a b) ∧
  (∀ g' : PowerMetric G,
    (∀ x a b, powerInner g' x (Complex.I • a) (Complex.I • b) = powerInner g' x a b) →
    (∀ x (v w : Fin m → V x),
      powerPair g' x (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        ∏ i, complexPair (h.inner x) (v i) (w i)) → g' = g) ∧
  (∀ σ : HolSection (E := E) (V := V),
    PowerSectionSmooth G (powerSection m σ) ∧
    (∀ x, powerInner g x (powerSection m σ x) (powerSection m σ x) =
      normSquare h σ x ^ m) ∧
    ({x | powerSection m σ x = 0} = if m = 0 then ∅ else {x | σ x = 0}) ∧
    (∀ x, σ x ≠ 0 →
      1 - Real.log (powerInner g x (powerSection m σ x) (powerSection m σ x)) =
        (m : ℝ) * sectionLog (normSquare h σ) x - ((m : ℝ) - 1))) ∧
  (∀ (e : HolSection (E := E) (V := V)) (n : ℕ) (U : Set (Model n)),
    IsOpen U → ∀ a : Model n → M,
    ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, E) ∞ a U →
    (∀ z ∈ U, e (a z) ≠ 0) → ∀ z ∈ U,
    ddC (fun y => -Real.log (powerInner g (a y)
      (powerSection m e (a y)) (powerSection m e (a y)))) z =
      (m : ℝ) • ddC (fun y => frameWeight h e (a y)) z)

/-- Degree zero and one are the actual native algebraic equivalences, upgraded
continuously and smoothly on the original total spaces, not replaced carriers. -/
def UnitFirstLaw (G : ∀ m, PowerGeometry (E := E) (V := V) m) : Prop :=
  letI (x : M) := (G 0).fiberTop x
  letI := (G 0).totalTop
  letI (x : M) := (G 0).addTop x
  letI (x : M) := (G 0).complexScalar x
  letI (x : M) := (G 0).realScalar x
  letI (x : M) := (G 0).t2 x
  letI := (G 0).fiberBundle
  letI := (G 0).complexBundle
  letI := (G 0).realBundle
  letI := (G 0).complexSmooth
  letI := (G 0).realSmooth
  letI (x : M) := (G 1).fiberTop x
  letI := (G 1).totalTop
  letI (x : M) := (G 1).addTop x
  letI (x : M) := (G 1).complexScalar x
  letI (x : M) := (G 1).realScalar x
  letI (x : M) := (G 1).t2 x
  letI := (G 1).fiberBundle
  letI := (G 1).complexBundle
  letI := (G 1).realBundle
  letI := (G 1).complexSmooth
  letI := (G 1).realSmooth
  (∃ e : ∀ x, PowerFiber (V := V) 0 x ≃L[ℂ] ℂ,
    (∀ x, (e x).toLinearEquiv =
      PiTensorProduct.isEmptyEquiv (R := ℂ) (s := fun _ : Fin 0 => V x) (Fin 0)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace ℂ (PowerFiber (V := V) 0) => (p.proj, e p.proj p.2)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : M × ℂ => TotalSpace.mk' ℂ p.1 ((e p.1).symm p.2))) ∧
  (∃ e : ∀ x, PowerFiber (V := V) 1 x ≃L[ℂ] V x,
    (∀ x, (e x).toLinearEquiv =
      PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin 1 => V x) 0) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace ℂ (PowerFiber (V := V) 1) =>
        TotalSpace.mk' ℂ p.proj (e p.proj p.2)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace ℂ V => TotalSpace.mk' ℂ p.proj ((e p.proj).symm p.2)))

/-- Compatibility with the PINNED DG binary topology, rather than a Hilbert tensor norm. -/
def MultiplicationLaw (G : ∀ m, PowerGeometry (E := E) (V := V) m)
    (g : ∀ m, PowerMetric (G m)) (l m : ℕ) : Prop :=
  letI (x : M) := (G l).fiberTop x
  letI := (G l).totalTop
  letI (x : M) := (G l).addTop x
  letI (x : M) := (G l).complexScalar x
  letI (x : M) := (G l).realScalar x
  letI (x : M) := (G l).t2 x
  letI := (G l).fiberBundle
  letI := (G l).complexBundle
  letI := (G l).realBundle
  letI := (G l).complexSmooth
  letI := (G l).realSmooth
  letI (x : M) := (G m).fiberTop x
  letI := (G m).totalTop
  letI (x : M) := (G m).addTop x
  letI (x : M) := (G m).complexScalar x
  letI (x : M) := (G m).realScalar x
  letI (x : M) := (G m).t2 x
  letI := (G m).fiberBundle
  letI := (G m).complexBundle
  letI := (G m).realBundle
  letI := (G m).complexSmooth
  letI := (G m).realSmooth
  letI (x : M) := (G (l + m)).fiberTop x
  letI := (G (l + m)).totalTop
  letI (x : M) := (G (l + m)).addTop x
  letI (x : M) := (G (l + m)).complexScalar x
  letI (x : M) := (G (l + m)).realScalar x
  letI (x : M) := (G (l + m)).t2 x
  letI := (G (l + m)).fiberBundle
  letI := (G (l + m)).complexBundle
  letI := (G (l + m)).realBundle
  letI := (G (l + m)).complexSmooth
  letI := (G (l + m)).realSmooth
  letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  letI (x : M) := Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ
    (PowerFiber (V := V) l) (PowerFiber (V := V) m) x
  letI := Bundle.TensorProduct.tensorTotalSpaceTop
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) l) (E₂ := PowerFiber (V := V) m)
  letI := Bundle.TensorProduct.fiberBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) l) (E₂ := PowerFiber (V := V) m)
  letI := Bundle.TensorProduct.vectorBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) l) (E₂ := PowerFiber (V := V) m)
  ∃ e : ∀ x, (PowerFiber (V := V) l x ⊗[ℂ] PowerFiber (V := V) m x)
      ≃L[ℂ] PowerFiber (V := V) (l + m) x,
    (∀ x, (e x).toLinearEquiv = TensorPower.mulEquiv (R := ℂ) (M := V x)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ))
      ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace (ℂ ⊗[ℂ] ℂ)
        (fun x => PowerFiber (V := V) l x ⊗[ℂ] PowerFiber (V := V) m x) =>
          TotalSpace.mk' ℂ p.proj (e p.proj p.2)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ))
      ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ)) ∞
      (fun p : TotalSpace ℂ (PowerFiber (V := V) (l + m)) =>
        TotalSpace.mk' (E := fun x => PowerFiber (V := V) l x ⊗[ℂ] PowerFiber (V := V) m x)
          (ℂ ⊗[ℂ] ℂ) p.proj ((e p.proj).symm p.2)) ∧
    (∀ x a a' b b',
      powerPair (g (l + m)) x (powerMul a b) (powerMul a' b') =
        powerPair (g l) x a a' * powerPair (g m) x b b')

/-- Geometry is chosen ONCE before every metric and section. -/
def PowerSystemContract : Prop :=
  ∃ G : ∀ m, PowerGeometry (E := E) (V := V) m,
    (∀ m, PowerAtlasLaw (G m)) ∧ UnitFirstLaw G ∧
    (∀ (h : LineMetric (E := E) (V := V)), IsHermitian h →
      ∃ g : ∀ m, PowerMetric (G m),
        (∀ m, PowerMetricLaw (G m) h (g m)) ∧
        (∀ l m, MultiplicationLaw G g l m) ∧
        (∀ l m n x (a : PowerFiber (V := V) l x)
          (b : PowerFiber (V := V) m x) (c : PowerFiber (V := V) n x),
          TensorPower.cast ℂ (V x) (Nat.add_assoc l m n)
            (powerMul (powerMul a b) c) = powerMul a (powerMul b c)) ∧
        (∀ (σ : HolSection (E := E) (V := V)) m x,
          powerSection (m + 1) σ x = powerMul (powerSection m σ x) (powerSection 1 σ x)) ∧
        (∀ m x (a : PowerFiber (V := V) m x),
          TensorPower.cast ℂ (V x) (Nat.zero_add m)
            (powerMul (PiTensorProduct.tprod ℂ (fun i : Fin 0 => Fin.elim0 i)) a) = a ∧
          TensorPower.cast ℂ (V x) (Nat.add_zero m)
            (powerMul a (PiTensorProduct.tprod ℂ (fun i : Fin 0 => Fin.elim0 i))) = a) ∧
        (∀ (h' : LineMetric (E := E) (V := V)) (c : M → ℝ),
          IsHermitian h' → (∀ x, 0 < c x) →
          (∀ x v w, h'.inner x v w = c x * h.inner x v w) →
          ∀ g' : ∀ m, PowerMetric (G m),
          (∀ m, PowerMetricLaw (G m) h' (g' m)) →
          ∀ m x (a b : PowerFiber (V := V) m x),
            powerInner (g' m) x a b = c x ^ m * powerInner (g m) x a b))

/-- Any produced power geometry with its literal atlas supports the prescribed metric root.
The target metric is chosen geometric DATA; realization by a metric on V is the conclusion. -/
def PrescribedPowerRootContract : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ G : PowerGeometry (E := E) (V := V) m,
  PowerAtlasLaw G → ∀ (h : LineMetric (E := E) (V := V)), IsHermitian h →
  ∀ target : PowerMetric G,
  (∀ x a b, powerInner target x (Complex.I • a) (Complex.I • b) = powerInner target x a b) →
  ∃ (r c : M → ℝ) (h' : LineMetric (E := E) (V := V)),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c ∧
    (∀ x, 0 < r x ∧ 0 < c x ∧ c x = Real.exp (Real.log (r x) / (m : ℝ)) ∧
      c x ^ m = r x) ∧ IsHermitian h' ∧
    (∀ x v w, h'.inner x v w = c x * h.inner x v w) ∧
    (∀ x (v w : Fin m → V x),
      powerPair target x (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        (r x : ℂ) * ∏ i, complexPair (h.inner x) (v i) (w i)) ∧
    PowerMetricLaw G h' target

variable {A : M → Type uA} [TopologicalSpace (TotalSpace ℂ A)]
  [∀ x, TopologicalSpace (A x)] [∀ x, AddCommGroup (A x)]
  [∀ x, Module ℂ (A x)] [∀ x, Module ℝ (A x)]
  [∀ x, IsScalarTower ℝ ℂ (A x)]
  [∀ x, IsTopologicalAddGroup (A x)] [∀ x, ContinuousSMul ℂ (A x)]
  [∀ x, ContinuousConstSMul ℝ (A x)]
  [FiberBundle ℂ A] [VectorBundle ℂ ℂ A] [VectorBundle ℝ ℂ A]
  [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)]

/-- The actual main12 one-factor adjustment. Phi is the given holomorphic bundle
factorization V^m tensor W = A, NOT a metric identity. The selected metric on A is
preserved exactly; its realization by an adjusted factor metric is produced. -/
def FactorAdjustmentContract : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ G : PowerGeometry (E := E) (V := V) m,
  PowerAtlasLaw G →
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
  letI (x : M) := Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ
    (PowerFiber (V := V) m) W x
  letI := Bundle.TensorProduct.tensorTotalSpaceTop
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) m) (E₂ := W)
  letI := Bundle.TensorProduct.fiberBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) m) (E₂ := W)
  letI := Bundle.TensorProduct.vectorBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) m) (E₂ := W)
  ∀ φ : ∀ x, (PowerFiber (V := V) m x ⊗[ℂ] W x) ≃L[ℂ] A x,
  ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ))
    ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
    (fun p : TotalSpace (ℂ ⊗[ℂ] ℂ)
      (fun x => PowerFiber (V := V) m x ⊗[ℂ] W x) =>
        TotalSpace.mk' ℂ p.proj (φ p.proj p.2)) →
  ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ))
    ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ)) ∞
    (fun p : TotalSpace ℂ A =>
      TotalSpace.mk' (E := fun x => PowerFiber (V := V) m x ⊗[ℂ] W x)
        (ℂ ⊗[ℂ] ℂ) p.proj ((φ p.proj).symm p.2)) →
  ∀ (h : LineMetric (E := E) (V := V)) (k : LineMetric (E := E) (V := W))
    (target : LineMetric (E := E) (V := A)),
  IsHermitian h → IsHermitian k → IsHermitian target →
  ∃ (r c : M → ℝ) (h' : LineMetric (E := E) (V := V)),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c ∧
    (∀ x, 0 < r x ∧ 0 < c x ∧ c x = Real.exp (Real.log (r x) / (m : ℝ)) ∧
      c x ^ m = r x) ∧ IsHermitian h' ∧
    (∀ x v w, h'.inner x v w = c x * h.inner x v w) ∧
    (∀ x (v w : Fin m → V x) (b b' : W x),
      complexPair (target.inner x)
        (φ x (PiTensorProduct.tprod ℂ v ⊗ₜ[ℂ] b))
        (φ x (PiTensorProduct.tprod ℂ w ⊗ₜ[ℂ] b')) =
        (∏ i, complexPair (h'.inner x) (v i) (w i)) * complexPair (k.inner x) b b') ∧
    (∀ (σ : HolSection (E := E) (V := V)) (τ : HolSection (E := E) (V := W)),
      ∃ s : HolSection (E := E) (V := A),
        (∀ x, s x = φ x (powerSection m σ x ⊗ₜ[ℂ] τ x)) ∧
        (∀ x, normSquare target s x = normSquare h' σ x ^ m * normSquare k τ x) ∧
        ({x | s x = 0} = {x | σ x = 0} ∪ {x | τ x = 0}) ∧
        (∀ x, σ x ≠ 0 → τ x ≠ 0 →
          sectionLog (normSquare target s) x =
            (m : ℝ) * sectionLog (normSquare h' σ) x +
              sectionLog (normSquare k τ) x - (m : ℝ)) ∧
        (∀ (n : ℕ) (U : Set (Model n)), IsOpen U → ∀ a : Model n → M,
          ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, E) ∞ a U →
          (∀ z ∈ U, σ (a z) ≠ 0 ∧ τ (a z) ≠ 0) → ∀ z ∈ U,
          ddC (fun y => frameWeight target s (a y)) z =
            (m : ℝ) • ddC (fun y => frameWeight h' σ (a y)) z +
              ddC (fun y => frameWeight k τ (a y)) z))

end OriginalBundles

/-- All six geometric producers, with independent model/base/fibre universes.
This is a proposed proposition, not a checked theorem or a declaration of instances. -/
def WholeGeometricFamily : Prop :=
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
  SmoothScaleContract (E := E) (V := V) ∧
  RatioContract (E := E) (V := V) ∧
  PowerSystemContract (E := E) (V := V) ∧
  PrescribedPowerRootContract (E := E) (V := V) ∧
  FactorAdjustmentContract (E := E) (V := V) (W := W) (A := A)

end GlobalHermitianTensorMetricSource

namespace TensorOriginalProof
universe uE uM uV uW uA
/-- Exact original/public whole-function identity for the binary predicate. -/
theorem binary_public_identity :
    @GlobalHermitianTensorMetricOriginal.BinaryContract.{uE, uM, uV, uW} =
    @GlobalHermitianTensorMetric.BinaryContract.{uE, uM, uV, uW} := rfl

/-- Exact original/public whole-function identity for the scale predicate. -/
theorem scale_public_identity :
    @GlobalHermitianTensorMetricOriginal.SmoothScaleContract.{uE, uM, uV} =
    @GlobalHermitianTensorMetric.SmoothScaleContract.{uE, uM, uV} := rfl

/-- Exact original/public whole-function identity for the ratio predicate. -/
theorem ratio_public_identity :
    @GlobalHermitianTensorMetricOriginal.RatioContract.{uE, uM, uV} =
    @GlobalHermitianTensorMetric.RatioContract.{uE, uM, uV} := rfl

/-- Exact original/public whole-function identity for the powers predicate. -/
theorem powers_public_identity :
    @GlobalHermitianTensorMetricOriginal.PowerSystemContract.{uE, uM, uV} =
    @GlobalHermitianTensorMetric.PowerSystemContract.{uE, uM, uV} := rfl

/-- Exact original/public whole-function identity for the root predicate. -/
theorem root_public_identity :
    @GlobalHermitianTensorMetricOriginal.PrescribedPowerRootContract.{uE, uM, uV} =
    @GlobalHermitianTensorMetric.PrescribedPowerRootContract.{uE, uM, uV} := rfl

/-- Exact original/public whole-function identity for the factor predicate. -/
theorem factor_public_identity :
    @GlobalHermitianTensorMetricOriginal.FactorAdjustmentContract.{uE, uM, uV, uW, uA} =
    @GlobalHermitianTensorMetric.FactorAdjustmentContract.{uE, uM, uV, uW, uA} := rfl

/-- Exact original/public whole-function identity for the whole predicate. -/
theorem whole_public_identity :
    @GlobalHermitianTensorMetricOriginal.WholeGeometricFamily.{uE, uM, uV, uW, uA} =
    @GlobalHermitianTensorMetric.WholeGeometricFamily.{uE, uM, uV, uW, uA} := rfl

/-- The public construction proves every clause of the complete literal original family. -/
theorem original_geometric_family :
    GlobalHermitianTensorMetricOriginal.WholeGeometricFamily.{uE, uM, uV, uW, uA} :=
  GlobalHermitianTensorMetric.geometric_family

end TensorOriginalProof
