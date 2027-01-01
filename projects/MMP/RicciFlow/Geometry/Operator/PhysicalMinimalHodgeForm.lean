/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovectorHodgeIdentification
import RicciFlow.Analysis.Integration.L2.ScalarLift
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.DenseSubset
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ScalarComposition
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ScalarNorm
import DifferentialGeometry.Tensor.Alternating.BundleMaps
import DifferentialGeometry.Tensor.RSTensor.RankZero
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! # Physical minimal one-form Hodge energy at a fixed metric -/

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology
open DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem

namespace DifferentialGeometry.Geometry.Riemannian.Forms.Minimal

universe uE uH uM

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compactness of the topological support of the native alternating section. -/
def CompactForm (k : ℕ) (α : DifferentialForm I M k) : Prop :=
  IsCompact (closure {x : M | α x ≠ 0})

/-- Compact smooth forms, with the original fibers and operations. -/
def compactForms (k : ℕ) : Submodule ℝ (DifferentialForm I M k) where
  carrier := {α | CompactForm k α}
  zero_mem' := by simp [CompactForm]
  add_mem' := by
    intro α β hα hβ
    change CompactForm k α at hα
    change CompactForm k β at hβ
    change CompactForm k (α + β)
    unfold CompactForm at hα hβ ⊢
    apply (hα.union hβ).of_isClosed_subset isClosed_closure
    rw [← closure_union]
    apply closure_mono
    intro x hx
    by_contra hn
    have ha : α x = 0 := by
      by_contra ha
      exact hn (Or.inl ha)
    have hb : β x = 0 := by
      by_contra hb
      exact hn (Or.inr hb)
    exact hx (by simp [ha, hb])
  smul_mem' := by
    intro c α hα
    change CompactForm k α at hα
    change CompactForm k (c • α)
    unfold CompactForm at hα ⊢
    apply hα.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro x hx ha
    exact hx (by simp [ha])

/-- Compact smooth real tests on the original manifold. -/
def compactScalars : Submodule ℝ (C^∞⟮I, M; ℝ⟯) where
  carrier := {f | HasCompactSupport (f : M → ℝ)}
  zero_mem' := HasCompactSupport.zero
  add_mem' := fun hf hh => hf.add hh
  smul_mem' := fun _ _ hf => hf.smul_left

/-- The pointwise physical form pairing of the derivative components. -/
def derivativePair (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M 1)
    (x : M) : ℝ :=
  twoFormPair g x (DifferentialForm.exteriorDerivative α)
    (DifferentialForm.exteriorDerivative β) + deltaOne g α x * deltaOne g β x

/-- The original physical compact-core energy. -/
def coreEnergy (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M 1) : ℝ :=
  ∫ x, derivativePair g α β x ∂(riemannianVolumeMeasure I M g)

/-- Original sequential closability, with compact smooth one-forms and physical integrals. -/
def OriginalClosability (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ α : ℕ → compactForms (I := I) (M := M) 1,
    Tendsto (fun n => ∫ x, normSq g (α n).val x ∂(riemannianVolumeMeasure I M g))
      atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      coreEnergy g ((α m).val - (α n).val) ((α m).val - (α n).val) < ε) →
    Tendsto (fun n => coreEnergy g (α n).val (α n).val) atTop (𝓝 0)

/-- Both compact-core terms are integrable. The Green test uses the negative heat expression. -/
def OriginalGreen (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ α β : compactForms (I := I) (M := M) 1,
    let μ := riemannianVolumeMeasure I M g
    let heatPair := fun x => covectorPair g x (-(hodgeHeat g α.val x)) (asCovector β.val x)
    Integrable (derivativePair g α.val β.val) μ ∧ Integrable heatPair μ ∧
      coreEnergy g α.val β.val = ∫ x, heatPair x ∂μ

/-- The original smooth statement of sequential closability and the compact Green test. -/
def OriginalContract (g : SmoothRiemannianMetric I M) : Prop :=
  OriginalClosability g ∧ OriginalGreen g

/-- The underlying multilinear evaluation of the physical covariant tensor. -/
def covariantValue {k : ℕ} {x : M} (T : TensorRSSpace 0 k I x)
    (v : Fin k → TangentSpace I x) : ℝ :=
  Tensor0SSpace.eval (T (Tensor0SField.one0 (𝕜 := ℝ) (I := I) (M := M) ∞ x)) v

/-- Concrete maps to the pinned smooth tensor cores and exact bundled derivatives.
The final proposition produces these maps and their laws. -/
structure CoreMaps (g : SmoothRiemannianMetric I M) where
  /-- Include a compact one-form as its actual one-slot covariant tensor. -/
  one : compactForms (I := I) (M := M) 1 →ₗ[ℝ] SmoothCcTensor g 0 1
  /-- Include a compact two-form as its alternating covariant two-tensor. -/
  two : compactForms (I := I) (M := M) 2 →ₗ[ℝ] SmoothCcTensor g 0 2
  /-- Include a compact function as its rank-zero covariant tensor. -/
  scalar : compactScalars (I := I) (M := M) →ₗ[ℝ] SmoothCcTensor g 0 0
  /-- The compact smooth exterior derivative of a compact one-form. -/
  d : compactForms (I := I) (M := M) 1 →ₗ[ℝ] compactForms (I := I) (M := M) 2
  /-- The compact smooth degree-one codifferential of a compact one-form. -/
  delta : compactForms (I := I) (M := M) 1 →ₗ[ℝ] compactScalars (I := I) (M := M)

/-- The native ambient Hilbert space for covectors. -/
abbrev CovectorL2 (g : SmoothRiemannianMetric I M) := TensorL2 0 1 g

/-- The Hilbert spaces for the normalized two-form and scalar components. -/
abbrev DerivativeL2 (g : SmoothRiemannianMetric I M) :=
  WithLp 2 (TensorL2 0 2 g × TensorL2 0 0 g)

/-- The product carries the sum of the three physical squares. -/
abbrev GraphSpace (g : SmoothRiemannianMetric I M) :=
  WithLp 2 (CovectorL2 g × DerivativeL2 g)

variable {g : SmoothRiemannianMetric I M}

/-- The pinned physical inclusion of a compact smooth one-form. -/
def oneL2 (B : CoreMaps g) :
    compactForms (I := I) (M := M) 1 →ₗ[ℝ] CovectorL2 g :=
  SmoothCcTensor.toL2.toLinearMap.comp B.one

/-- Alternation doubles the full tensor contraction in degree two. -/
def twoL2 (B : CoreMaps g) :
    compactForms (I := I) (M := M) 2 →ₗ[ℝ] TensorL2 0 2 g :=
  (Real.sqrt 2)⁻¹ • (SmoothCcTensor.toL2.toLinearMap.comp B.two)

/-- The rank-zero component with its original physical measure. -/
def scalarL2 (B : CoreMaps g) :
    compactScalars (I := I) (M := M) →ₗ[ℝ] TensorL2 0 0 g :=
  SmoothCcTensor.toL2.toLinearMap.comp B.scalar

/-- The compact core graph in the canonical Hilbert carrier. -/
def coreGraph (B : CoreMaps g) :
    compactForms (I := I) (M := M) 1 →ₗ[ℝ] GraphSpace g :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toLinearEquiv.toLinearMap.comp
    ((oneL2 B).prod
      ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toLinearEquiv.toLinearMap.comp
        (((twoL2 B).comp B.d).prod ((scalarL2 B).comp B.delta))))

/-- The Hilbert domain is the closure of the range of the linear core map. -/
def graphDomain (B : CoreMaps g) : Submodule ℝ (GraphSpace g) :=
  (LinearMap.range (coreGraph B)).topologicalClosure

/-- The canonical core inclusion into the Hilbert completion. -/
def coreInclusion (B : CoreMaps g) :
    compactForms (I := I) (M := M) 1 →ₗ[ℝ] graphDomain B :=
  (coreGraph B).codRestrict (graphDomain B) fun α =>
    (LinearMap.range (coreGraph B)).le_topologicalClosure (LinearMap.mem_range_self _ α)

/-- Forget the derivative coordinates in the completed graph. -/
def realize (B : CoreMaps g) : graphDomain B →L[ℝ] CovectorL2 g :=
  (WithLp.fstL 2 ℝ _ _).comp (graphDomain B).subtypeL

/-- The completed derivatives, with physical degree-two normalization. -/
def derivatives (B : CoreMaps g) : graphDomain B →L[ℝ] DerivativeL2 g :=
  (WithLp.sndL 2 ℝ _ _).comp (graphDomain B).subtypeL

/-- The continuous Hodge energy on the minimal form domain. -/
def energy (B : CoreMaps g) : graphDomain B →L[ℝ] graphDomain B →L[ℝ] ℝ :=
  (innerSL ℝ : DerivativeL2 g →L[ℝ] DerivativeL2 g →L[ℝ] ℝ).bilinearComp
    (derivatives B) (derivatives B)

/-- Exact one-slot evaluation, native compact surjectivity, and all three physical pairings. -/
def CoreMapIdentities (B : CoreMaps g) : Prop :=
  (∀ α x v, covariantValue ((B.one α).toSection x) v = asCovector α.val x (v 0)) ∧
  (∀ β x v, covariantValue ((B.two β).toSection x) v = β.val x v) ∧
  (∀ f x, TensorRSField.scalar0 (B.scalar f).toSection x = f.val x) ∧
  (∀ α, (B.d α).val = DifferentialForm.exteriorDerivative α.val) ∧
  (∀ α x, (B.delta α).val x = deltaOne g α.val x) ∧
  Function.Bijective B.one ∧ Function.Bijective B.scalar ∧
  (∀ α β, ⟪oneL2 B α, oneL2 B β⟫_ℝ =
    ∫ x, covectorPair g x (asCovector α.val x) (asCovector β.val x)
      ∂(riemannianVolumeMeasure I M g)) ∧
  (∀ β γ, ⟪twoL2 B β, twoL2 B γ⟫_ℝ =
    ∫ x, twoFormPair g x β.val γ.val ∂(riemannianVolumeMeasure I M g)) ∧
  ∀ f h, ⟪scalarL2 B f, scalarL2 B h⟫_ℝ =
    ∫ x, f.val x * h.val x ∂(riemannianVolumeMeasure I M g)

/-- A triplet in the native Hilbert carrier is represented by a given smooth form.
Tests are the actual compact smooth forms and functions. -/
def Represents (B : CoreMaps g) (u : graphDomain B) (α : DifferentialForm I M 1) : Prop :=
  (∀ β : compactForms (I := I) (M := M) 1,
    ⟪realize B u, oneL2 B β⟫_ℝ =
      ∫ x, covectorPair g x (asCovector α x) (asCovector β.val x)
        ∂(riemannianVolumeMeasure I M g)) ∧
  (∀ β : compactForms (I := I) (M := M) 2,
    ⟪(derivatives B u).fst, twoL2 B β⟫_ℝ =
      ∫ x, twoFormPair g x (DifferentialForm.exteriorDerivative α) β.val
        ∂(riemannianVolumeMeasure I M g)) ∧
  ∀ f : compactScalars (I := I) (M := M),
    ⟪(derivatives B u).snd, scalarL2 B f⟫_ℝ =
      ∫ x, deltaOne g α x * f.val x ∂(riemannianVolumeMeasure I M g)

/-- The realized minimal form is closed in its shifted norm and remembers the actual core. -/
def ClosedFormContract (B : CoreMaps g) : Prop :=
  CompleteSpace (graphDomain B) ∧
  DenseRange (coreInclusion B) ∧ Function.Injective (realize B) ∧ DenseRange (realize B) ∧
  (∀ u : graphDomain B,
    (derivatives B u).fst ∈ (LinearMap.range (twoL2 B)).topologicalClosure) ∧
  (∀ α, realize B (coreInclusion B α) = oneL2 B α ∧ Represents B (coreInclusion B α) α.val) ∧
  (∀ α, ‖coreInclusion B α‖ ^ 2 =
    ∫ x, formGraphSq g α.val x ∂(riemannianVolumeMeasure I M g)) ∧
  (∀ u v, energy B u v = energy B v u) ∧ (∀ u, 0 ≤ energy B u u) ∧
  (∀ u, ‖realize B u‖ ^ 2 + energy B u u = ‖u‖ ^ 2) ∧
  (∀ α β, energy B (coreInclusion B α) (coreInclusion B β) = coreEnergy g α.val β.val) ∧
  (∀ (a : ℕ → graphDomain B) (u : CovectorL2 g),
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖realize B (a m - a n)‖ ^ 2 + energy B (a m - a n) (a m - a n) < ε) →
    Tendsto (fun n => realize B (a n)) atTop (𝓝 u) →
    ∃ v, realize B v = u ∧ Tendsto a atTop (𝓝 v))

/-- Native closability specializes to the exact original physical norm formula. -/
def NativeClosability (B : CoreMaps g) : Prop :=
  ∀ α : ℕ → compactForms (I := I) (M := M) 1,
    Tendsto (fun n => oneL2 B (α n)) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      coreEnergy g ((α m - α n).val) ((α m - α n).val) < ε) →
    Tendsto (fun n => coreEnergy g (α n).val (α n).val) atTop (𝓝 0)

/-- Relate the completed energy on the exact core to negative Hodge heat. -/
def NativeGreen (B : CoreMaps g) : Prop :=
  ∀ α : compactForms (I := I) (M := M) 1,
    ∃ γ : compactForms (I := I) (M := M) 1,
      (∀ x, asCovector γ.val x = -(hodgeHeat g α.val x)) ∧
      ∀ β : compactForms (I := I) (M := M) 1,
        energy B (coreInclusion B α) (coreInclusion B β) =
          ⟪oneL2 B γ, oneL2 B β⟫_ℝ ∧
        energy B (coreInclusion B α) (coreInclusion B β) =
          ∫ x, covectorPair g x (-(hodgeHeat g α.val x)) (asCovector β.val x)
            ∂(riemannianVolumeMeasure I M g)

/-- Data and laws of the minimal form on the actual smooth metric slice. -/
def NativeContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∃ B : CoreMaps g, CoreMapIdentities B ∧ NativeClosability B ∧
    ClosedFormContract B ∧ NativeGreen B

/-- The mathematical and native formulations are supplied together. -/
def WholeContract (g : SmoothRiemannianMetric I M) : Prop :=
  OriginalContract g ∧ NativeContract g

/-- Each exact previously admitted cutoff sequence gives a representative in the minimal domain. -/
def SameCutoffInclusion {a b : ℝ} (g : Icc a b → SmoothRiemannianMetric I M)
    (B : ∀ t, CoreMaps (g t)) (L : C^∞⟮I, M; ℝ⟯) : Prop :=
  DifferentialGeometry.Analysis.UniformSublevelCutoffBounds g L →
    ∀ (t : Icc a b) (α : DifferentialForm I M 1) (C : ℝ),
      0 ≤ C → (∀ x, normSq (g t) α x ≤ C ^ 2) →
      Integrable (formGraphSq (g t) α) (riemannianVolumeMeasure I M (g t)) →
      ∃ (u : graphDomain (B t)) (αc : ℕ → compactForms (I := I) (M := M) 1),
        (∀ n, (αc n).val = multiply (DifferentialGeometry.Analysis.sublevelCutoff L
          ((n : ℝ) + 1)) α) ∧
        Tendsto (fun n => coreInclusion (B t) (αc n)) atTop (𝓝 u) ∧
        Represents (B t) u α ∧
        ∀ n, ‖coreInclusion (B t) (αc n) - u‖ ^ 2 =
          ∫ x, formGraphSq (g t) ((αc n).val - α) x ∂(riemannianVolumeMeasure I M (g t))

/-- The fixed-slice family and its literal downstream inclusion use the same maps. -/
def WholeWithSameCutoffs {a b : ℝ} (g : Icc a b → SmoothRiemannianMetric I M)
    (L : C^∞⟮I, M; ℝ⟯) : Prop :=
  (∀ t, OriginalContract (g t)) ∧
    ∃ B : ∀ t, CoreMaps (g t),
      (∀ t, CoreMapIdentities (B t) ∧ NativeClosability (B t) ∧
        ClosedFormContract (B t) ∧ NativeGreen (B t)) ∧ SameCutoffInclusion g B L

private def alternatingTensor0 {k : ℕ} (α : DifferentialForm I M k) :
    Tensor0SField (I := I) (M := M) ∞ k :=
  ⟨fun x => (α x).toContinuousMultilinearMap, by
    exact @ContMDiff.alternating_bundle_toMultilinear ℝ _ E _ _ H _ I M _ _
      E _ _ H _ I M _ _ E _ _ (TangentSpace I) _
      (normedAddCommGroupTangentSpace I M)
      (normedSpaceTangentSpace I M) (TangentSpace.fiberBundle (I := I) (M := M))
      (TangentSpace.vectorBundle (I := I) (M := M)) ∞ k id (fun x => α x) α.contMDiff⟩

private def alternatingTensor {k : ℕ} (α : DifferentialForm I M k) :
    TensorRSField (I := I) (M := M) ∞ 0 k :=
  (alternatingTensor0 α).toTensorRSField ∞

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem alternatingTensor_apply_one {k : ℕ} (α : DifferentialForm I M k) (x : M) :
    alternatingTensor α x (Tensor0SField.one0 (𝕜 := ℝ) (I := I) (M := M) ∞ x) =
      alternatingTensor0 α x := by
  rw [← TensorRSField.rs0_apply]
  change ((TensorRSField.rs0 (alternatingTensor α)) x) = _
  rw [alternatingTensor, TensorRSField.rs0_toRS0]

private def oneFormOfTensor (T : TensorRSField (I := I) (M := M) ∞ 0 1) :
    DifferentialForm I M 1 :=
  ⟨fun x => ContinuousMultilinearMap.alternatizationCLM ((TensorRSField.rs0 T) x),
    by
      exact @ContMDiff.multilinear_bundle_alternatization ℝ _ E _ _ H _ I M _ _
        E _ _ H _ I M _ _ E _ _ (TangentSpace I) _
        (normedAddCommGroupTangentSpace I M) (normedSpaceTangentSpace I M)
        (TangentSpace.fiberBundle (I := I) (M := M)) (TangentSpace.vectorBundle (I := I) (M := M))
        ∞ 1 id (fun x => TensorRSField.rs0 T x) (TensorRSField.rs0 T).contMDiff⟩

private theorem oneSlot_alternatization
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ℝ) (v : Fin 1 → V) :
    ContinuousMultilinearMap.alternatizationCLM A v = A v := by
  let e := ContinuousMultilinearMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)
  let α := ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (e.symm A)
  have ha : α.toContinuousMultilinearMap = A := e.apply_symm_apply A
  calc
    ContinuousMultilinearMap.alternatizationCLM A v =
        ContinuousMultilinearMap.alternatizationCLM α.toContinuousMultilinearMap v := by rw [ha]
    _ = α v := congrArg (fun β : V [⋀^Fin 1]→L[ℝ] ℝ => β v)
      (ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap α)
    _ = A v := congrArg (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ℝ => B v) ha

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem alternatingTensor_inverse (T : TensorRSField (I := I) (M := M) ∞ 0 1) :
    alternatingTensor (oneFormOfTensor T) = T := by
  calc
    alternatingTensor (oneFormOfTensor T) = (TensorRSField.rs0 T).toTensorRSField ∞ := by
      unfold alternatingTensor
      congr 1
      apply ContMDiffSection.ext
      intro x
      apply ContinuousMultilinearMap.ext
      intro v
      exact oneSlot_alternatization ((TensorRSField.rs0 T) x) v
    _ = T := TensorRSField.toRS0_rs0 T

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem alternatingTensor_eval {k : ℕ} (α : DifferentialForm I M k) (x : M)
    (v : Fin k → TangentSpace I x) : covariantValue (alternatingTensor α x) v = α x v := by
  rw [covariantValue, alternatingTensor_apply_one]
  rfl

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem alternatingTensor_zero_iff {k : ℕ} (α : DifferentialForm I M k) (x : M) :
    alternatingTensor α x = 0 ↔ α x = 0 := by
  constructor
  · intro h
    ext v
    simpa [h, covariantValue] using (alternatingTensor_eval α x v).symm
  · intro h
    apply ContinuousLinearMap.ext
    intro c
    rw [alternatingTensor, Tensor0SField.toRS0_apply]
    change _ • (α x).toContinuousMultilinearMap = _
    rw [h]
    exact smul_zero _

private def includeForm {k : ℕ} (G : SmoothRiemannianMetric I M) :
    compactForms (I := I) (M := M) k →ₗ[ℝ] SmoothCcTensor G 0 k where
  toFun α := {
    toSection := alternatingTensor α.val
    hasCompactSupport := by
      change IsCompact (closure (Function.support _))
      have h : Function.support (fun x : M => TensorRSSpace.toModel (alternatingTensor α.val x)) =
          {x : M | α.val x ≠ 0} := by
        ext x
        apply not_congr
        rw [← TensorRSSpace.toModel_zero (I := I) (x := x)]
        rw [TensorRSSpace.toModel_injective.eq_iff, alternatingTensor_zero_iff]
      rw [h]
      exact α.property }
  map_add' α β := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    change alternatingTensor (α.val + β.val) x v =
      alternatingTensor α.val x v + alternatingTensor β.val x v
    simp only [alternatingTensor, Tensor0SField.toRS0_apply]
    change _ • ((alternatingTensor0 α.val x) + (alternatingTensor0 β.val x)) = _
    exact smul_add _ _ _
  map_smul' c α := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    change alternatingTensor (c • α.val) x v = c • alternatingTensor α.val x v
    simp only [alternatingTensor, Tensor0SField.toRS0_apply]
    change _ • (c • (alternatingTensor0 α.val x)) =
      c • (_ • (alternatingTensor0 α.val x))
    exact smul_comm _ _ _

omit [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem includeForm_injective (G : SmoothRiemannianMetric I M) (k : ℕ) :
    Function.Injective (includeForm (k := k) G) := by
  intro α β h
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro x
  ext v
  have hh := congrArg (fun A : SmoothCcTensor G 0 k => covariantValue (A.toSection x) v) h
  simpa only [includeForm, LinearMap.coe_mk, AddHom.coe_mk, alternatingTensor_eval] using hh

omit [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem includeForm_one_surjective (G : SmoothRiemannianMetric I M) :
    Function.Surjective (includeForm (k := 1) G) := by
  intro T
  let α := oneFormOfTensor T.toSection
  have hα : alternatingTensor α = T.toSection := alternatingTensor_inverse _
  have hSupp : CompactForm 1 α := by
    have heq : {x : M | α x ≠ 0} = Function.support T.toFun := by
      ext x
      apply not_congr
      rw [← alternatingTensor_zero_iff, hα]
      change _ ↔ TensorRSSpace.toModel (T.toSection x) = 0
      rw [← TensorRSSpace.toModel_zero (I := I) (x := x), TensorRSSpace.toModel_injective.eq_iff]
    change IsCompact (closure {x : M | α x ≠ 0})
    rw [heq]
    exact T.hasCompactSupport
  refine ⟨⟨α, hSupp⟩, SmoothCcTensor.ext ?_⟩
  exact hα

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] in
private theorem compactScalar_support (f : compactScalars (I := I) (M := M)) :
    HasCompactSupport (f.val : M → ℝ) := f.property

private def includeScalar (G : SmoothRiemannianMetric I M) :
    compactScalars (I := I) (M := M) →ₗ[ℝ] SmoothCcTensor G 0 0 where
  toFun f := SmoothCcTensor.ofScalar G f.val f.val.contMDiff (compactScalar_support f)
  map_add' f h := by
    apply SmoothCcTensor.ext_scalar0
    rw [SmoothCcTensor.scalar0_ofScalar, SmoothCcTensor.toSection_add, TensorRSField.scalar0_add,
      SmoothCcTensor.scalar0_ofScalar, SmoothCcTensor.scalar0_ofScalar]
    rfl
  map_smul' c f := by
    apply SmoothCcTensor.ext_scalar0
    rw [SmoothCcTensor.scalar0_ofScalar, SmoothCcTensor.toSection_smul, TensorRSField.scalar0_smul,
      SmoothCcTensor.scalar0_ofScalar]
    rfl

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem includeScalar_value (G : SmoothRiemannianMetric I M)
    (f : compactScalars (I := I) (M := M)) :
    TensorRSField.scalar0 (includeScalar G f).toSection = f.val :=
  SmoothCcTensor.scalar0_ofScalar G f.val f.val.contMDiff (compactScalar_support f)

omit [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem includeScalar_bijective (G : SmoothRiemannianMetric I M) :
    Function.Bijective (includeScalar G) := by
  constructor
  · intro f h heq
    apply Subtype.ext
    apply ContMDiffMap.ext
    intro x
    have hh := congrArg (fun S : SmoothCcTensor G 0 0 => TensorRSField.scalar0 S.toSection x) heq
    simpa only [includeScalar_value] using hh
  · intro T
    let f : C^∞⟮I, M; ℝ⟯ := ⟨_, TensorRSField.scalar0_smooth T.toSection⟩
    have hcompact : HasCompactSupport (f : M → ℝ) := by
      apply HasCompactSupport.of_support_subset_isCompact T.hasCompactSupport
      intro x hx
      apply subset_tsupport T.toFun
      rw [Function.mem_support] at hx ⊢
      intro hzero
      apply hx
      change (T.toFun x) (ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => E) (1 : ℝ)) Fin.elim0 = 0
      rw [hzero]
      rfl
    exact ⟨⟨f, hcompact⟩, SmoothCcTensor.ext_scalar0 (includeScalar_value G _)⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem exteriorDerivative_eventually_zero {k : ℕ} (α : DifferentialForm I M k)
    (x : M) (h : ∀ᶠ y in 𝓝 x, α y = 0) : DifferentialForm.exteriorDerivative α x = 0 := by
  let formBundle := Bundle.continuousAlternatingMap ℝ (Fin k) E
    (TangentSpace I : M → Type _) ℝ (Bundle.Trivial M ℝ)
  let e := trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ) formBundle x
  let c := extChartAt I x
  have hc : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have hc' := (continuousAt_extChartAt_symm (I := I) x).tendsto
    rwa [c.left_inv (mem_extChartAt_source x)] at hc'
  have hBase : ∀ᶠ y in 𝓝 (c x), c.symm y ∈ e.baseSet :=
    hc.eventually (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x))
  have hRep : (fun y : E => (e ⟨c.symm y, α (c.symm y)⟩).2) =ᶠ[𝓝 (c x)] fun _ => 0 := by
    filter_upwards [hc.eventually h, hBase] with y hy hb
    change e.linearEquivAt ℝ (c.symm y) hb (α (c.symm y)) = 0
    rw [hy, map_zero]
  have hDer := hRep.extDeriv_eq
  have hzero : extDeriv (fun _ : E => (0 : E [⋀^Fin k]→L[ℝ] ℝ)) (c x) = 0 := by
    change ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (0 : E → E [⋀^Fin k]→L[ℝ] ℝ) (c x)) = 0
    rw [fderiv_zero, Pi.zero_apply]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n := k))
  rw [hzero] at hDer
  have hi : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have hh := DifferentialForm.exteriorDerivative_localRepresentation α (mem_extChartAt_source x) hi
  let e' := trivializationAt (E [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) E
      (TangentSpace I : M → Type _) ℝ (Bundle.Trivial M ℝ)) x
  have hx : x ∈ e'.baseSet := mem_baseSet_trivializationAt _ _ x
  have hcoord : (e' ⟨x, DifferentialForm.exteriorDerivative α x⟩).2 = 0 := by
    rw [DifferentialForm.exteriorDerivative_apply, DifferentialForm.exteriorDerivativeAt]
    exact hh.trans hDer
  apply (e'.linearEquivAt ℝ x hx).injective
  rw [map_zero]
  exact hcoord

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem exteriorDerivative_compact {k : ℕ} (α : DifferentialForm I M k)
    (hα : CompactForm k α) : CompactForm (k + 1) (DifferentialForm.exteriorDerivative α) := by
  unfold CompactForm at hα ⊢
  apply hα.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  have hn : ∀ᶠ y in 𝓝 x, α y = 0 := by
    have hh := isClosed_closure.isOpen_compl.mem_nhds
      (show x ∈ (closure {y : M | α y ≠ 0})ᶜ from h)
    filter_upwards [hh] with y hy
    by_contra hy'
    exact hy (subset_closure hy')
  exact hx (exteriorDerivative_eventually_zero α x hn)

private def compactExterior :
    compactForms (I := I) (M := M) 1 →ₗ[ℝ] compactForms (I := I) (M := M) 2 where
  toFun α := ⟨DifferentialForm.exteriorDerivative α.val, exteriorDerivative_compact _ α.property⟩
  map_add' α β := Subtype.ext (DifferentialForm.exteriorDerivative_add α.val β.val)
  map_smul' c α := Subtype.ext (DifferentialForm.exteriorDerivative_smul c α.val)

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] in
private theorem covector_zero_iff (α : DifferentialForm I M 1) (x : M) :
    asCovector α x = 0 ↔ α x = 0 := by
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)
  change e.symm (α x) = 0 ↔ α x = 0
  constructor
  · intro h
    apply e.symm.injective
    exact h.trans (map_zero e.symm).symm
  · intro h
    exact (congrArg e.symm h).trans (map_zero e.symm)

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem raiseForm_zero (G : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1)
    (x : M) (hx : α x = 0) : raiseForm G α x = 0 := by
  change metricSharp G x (asCovector α x).toLinearMap = 0
  rw [(covector_zero_iff α x).2 hx]
  change metricSharp G x 0 = 0
  rw [metricSharp_def, map_zero]

omit [SigmaCompactSpace M] in
private theorem compactDeltaOne_support (G : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) : HasCompactSupport (deltaOne G α.val) := by
  have h : HasCompactSupport (raiseForm G α.val) := by
    apply HasCompactSupport.of_support_subset_isCompact α.property
    intro x hx
    apply subset_closure
    intro hzero
    exact hx (raiseForm_zero G α.val x hzero)
  have heq : deltaOne G α.val = fun x => -divergenceG G (raiseForm G α.val) x :=
    funext (deltaOne_eq_neg_divergence G α.val)
  rw [heq]
  exact (hasCompactSupport_divergence_g G h).neg

private def compactDeltaScalar (G : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) : compactScalars (I := I) (M := M) :=
  ⟨⟨deltaOne G α.val, by
    obtain ⟨f, hf, _⟩ := deltaOne_smooth_realization G α.val
    exact (funext hf) ▸ f.contMDiff⟩, compactDeltaOne_support G α⟩

omit [SigmaCompactSpace M] in
private theorem deltaOne_smul_const (G : SmoothRiemannianMetric I M)
    (c : ℝ) (α : DifferentialForm I M 1) (x : M) :
    deltaOne G (c • α) x = c • deltaOne G α x := by
  have hc : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => c) := contMDiff_const
  have hraise : raiseForm G (c • α) = smoothSmul (fun _ : M => c) hc (raiseForm G α) := by
    apply ContMDiffSection.ext
    intro y
    change metricSharp G y (asCovector (c • α) y).toLinearMap =
      c • metricSharp G y (asCovector α y).toLinearMap
    have hcv : asCovector (c • α) y = c • asCovector α y := by
      ext v
      simp only [asCovector_apply, smul_apply]
      change (c • (α y : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ)) _ = _
      rw [ContinuousAlternatingMap.smul_apply]
    rw [hcv]
    change metricSharp G y (c • (asCovector α y).toLinearMap) = _
    simp only [metricSharp_def, map_smul]
  rw [deltaOne_eq_neg_divergence, hraise, divergence_g_smoothSmul, tangentSectionAction_const,
    add_zero, deltaOne_eq_neg_divergence, smul_eq_mul, mul_neg]

private def compactDelta (G : SmoothRiemannianMetric I M) :
    compactForms (I := I) (M := M) 1 →ₗ[ℝ] compactScalars (I := I) (M := M) where
  toFun := compactDeltaScalar G
  map_add' α β := by
    apply Subtype.ext
    apply ContMDiffMap.ext
    intro x
    change deltaOne G (α.val + β.val) x = deltaOne G α.val x + deltaOne G β.val x
    have h := deltaOne_sub G (α.val + β.val) β.val x
    rw [add_sub_cancel_right] at h
    linarith
  map_smul' c α := by
    apply Subtype.ext
    apply ContMDiffMap.ext
    intro x
    exact deltaOne_smul_const G c α.val x

private def physicalCoreMaps (G : SmoothRiemannianMetric I M) : CoreMaps G where
  one := includeForm G
  two := includeForm G
  scalar := includeScalar G
  d := compactExterior
  delta := compactDelta G

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem compactComponent_eq {k n : ℕ} (G : SmoothRiemannianMetric I M)
    (x : M) (α : DifferentialForm I M k) (e : Fin n → TangentSpace I x)
    (K : Fin 0 → Fin n) (J : Fin k → Fin n) :
    fiberNormSqComponent G x 0 k (alternatingTensor α x) n e K J =
      α x (fun j => e (J j)) := by
  have hu :
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 0 x).symm
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
          (fun i => G.inner x (e (K i)))) =
        Tensor0SField.one0 (𝕜 := ℝ) (I := I) (M := M) ∞ x := by
    apply ContinuousMultilinearMap.ext
    intro v
    change (∏ i : Fin 0, G.inner x (e (K i)) (v i)) = _
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    exact (Tensor0SField.one0_apply (I := I) (M := M) ∞ x v).symm
  unfold fiberNormSqComponent
  rw [hu]
  exact alternatingTensor_eval α x _

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem fullContraction {k : ℕ} (G : SmoothRiemannianMetric I M) (x : M)
    (α β : DifferentialForm I M k) :
    tensorInnerPointwise G 0 k x (TensorRSSpace.toModel (alternatingTensor α x))
      (TensorRSSpace.toModel (alternatingTensor β x)) =
    ∑ J : Fin k → Fin (Module.finrank ℝ E),
      α x (fun j => smoothOrthoFrame G x (J j) x) *
        β x (fun j => smoothOrthoFrame G x (J j) x) := by
  let e := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame G x i x
  have horth (i j : Fin (Module.finrank ℝ E)) :
      G.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center G x i j
  rw [tensorInnerPointwise_eq_sum_componentS_mul G 0 k x e (smoothOrthoFrameBasis G x)
    rfl (smoothOrthoFrameBasis_apply G x) horth]
  simp only [compactComponent_eq, Fintype.sum_unique, e]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] in
private theorem oneSlot_eval (α : DifferentialForm I M 1) (x : M)
    (v : Fin 1 → TangentSpace I x) : α x v = asCovector α x (v 0) := by
  rw [asCovector_apply]
  congr 1
  funext i
  exact congrArg v (Subsingleton.elim i 0)

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem fullContraction_one (G : SmoothRiemannianMetric I M) (x : M)
    (α β : DifferentialForm I M 1) :
    tensorInnerPointwise G 0 1 x (TensorRSSpace.toModel (alternatingTensor α x))
      (TensorRSSpace.toModel (alternatingTensor β x)) =
    covectorPair G x (asCovector α x) (asCovector β x) := by
  rw [fullContraction, covectorPair_eq_sum]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (Module.finrank ℝ E))) _ _
    (fun J => congrArg₂ (· * ·) (oneSlot_eval α x _) (oneSlot_eval β x _))

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem fullContraction_two (G : SmoothRiemannianMetric I M) (x : M)
    (α β : DifferentialForm I M 2) :
    tensorInnerPointwise G 0 2 x (TensorRSSpace.toModel (alternatingTensor α x))
      (TensorRSSpace.toModel (alternatingTensor β x)) = 2 * twoFormPair G x α β := by
  classical
  rw [fullContraction, twoFormPair, ← mul_assoc]
  norm_num
  let e := finTwoArrowEquiv (Fin (Module.finrank ℝ E))
  let F := fun i j : Fin (Module.finrank ℝ E) =>
    α x ![smoothOrthoFrame G x i x, smoothOrthoFrame G x j x] *
      β x ![smoothOrthoFrame G x i x, smoothOrthoFrame G x j x]
  rw [← Fintype.sum_prod_type (fun ij => F ij.1 ij.2)]
  refine Fintype.sum_equiv e _ _ (fun J => ?_)
  have hv : (fun j => smoothOrthoFrame G x (J j) x) =
      ![smoothOrthoFrame G x (e J).1 x, smoothOrthoFrame G x (e J).2 x] := by
    funext j
    fin_cases j <;> rfl
  simp only [F, hv]

private theorem oneL2_physical (G : SmoothRiemannianMetric I M)
    (α β : compactForms (I := I) (M := M) 1) :
    ⟪oneL2 (physicalCoreMaps G) α, oneL2 (physicalCoreMaps G) β⟫_ℝ =
      ∫ x, covectorPair G x (asCovector α.val x) (asCovector β.val x)
        ∂(riemannianVolumeMeasure I M G) := by
  change ⟪SmoothCcTensor.toL2 (includeForm G α), SmoothCcTensor.toL2 (includeForm G β)⟫_ℝ = _
  rw [SmoothCcTensor.inner_toL2, SmoothCcTensor.inner_def]
  unfold tensorL2Inner
  exact integral_congr_ae (Eventually.of_forall fun x => fullContraction_one G x α.val β.val)

private theorem twoL2_physical (G : SmoothRiemannianMetric I M)
    (α β : compactForms (I := I) (M := M) 2) :
    ⟪twoL2 (physicalCoreMaps G) α, twoL2 (physicalCoreMaps G) β⟫_ℝ =
      ∫ x, twoFormPair G x α.val β.val ∂(riemannianVolumeMeasure I M G) := by
  change ⟪(Real.sqrt 2)⁻¹ • SmoothCcTensor.toL2 (includeForm G α),
    (Real.sqrt 2)⁻¹ • SmoothCcTensor.toL2 (includeForm G β)⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right, SmoothCcTensor.inner_toL2,
    SmoothCcTensor.inner_def]
  unfold tensorL2Inner
  have hi : (∫ x, tensorInnerPointwise G 0 2 x
      ((includeForm G α).toFun x) ((includeForm G β).toFun x)
      ∂(riemannianVolumeMeasure I M G)) =
      ∫ x, 2 * twoFormPair G x α.val β.val ∂(riemannianVolumeMeasure I M G) :=
    integral_congr_ae (Eventually.of_forall fun x => fullContraction_two G x α.val β.val)
  rw [hi, integral_const_mul]
  rw [← mul_assoc, ← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem scalarL2_physical (G : SmoothRiemannianMetric I M)
    (f h : compactScalars (I := I) (M := M)) :
    ⟪scalarL2 (physicalCoreMaps G) f, scalarL2 (physicalCoreMaps G) h⟫_ℝ =
      ∫ x, f.val x * h.val x ∂(riemannianVolumeMeasure I M G) := by
  change ⟪SmoothCcTensor.toL2 (includeScalar G f), SmoothCcTensor.toL2 (includeScalar G h)⟫_ℝ = _
  rw [SmoothCcTensor.inner_toL2, SmoothCcTensor.inner_eq_integral_scalar0_mul G,
    includeScalar_value, includeScalar_value]

private theorem physicalCoreMapIdentities (G : SmoothRiemannianMetric I M) :
    CoreMapIdentities (physicalCoreMaps G) :=
  ⟨fun α x v => (alternatingTensor_eval α.val x v).trans (oneSlot_eval α.val x v),
    fun β x v => alternatingTensor_eval β.val x v,
    fun f x => congrFun (includeScalar_value G f) x,
    fun _ => rfl, fun _ _ => rfl,
    ⟨includeForm_injective G 1, includeForm_one_surjective G⟩, includeScalar_bijective G,
    oneL2_physical G, twoL2_physical G, scalarL2_physical G⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem dFunction_compact (f : compactScalars (I := I) (M := M)) :
    CompactForm 1 (dFunction f.val) := by
  unfold CompactForm
  apply (compactScalar_support f).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have hev : (f.val : M → ℝ) =ᶠ[𝓝 x] (0 : M → ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hn
  have h := hev.mfderiv_eq (I := I) (I' := 𝓘(ℝ))
  have hz : mvfderiv I (f.val : M → ℝ) x = 0 := by
    have hzero : mfderiv I 𝓘(ℝ) (0 : M → ℝ) x = 0 :=
      mfderiv_const (I := I) (I' := 𝓘(ℝ)) (x := x) (c := (0 : ℝ))
    rw [mvfderiv, h, hzero, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
  exact hx ((covector_zero_iff (dFunction f.val) x).1
    ((asCovector_dFunction f.val x).trans hz))

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem deltaTwo_compact (G : SmoothRiemannianMetric I M)
    (β : compactForms (I := I) (M := M) 2) :
    ∃ γ : compactForms (I := I) (M := M) 1, ∀ x, asCovector γ.val x = deltaTwo G β.val x := by
  obtain ⟨γ, hγ⟩ := deltaTwo_smooth_realization G β.val
  refine ⟨⟨γ, ?_⟩, hγ⟩
  change IsCompact (closure {x : M | γ x ≠ 0})
  apply β.property.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  have hev : ∀ᶠ y in 𝓝 x, β.val y = (0 : DifferentialForm I M 2) y := by
    have h := isClosed_closure.isOpen_compl.mem_nhds
      (show x ∈ (closure {y : M | β.val y ≠ 0})ᶜ from hn)
    filter_upwards [h] with y hy
    by_contra hy'
    exact hy (subset_closure hy')
  let D := alternatingCovariantDerivative 2 (LeviCivita G)
  let FB := Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace I : M → Type _)
    ℝ (Bundle.Trivial M ℝ)
  have hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y => (⟨y, β.val y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) FB)) x :=
    (β.val.contMDiff x).mdifferentiableAt (by simp)
  have h0 : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y => (⟨y, (0 : DifferentialForm I M 2) y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) FB)) x :=
    ((0 : DifferentialForm I M 2).contMDiff x).mdifferentiableAt (by simp)
  have h := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hβ h0 univ_mem hev
  have heq : deltaTwo G β.val x = deltaTwo G (0 : DifferentialForm I M 2) x := by
    unfold deltaTwo
    change -(∑ i : Fin (Module.finrank ℝ E), _) = -(∑ i : Fin (Module.finrank ℝ E), _)
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun A => (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
      (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)).symm
      ((A (smoothOrthoFrame G x i x)).curryLeft (smoothOrthoFrame G x i x))) h
  exact hx ((covector_zero_iff γ x).1 ((hγ x).trans (heq.trans (deltaTwo_zero G x))))

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem covectorPair_symm (G : SmoothRiemannianMetric I M) (x : M)
    (a b : Covector (I := I) x) : covectorPair G x a b = covectorPair G x b a := by
  rw [covectorPair_eq_sum, covectorPair_eq_sum]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem twoFormPair_symm (G : SmoothRiemannianMetric I M) (x : M)
    (α β : DifferentialForm I M 2) : twoFormPair G x α β = twoFormPair G x β α := by
  unfold twoFormPair
  congr 1
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_comm _ _))

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem compactCovectorPair_integrable (G : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) (β : DifferentialForm I M 1) :
    Integrable (fun x => covectorPair G x (asCovector α.val x) (asCovector β x))
      (riemannianVolumeMeasure I M G) := by
  have hc : Continuous (fun x => covectorPair G x (asCovector α.val x) (asCovector β x)) :=
    (cotangentCov_pairing_contMDiff (asCovector_contMDiff α.val)
      (raiseForm G β).contMDiff).continuous
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure G hc
  apply HasCompactSupport.of_support_subset_isCompact α.property
  intro x hx
  apply subset_closure
  intro hz
  apply hx
  change covectorPair G x (asCovector α.val x) (asCovector β x) = 0
  simp [covectorPair, (covector_zero_iff α.val x).2 hz]

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem compactTwoFormPair_integrable (G : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 2) (β : DifferentialForm I M 2) :
    Integrable (fun x => twoFormPair G x α.val β) (riemannianVolumeMeasure I M G) := by
  have hpol (x : M) : twoFormPair G x α.val β =
      (1 / 2 : ℝ) * (twoFormPair G x (α.val + β) (α.val + β) -
        twoFormPair G x α.val α.val - twoFormPair G x β β) := by
    unfold twoFormPair
    simp only [DifferentialForm.add_apply, ContinuousAlternatingMap.add_apply,
      add_mul, mul_add, Finset.sum_add_distrib]
    simp only [mul_comm]
    ring
  have hc := ((twoFormPair_self_continuous G (α.val + β)).sub
    (twoFormPair_self_continuous G α.val)).sub (twoFormPair_self_continuous G β)
  have hcont : Continuous (fun x => twoFormPair G x α.val β) := by
    simp_rw [hpol]
    exact continuous_const.mul hc
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure G hcont
  apply HasCompactSupport.of_support_subset_isCompact α.property
  intro x hx
  apply subset_closure
  intro hz
  apply hx
  change twoFormPair G x α.val β = 0
  simp [twoFormPair, hz]

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem compactScalarPair_integrable (G : SmoothRiemannianMetric I M)
    (f : compactScalars (I := I) (M := M)) (h : C^∞⟮I, M; ℝ⟯) :
    Integrable (fun x => f.val x * h x) (riemannianVolumeMeasure I M G) := by
  exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure G
    (f.val.contMDiff.continuous.mul h.contMDiff.continuous) (compactScalar_support f).mul_right

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] in
private theorem compactAsCovector_support (α : compactForms (I := I) (M := M) 1) :
    IsCompact (closure {x : M | asCovector α.val x ≠ 0}) := by
  have h : {x : M | asCovector α.val x ≠ 0} = {x : M | α.val x ≠ 0} := by
    ext x
    exact not_congr (covector_zero_iff α.val x)
  rw [h]
  exact α.property

private theorem compactTwo_adjoint (G : SmoothRiemannianMetric I M)
    (β : compactForms (I := I) (M := M) 2) :
    ∃ γ : compactForms (I := I) (M := M) 1,
      (∀ x, asCovector γ.val x = deltaTwo G β.val x) ∧
      ∀ α : compactForms (I := I) (M := M) 1,
        ⟪twoL2 (physicalCoreMaps G) ((physicalCoreMaps G).d α), twoL2 (physicalCoreMaps G) β⟫_ℝ =
          ⟪oneL2 (physicalCoreMaps G) α, oneL2 (physicalCoreMaps G) γ⟫_ℝ := by
  obtain ⟨γ, hγ⟩ := deltaTwo_compact G β
  refine ⟨γ, hγ, fun α => ?_⟩
  rw [twoL2_physical, oneL2_physical]
  change (∫ x, twoFormPair G x (DifferentialForm.exteriorDerivative α.val) β.val
    ∂(riemannianVolumeMeasure I M G)) = _
  simp_rw [hγ]
  exact integral_twoFormPair_exteriorDerivative_eq G α.val β.val (compactAsCovector_support α)

private theorem compactScalar_adjoint (G : SmoothRiemannianMetric I M)
    (f : compactScalars (I := I) (M := M)) :
    ∃ γ : compactForms (I := I) (M := M) 1, γ.val = dFunction f.val ∧
      ∀ α : compactForms (I := I) (M := M) 1,
        ⟪scalarL2 (physicalCoreMaps G) ((physicalCoreMaps G).delta α),
          scalarL2 (physicalCoreMaps G) f⟫_ℝ =
          ⟪oneL2 (physicalCoreMaps G) α, oneL2 (physicalCoreMaps G) γ⟫_ℝ := by
  let γ : compactForms (I := I) (M := M) 1 := ⟨dFunction f.val, dFunction_compact f⟩
  refine ⟨γ, rfl, fun α => ?_⟩
  rw [scalarL2_physical, oneL2_physical]
  calc
    (∫ x, deltaOne G α.val x * f.val x ∂(riemannianVolumeMeasure I M G)) =
      ∫ x, f.val x * deltaOne G α.val x ∂(riemannianVolumeMeasure I M G) :=
        integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
    _ = ∫ x, covectorPair G x (asCovector (dFunction f.val) x) (asCovector α.val x)
        ∂(riemannianVolumeMeasure I M G) :=
      (integral_covectorPair_dFunction_eq G f.val α.val (compactScalar_support f)).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => covectorPair_symm G x _ _)

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem coreGraph_fst (B : CoreMaps g) (α : compactForms (I := I) (M := M) 1) :
    (coreGraph B α).fst = oneL2 B α := rfl

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem coreGraph_snd_fst (B : CoreMaps g) (α : compactForms (I := I) (M := M) 1) :
    (coreGraph B α).snd.fst = twoL2 B (B.d α) := rfl

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem coreGraph_snd_snd (B : CoreMaps g) (α : compactForms (I := I) (M := M) 1) :
    (coreGraph B α).snd.snd = scalarL2 B (B.delta α) := rfl

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem energy_apply (B : CoreMaps g) (u v : graphDomain B) :
    energy B u v = ⟪derivatives B u, derivatives B v⟫_ℝ := rfl

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem energy_norm (B : CoreMaps g) (u : graphDomain B) :
    energy B u u = ‖derivatives B u‖ ^ 2 :=
  (energy_apply B u u).trans (real_inner_self_eq_norm_sq _)

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem graph_norm (B : CoreMaps g) (u : graphDomain B) :
    ‖u‖ ^ 2 = ‖realize B u‖ ^ 2 + energy B u u := by
  rw [energy_norm]
  exact WithLp.prod_norm_sq_eq_of_L2 u.val

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem realize_core (B : CoreMaps g) (α : compactForms (I := I) (M := M) 1) :
    realize B (coreInclusion B α) = oneL2 B α := rfl

private theorem coreEnergy_eq (G : SmoothRiemannianMetric I M)
    (α β : compactForms (I := I) (M := M) 1) :
    energy (physicalCoreMaps G) (coreInclusion (physicalCoreMaps G) α)
        (coreInclusion (physicalCoreMaps G) β) = coreEnergy G α.val β.val := by
  rw [energy_apply, WithLp.prod_inner_apply]
  change ⟪twoL2 (physicalCoreMaps G) (compactExterior α),
      twoL2 (physicalCoreMaps G) (compactExterior β)⟫_ℝ +
    ⟪scalarL2 (physicalCoreMaps G) (compactDelta G α),
      scalarL2 (physicalCoreMaps G) (compactDelta G β)⟫_ℝ = _
  rw [twoL2_physical, scalarL2_physical]
  exact (integral_add (compactTwoFormPair_integrable G (compactExterior α)
    (DifferentialForm.exteriorDerivative β.val))
    (compactScalarPair_integrable G (compactDelta G α) (compactDelta G β).val)).symm

private theorem coreEnergy_integrable (G : SmoothRiemannianMetric I M)
    (α β : compactForms (I := I) (M := M) 1) :
    Integrable (derivativePair G α.val β.val) (riemannianVolumeMeasure I M G) :=
  (compactTwoFormPair_integrable G (compactExterior α)
    (DifferentialForm.exteriorDerivative β.val)).add
    (compactScalarPair_integrable G (compactDelta G α) (compactDelta G β).val)

private theorem coreNorm_eq (G : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    ‖coreInclusion (physicalCoreMaps G) α‖ ^ 2 =
      ∫ x, formGraphSq G α.val x ∂(riemannianVolumeMeasure I M G) := by
  rw [graph_norm, realize_core, coreEnergy_eq, ← real_inner_self_eq_norm_sq, oneL2_physical]
  rw [coreEnergy, ← integral_add (compactCovectorPair_integrable G α α.val)
    (coreEnergy_integrable G α α)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [derivativePair, formGraphSq, normSq]
    ring

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem graphDomain_closed (B : CoreMaps g) :
    IsClosed (graphDomain B : Set (GraphSpace g)) :=
  (LinearMap.range (coreGraph B)).isClosed_topologicalClosure

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem graphDomain_complete (B : CoreMaps g) : CompleteSpace (graphDomain B) := by
  have := graphDomain_closed B
  infer_instance

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem coreInclusion_dense (B : CoreMaps g) : DenseRange (coreInclusion B) := by
  intro u
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  change u.val ∈ closure (Subtype.val '' Set.range (coreInclusion B))
  rw [← Set.range_comp]
  exact u.property

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem realize_dense (B : CoreMaps g) (hB : Function.Surjective B.one) :
    DenseRange (realize B) := by
  have hd : DenseRange (oneL2 B) := SmoothCcTensor.denseRange_toL2.comp hB.denseRange
    SmoothCcTensor.toL2.continuous
  have hsub : Set.range (oneL2 B) ⊆ Set.range (realize B) := by
    rintro _ ⟨α, rfl⟩
    exact ⟨coreInclusion B α, realize_core B α⟩
  exact Dense.mono hsub hd

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem twoPart_mem_closure (B : CoreMaps g) (u : graphDomain B) :
    (derivatives B u).fst ∈ (LinearMap.range (twoL2 B)).topologicalClosure := by
  let fst := WithLp.fstL 2 ℝ (TensorL2 0 2 g) (TensorL2 0 0 g)
  let snd := WithLp.sndL 2 ℝ (CovectorL2 g) (DerivativeL2 g)
  let p := fst.comp snd
  have hc := (LinearMap.range (twoL2 B)).isClosed_topologicalClosure.preimage p.continuous
  change u.val ∈ p ⁻¹' ((LinearMap.range (twoL2 B)).topologicalClosure : Set _)
  apply closure_minimal _ hc u.property
  rintro _ ⟨α, rfl⟩
  exact (LinearMap.range (twoL2 B)).le_topologicalClosure (LinearMap.mem_range_self _ (B.d α))

private theorem graphTwoPair (G : SmoothRiemannianMetric I M)
    (u : graphDomain (physicalCoreMaps G)) (β : compactForms (I := I) (M := M) 2) :
    ∃ γ : compactForms (I := I) (M := M) 1,
      ⟪(derivatives (physicalCoreMaps G) u).fst, twoL2 (physicalCoreMaps G) β⟫_ℝ =
        ⟪realize (physicalCoreMaps G) u, oneL2 (physicalCoreMaps G) γ⟫_ℝ := by
  let B := physicalCoreMaps G
  obtain ⟨γ, _, hγ⟩ := compactTwo_adjoint G β
  refine ⟨γ, ?_⟩
  let s : Set (GraphSpace G) := {p |
    ⟪p.snd.fst, twoL2 B β⟫_ℝ = ⟪p.fst, oneL2 B γ⟫_ℝ}
  have hfst : Continuous fun p : GraphSpace G => p.fst := (WithLp.fstL 2 ℝ _ _).continuous
  have hsnd : Continuous fun p : GraphSpace G => p.snd.fst :=
    ((WithLp.fstL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)).continuous
  have hc : IsClosed s := isClosed_eq (hsnd.inner continuous_const) (hfst.inner continuous_const)
  have hsub : Set.range (coreGraph B) ⊆ s := by
    rintro _ ⟨α, rfl⟩
    change ⟪(coreGraph B α).snd.fst, twoL2 B β⟫_ℝ = ⟪(coreGraph B α).fst, oneL2 B γ⟫_ℝ
    rw [coreGraph_snd_fst, coreGraph_fst]
    exact hγ α
  exact closure_minimal hsub hc u.property

private theorem graphScalarPair (G : SmoothRiemannianMetric I M)
    (u : graphDomain (physicalCoreMaps G)) (f : compactScalars (I := I) (M := M)) :
    ∃ γ : compactForms (I := I) (M := M) 1,
      ⟪(derivatives (physicalCoreMaps G) u).snd, scalarL2 (physicalCoreMaps G) f⟫_ℝ =
        ⟪realize (physicalCoreMaps G) u, oneL2 (physicalCoreMaps G) γ⟫_ℝ := by
  let B := physicalCoreMaps G
  obtain ⟨γ, _, hγ⟩ := compactScalar_adjoint G f
  refine ⟨γ, ?_⟩
  let s : Set (GraphSpace G) := {p |
    ⟪p.snd.snd, scalarL2 B f⟫_ℝ = ⟪p.fst, oneL2 B γ⟫_ℝ}
  have hfst : Continuous fun p : GraphSpace G => p.fst := (WithLp.fstL 2 ℝ _ _).continuous
  have hsnd : Continuous fun p : GraphSpace G => p.snd.snd :=
    ((WithLp.sndL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)).continuous
  have hc : IsClosed s := isClosed_eq (hsnd.inner continuous_const) (hfst.inner continuous_const)
  have hsub : Set.range (coreGraph B) ⊆ s := by
    rintro _ ⟨α, rfl⟩
    change ⟪(coreGraph B α).snd.snd, scalarL2 B f⟫_ℝ = ⟪(coreGraph B α).fst, oneL2 B γ⟫_ℝ
    rw [coreGraph_snd_snd, coreGraph_fst]
    exact hγ α
  exact closure_minimal hsub hc u.property

private theorem zero_on_closed_tests {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup F] [Module ℝ F] (T : F →ₗ[ℝ] V) (v : V)
    (hv : v ∈ (LinearMap.range T).topologicalClosure) (h : ∀ f, ⟪v, T f⟫_ℝ = 0) :
    v = 0 := by
  have hc : IsClosed {w : V | ⟪v, w⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hd : Set.range T ⊆ {w : V | ⟪v, w⟫_ℝ = 0} := by
    rintro _ ⟨f, rfl⟩
    exact h f
  exact (@inner_self_eq_zero ℝ V _ _ _ v).1 (closure_minimal hd hc hv)

private theorem realize_injective (G : SmoothRiemannianMetric I M) :
    Function.Injective (realize (physicalCoreMaps G)) := by
  let B := physicalCoreMaps G
  apply (realize B).toLinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hz : realize B u = 0 := hu
  have h2 : (derivatives B u).fst = 0 := by
    apply zero_on_closed_tests (twoL2 B) _ (twoPart_mem_closure B u)
    intro β
    obtain ⟨γ, hγ⟩ := graphTwoPair G u β
    exact hγ.trans (by rw [hz, inner_zero_left])
  have h0 : (derivatives B u).snd = 0 := by
    have hd : DenseRange (scalarL2 B) := SmoothCcTensor.denseRange_toL2.comp
      (includeScalar_bijective G).2.denseRange SmoothCcTensor.toL2.continuous
    apply zero_on_closed_tests (scalarL2 B) _ (hd _)
    intro f
    obtain ⟨γ, hγ⟩ := graphScalarPair G u f
    exact hγ.trans (by rw [hz, inner_zero_left])
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  apply Prod.ext
  · exact hz
  · apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    exact Prod.ext h2 h0

private theorem coreRepresents (G : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    Represents (physicalCoreMaps G) (coreInclusion (physicalCoreMaps G) α) α.val := by
  exact ⟨oneL2_physical G α, twoL2_physical G (compactExterior α),
    scalarL2_physical G (compactDelta G α)⟩

private theorem nativeClosability (G : SmoothRiemannianMetric I M) :
    NativeClosability (physicalCoreMaps G) := by
  let B := physicalCoreMaps G
  intro α hfirst hc
  let a : ℕ → graphDomain B := fun n => coreInclusion B (α n)
  let d : ℕ → DerivativeL2 G := fun n => derivatives B (a n)
  have hd : CauchySeq d := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N, hN⟩ := hc (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have he : ‖d m - d n‖ ^ 2 =
        coreEnergy G ((α m - α n).val) ((α m - α n).val) := by
      change ‖derivatives B (coreInclusion B (α m)) -
        derivatives B (coreInclusion B (α n))‖ ^ 2 = _
      rw [← (derivatives B).map_sub, ← (coreInclusion B).map_sub, ← energy_norm, coreEnergy_eq]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 (he ▸ hN m hm n hn)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hd
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (CovectorL2 G) (DerivativeL2 G)).symm
  let w : GraphSpace G := e (0, v)
  have hw : Tendsto (fun n => (a n).val) atTop (𝓝 w) := by
    exact (e.continuous.tendsto _).comp (hfirst.prodMk_nhds hv)
  have hmem : w ∈ graphDomain B := (graphDomain_closed B).mem_of_tendsto hw
    (Eventually.of_forall fun n => (a n).property)
  let u : graphDomain B := ⟨w, hmem⟩
  have hu : u = 0 := realize_injective G (by
    change (e (0, v)).fst = (realize B) 0
    exact ((realize B).map_zero).symm)
  have hv0 : v = 0 := by
    have he := congrArg (derivatives B) hu
    rw [(derivatives B).map_zero] at he
    exact he
  subst v
  have ht := hv.norm.pow 2
  rw [norm_zero, zero_pow (by decide : 2 ≠ 0)] at ht
  convert ht using 1
  funext n
  exact (coreEnergy_eq G (α n) (α n)).symm.trans (energy_norm B (a n))

private theorem originalClosability (G : SmoothRiemannianMetric I M) : OriginalClosability G := by
  intro α hfirst hc
  let B := physicalCoreMaps G
  apply nativeClosability G α _ hc
  have hnorm (n : ℕ) : ‖oneL2 B (α n)‖ ^ 2 =
      ∫ x, normSq G (α n).val x ∂(riemannianVolumeMeasure I M G) :=
    (real_inner_self_eq_norm_sq _).symm.trans (oneL2_physical G (α n) (α n))
  have ht := hfirst.sqrt
  simp only [Real.sqrt_zero, ← hnorm, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using ht)

private theorem physicalClosedForm (G : SmoothRiemannianMetric I M) :
    ClosedFormContract (physicalCoreMaps G) := by
  let B := physicalCoreMaps G
  let _ := graphDomain_complete B
  refine ⟨inferInstance, coreInclusion_dense B, realize_injective G,
    realize_dense B (includeForm_one_surjective G), twoPart_mem_closure B,
    fun α => ⟨realize_core B α, coreRepresents G α⟩, coreNorm_eq G, ?_, ?_,
    fun u => (graph_norm B u).symm, coreEnergy_eq G, ?_⟩
  · intro u v
    rw [energy_apply, energy_apply]
    exact real_inner_comm _ _
  · intro u
    rw [energy_norm]
    positivity
  · intro a u hc hu
    have hC : CauchySeq a := Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := hc (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1
        (by rw [graph_norm]; exact hN m hm n hn)
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hC
    exact ⟨v, tendsto_nhds_unique ((realize B).continuous.continuousAt.tendsto.comp hv) hu, hv⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] in
private theorem asCovector_add (α β : DifferentialForm I M 1) (x : M) :
    asCovector (α + β) x = asCovector α x + asCovector β x := by
  ext v
  simp only [asCovector_apply, DifferentialForm.add_apply, ContinuousAlternatingMap.add_apply,
    add_apply]

private theorem physicalNativeGreen (G : SmoothRiemannianMetric I M) :
    NativeGreen (physicalCoreMaps G) := by
  let B := physicalCoreMaps G
  intro α
  obtain ⟨γ₂, hγ₂, hpair₂⟩ := compactTwo_adjoint G (B.d α)
  obtain ⟨γ₀, hγ₀, hpair₀⟩ := compactScalar_adjoint G (B.delta α)
  let γ := γ₀ + γ₂
  have hγ (x : M) : asCovector γ.val x = -(hodgeHeat G α.val x) := by
    obtain ⟨f, hf, hheat⟩ := deltaOne_smooth_realization G α.val
    have hfun : (B.delta α).val = f := ContMDiffMap.ext fun x => (hf x).symm
    change asCovector (γ₀.val + γ₂.val) x = _
    rw [asCovector_add, hγ₀, hγ₂, hheat, neg_neg, hfun]
    rfl
  refine ⟨γ, hγ, fun β => ?_⟩
  have he : energy B (coreInclusion B α) (coreInclusion B β) = ⟪oneL2 B γ, oneL2 B β⟫_ℝ := by
    rw [energy_apply, WithLp.prod_inner_apply]
    change ⟪twoL2 B (B.d α), twoL2 B (B.d β)⟫_ℝ +
        ⟪scalarL2 B (B.delta α), scalarL2 B (B.delta β)⟫_ℝ =
      ⟪oneL2 B (γ₀ + γ₂), oneL2 B β⟫_ℝ
    rw [map_add, inner_add_left, real_inner_comm (twoL2 B (B.d β)) (twoL2 B (B.d α)),
      real_inner_comm (scalarL2 B (B.delta β)) (scalarL2 B (B.delta α)), hpair₂ β, hpair₀ β]
    rw [real_inner_comm (oneL2 B γ₂), real_inner_comm (oneL2 B γ₀), add_comm]
  refine ⟨he, he.trans ?_⟩
  rw [oneL2_physical]
  simp_rw [hγ]

private theorem physicalOriginalGreen (G : SmoothRiemannianMetric I M) :
    OriginalGreen G := by
  intro α β
  obtain ⟨γ, hγ, he⟩ := physicalNativeGreen G α
  refine ⟨coreEnergy_integrable G α β, ?_, (coreEnergy_eq G α β).symm.trans (he β).2⟩
  simp_rw [← hγ]
  exact compactCovectorPair_integrable G γ β.val

/-- The compact smooth Hodge form closes on the actual covectors at a fixed smooth metric. -/
theorem physicalMinimalHodgeForm (G : SmoothRiemannianMetric I M) : WholeContract G :=
  ⟨⟨originalClosability G, physicalOriginalGreen G⟩,
    ⟨physicalCoreMaps G, physicalCoreMapIdentities G, nativeClosability G, physicalClosedForm G,
      physicalNativeGreen G⟩⟩

private abbrev JetSlots (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Fin (Module.finrank ℝ E) ⊕ ((Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) ⊕ Unit)

private def pointwiseJet (G : SmoothRiemannianMetric I M) (x : M)
    (α : DifferentialForm I M 1) : EuclideanSpace ℝ (JetSlots E) :=
  WithLp.toLp 2 (Sum.elim
    (fun i => asCovector α x (smoothOrthoFrame G x i x))
    (Sum.elim (fun ij => (Real.sqrt 2)⁻¹ *
      DifferentialForm.exteriorDerivative α x
        ![smoothOrthoFrame G x ij.1 x, smoothOrthoFrame G x ij.2 x])
      (fun _ => deltaOne G α x)))

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem pointwiseJet_norm_sq (G : SmoothRiemannianMetric I M) (x : M)
    (α : DifferentialForm I M 1) : ‖pointwiseJet G x α‖ ^ 2 = formGraphSq G α x := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, formGraphSq, normSq, covectorPair_eq_sum, twoFormPair]
  simp only [pointwiseJet, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Finset.mul_sum,
    Fintype.sum_unique (fun _ : Unit => _)]
  simp only [pow_two, one_div]
  ring

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem pointwiseJet_sub (G : SmoothRiemannianMetric I M) (x : M)
    (α β : DifferentialForm I M 1) :
    pointwiseJet G x (α - β) = pointwiseJet G x α - pointwiseJet G x β := by
  ext j
  rcases j with i | (ij | scalar)
  · simp only [pointwiseJet, PiLp.toLp_apply, PiLp.sub_apply, Sum.elim_inl, asCovector_sub,
      sub_apply]
  · simp only [pointwiseJet, PiLp.toLp_apply, PiLp.sub_apply, Sum.elim_inr, Sum.elim_inl,
      exteriorDerivative_sub_one, DifferentialForm.sub_apply, neg_one_smul,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply]
    ring
  · simp only [pointwiseJet, PiLp.toLp_apply, PiLp.sub_apply, Sum.elim_inr, deltaOne_sub]

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem pointwiseJet_norm (G : SmoothRiemannianMetric I M) (x : M)
    (α : DifferentialForm I M 1) :
    ‖pointwiseJet G x α‖ = Real.sqrt (formGraphSq G α x) := by
  rw [← pointwiseJet_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private def physicalGraphNorm (G : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) : ℝ :=
  Real.sqrt (∫ x, formGraphSq G α x ∂(riemannianVolumeMeasure I M G))

private theorem rootGraph_memLp (G : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1)
    (h : Integrable (formGraphSq G α) (riemannianVolumeMeasure I M G)) :
    MemLp (fun x => Real.sqrt (formGraphSq G α x)) 2 (riemannianVolumeMeasure I M G) := by
  apply (memLp_two_iff_integrable_sq ((formGraphSq_continuous G α).sqrt.aestronglyMeasurable)).2
  simpa only [Real.sq_sqrt (formGraphSq_nonneg G α _)] using h

private theorem formGraphSq_sub_integrable (G : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1)
    (hα : Integrable (formGraphSq G α) (riemannianVolumeMeasure I M G))
    (hβ : Integrable (formGraphSq G β) (riemannianVolumeMeasure I M G)) :
    Integrable (formGraphSq G (α - β)) (riemannianVolumeMeasure I M G) := by
  apply ((hα.add hβ).const_mul 2).mono' (formGraphSq_continuous G _).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    change ‖formGraphSq G (α - β) x‖ ≤ 2 * (formGraphSq G α x + formGraphSq G β x)
    rw [Real.norm_of_nonneg (formGraphSq_nonneg G _ x), ← pointwiseJet_norm_sq,
      pointwiseJet_sub, ← pointwiseJet_norm_sq G x α, ← pointwiseJet_norm_sq G x β]
    have ht := norm_sub_le (pointwiseJet G x α) (pointwiseJet G x β)
    have hs := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 ht
    nlinarith [sq_nonneg (‖pointwiseJet G x α‖ - ‖pointwiseJet G x β‖)]

private theorem sqrtGraph_product_bound (G : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1)
    (hα : Integrable (formGraphSq G α) (riemannianVolumeMeasure I M G))
    (hβ : Integrable (formGraphSq G β) (riemannianVolumeMeasure I M G)) :
    (∫ x, Real.sqrt (formGraphSq G α x) * Real.sqrt (formGraphSq G β x)
      ∂(riemannianVolumeMeasure I M G)) ≤ physicalGraphNorm G α * physicalGraphNorm G β := by
  have hmα := rootGraph_memLp G α hα
  have hmβ := rootGraph_memLp G β hβ
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := riemannianVolumeMeasure I M G)
    Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => Real.sqrt_nonneg (formGraphSq G α x))
    (Eventually.of_forall fun x => Real.sqrt_nonneg (formGraphSq G β x))
    (by simpa using hmα) (by simpa using hmβ)
  have hs (γ : DifferentialForm I M 1) (x : M) :
      (Real.sqrt (formGraphSq G γ x)) ^ (2 : ℝ) = formGraphSq G γ x := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
      Real.sq_sqrt (formGraphSq_nonneg G γ x)]
  simp_rw [hs] at h
  unfold physicalGraphNorm
  norm_num [Real.sqrt_eq_rpow] at h ⊢
  exact h

private theorem physicalGraphNorm_sub_le (G : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1)
    (hα : Integrable (formGraphSq G α) (riemannianVolumeMeasure I M G))
    (hβ : Integrable (formGraphSq G β) (riemannianVolumeMeasure I M G)) :
    physicalGraphNorm G (α - β) ≤ physicalGraphNorm G α + physicalGraphNorm G β := by
  let μ := riemannianVolumeMeasure I M G
  let A := fun x => Real.sqrt (formGraphSq G α x)
  let B := fun x => Real.sqrt (formGraphSq G β x)
  have hA : MemLp A 2 μ := rootGraph_memLp G α hα
  have hB : MemLp B 2 μ := rootGraph_memLp G β hβ
  have hAB : Integrable (fun x => A x * B x) μ := hA.integrable_mul hB
  have hi := formGraphSq_sub_integrable G α β hα hβ
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).1
  rw [Real.sq_sqrt (integral_nonneg (formGraphSq_nonneg G _))]
  have hp : (∫ x, formGraphSq G (α - β) x ∂μ) ≤
      ∫ x, (formGraphSq G α x + formGraphSq G β x) + 2 * (A x * B x) ∂μ := by
    apply integral_mono hi ((hα.add hβ).add (hAB.const_mul 2))
    intro x
    rw [← pointwiseJet_norm_sq, pointwiseJet_sub]
    have ht := norm_sub_le (pointwiseJet G x α) (pointwiseJet G x β)
    rw [pointwiseJet_norm, pointwiseJet_norm] at ht
    have hs :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 ht
    change ‖pointwiseJet G x α - pointwiseJet G x β‖ ^ 2 ≤
      formGraphSq G α x + formGraphSq G β x + 2 * (A x * B x)
    change _ ≤ (A x + B x) ^ 2 at hs
    have ha : A x ^ 2 = formGraphSq G α x := Real.sq_sqrt (formGraphSq_nonneg G α x)
    have hb : B x ^ 2 = formGraphSq G β x := Real.sq_sqrt (formGraphSq_nonneg G β x)
    nlinarith
  change (∫ x, formGraphSq G (α - β) x ∂μ) ≤
    ∫ x, (formGraphSq G α + formGraphSq G β) x + 2 * (A x * B x) ∂μ at hp
  have hh : (∫ x, (formGraphSq G α + formGraphSq G β) x ∂μ) =
      (∫ x, formGraphSq G α x ∂μ) + ∫ x, formGraphSq G β x ∂μ :=
    integral_add hα hβ
  rw [integral_add (hα.add hβ) (hAB.const_mul 2), hh, integral_const_mul] at hp
  have hbound := sqrtGraph_product_bound G α β hα hβ
  unfold physicalGraphNorm at hbound
  nlinarith [Real.sq_sqrt (integral_nonneg (μ := μ) (formGraphSq_nonneg G α)),
    Real.sq_sqrt (integral_nonneg (μ := μ) (formGraphSq_nonneg G β))]

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem covectorPair_error_bound (G : SmoothRiemannianMetric I M) (x : M)
    (α β : DifferentialForm I M 1) :
    |covectorPair G x (asCovector α x) (asCovector β x)| ≤
      Real.sqrt (formGraphSq G α x) * Real.sqrt (formGraphSq G β x) := by
  let f (i : Fin (Module.finrank ℝ E)) := asCovector α x (smoothOrthoFrame G x i x)
  let h (i : Fin (Module.finrank ℝ E)) := asCovector β x (smoothOrthoFrame G x i x)
  rw [covectorPair_eq_sum]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).1
  rw [sq_abs, mul_pow, Real.sq_sqrt (formGraphSq_nonneg G α x),
    Real.sq_sqrt (formGraphSq_nonneg G β x)]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f h).trans ?_
  have h₀ (γ : DifferentialForm I M 1) : normSq G γ x ≤ formGraphSq G γ x := by
    unfold formGraphSq
    have h₂ := twoFormPair_self_nonneg G (DifferentialForm.exteriorDerivative γ) x
    nlinarith [sq_nonneg (deltaOne G γ x)]
  have hf : (∑ i, f i ^ 2) = normSq G α x := by
    rw [normSq, covectorPair_eq_sum]
    simp only [f, pow_two]
  have hh : (∑ i, h i ^ 2) = normSq G β x := by
    rw [normSq, covectorPair_eq_sum]
    simp only [h, pow_two]
  rw [hf, hh]
  exact mul_le_mul (h₀ α) (h₀ β) (covectorPair_self_nonneg G x _) (formGraphSq_nonneg G α x)

private theorem sqrt_compactGraph_integrable (G : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    Integrable (formGraphSq G α.val) (riemannianVolumeMeasure I M G) := by
  have he : formGraphSq G α.val =
      fun x => covectorPair G x (asCovector α.val x) (asCovector α.val x) +
        derivativePair G α.val α.val x := by
    funext x
    unfold formGraphSq normSq derivativePair
    ring
  rw [he]
  exact (compactCovectorPair_integrable G α α.val).add (coreEnergy_integrable G α α)

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem derivative_graph_domination (G : SmoothRiemannianMetric I M) (x : M)
    (α : DifferentialForm I M 1) :
    twoFormPair G x (DifferentialForm.exteriorDerivative α) (DifferentialForm.exteriorDerivative α)
      ≤ formGraphSq G α x :=
  (le_add_of_nonneg_left (covectorPair_self_nonneg G x _)).trans
    (le_add_of_nonneg_right (sq_nonneg _))

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem delta_graph_domination (G : SmoothRiemannianMetric I M) (x : M)
    (α : DifferentialForm I M 1) :
    (deltaOne G α x) ^ 2 ≤ formGraphSq G α x :=
  le_add_of_nonneg_left (add_nonneg (covectorPair_self_nonneg G x _)
    (twoFormPair_self_nonneg G (DifferentialForm.exteriorDerivative α) x))

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem twoFormPair_sq_bound (G : SmoothRiemannianMetric I M) (x : M)
    (α β : DifferentialForm I M 2) : twoFormPair G x α β ^ 2 ≤
    twoFormPair G x α α * twoFormPair G x β β := by
  let U := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame G x i x
  let f := fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) => α x ![U ij.1, U ij.2]
  let h := fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) => β x ![U ij.1, U ij.2]
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
  unfold twoFormPair
  simp only [f, h, U, pow_two] at hh
  nlinarith

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem scalarForm_error_bound (G : SmoothRiemannianMetric I M) (x : M)
    (α : DifferentialForm I M 1) (f : ℝ) :
    |deltaOne G α x * f| ≤ Real.sqrt (formGraphSq G α x) * |f| := by
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  rw [sq_abs, Real.sq_sqrt (formGraphSq_nonneg G α x)]
  exact delta_graph_domination G x α

private theorem physicalIntegral_test_limit (G : SmoothRiemannianMetric I M)
    (α : ℕ → DifferentialForm I M 1) (F : ℕ → M → ℝ) (f q : M → ℝ)
    (hα : ∀ n, Integrable (formGraphSq G (α n)) (riemannianVolumeMeasure I M G))
    (h0 : Tendsto (fun n => physicalGraphNorm G (α n)) atTop (𝓝 0))
    (hF : ∀ n, Integrable (F n) (riemannianVolumeMeasure I M G))
    (hf : Integrable f (riemannianVolumeMeasure I M G))
    (hq : MemLp q 2 (riemannianVolumeMeasure I M G))
    (hq₀ : ∀ x, 0 ≤ q x)
    (h : ∀ n x, |F n x - f x| ≤ Real.sqrt (formGraphSq G (α n) x) * q x) :
    Tendsto (fun n => ∫ x, F n x ∂(riemannianVolumeMeasure I M G)) atTop
      (𝓝 (∫ x, f x ∂(riemannianVolumeMeasure I M G))) := by
  let μ := riemannianVolumeMeasure I M G
  let Q := Real.sqrt (∫ x, q x ^ 2 ∂μ)
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using h0.mul_const Q)
    (fun _ => norm_nonneg _)
  intro n
  have hA := rootGraph_memLp G (α n) (hα n)
  change ‖(∫ x, F n x ∂μ) - (∫ x, f x ∂μ)‖ ≤ physicalGraphNorm G (α n) * Q
  rw [Real.norm_eq_abs, ← integral_sub (hF n) hf]
  refine (abs_integral_le_integral_abs).trans
    ((integral_mono ((hF n).sub hf).abs (hA.integrable_mul hq) (h n)).trans ?_)
  have hb := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => Real.sqrt_nonneg (formGraphSq G (α n) x))
    (Eventually.of_forall hq₀) (by simpa using hA) (by simpa using hq)
  have hs (x : M) : (Real.sqrt (formGraphSq G (α n) x)) ^ (2 : ℝ) = formGraphSq G (α n) x := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
      Real.sq_sqrt (formGraphSq_nonneg G (α n) x)]
  simp_rw [hs] at hb
  unfold physicalGraphNorm Q
  norm_num [Real.sqrt_eq_rpow, Real.rpow_natCast] at hb ⊢
  exact hb

private theorem covectorTest_limit (G : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (a : ℕ → compactForms (I := I) (M := M) 1)
    (hι : ∀ n, Integrable (formGraphSq G ((a n).val - α)) (riemannianVolumeMeasure I M G))
    (h0 : Tendsto (fun n => physicalGraphNorm G ((a n).val - α)) atTop (𝓝 0))
    (β : compactForms (I := I) (M := M) 1) :
    Tendsto (fun n => ∫ x, covectorPair G x (asCovector (a n).val x) (asCovector β.val x)
      ∂(riemannianVolumeMeasure I M G)) atTop
      (𝓝 (∫ x, covectorPair G x (asCovector α x) (asCovector β.val x)
        ∂(riemannianVolumeMeasure I M G))) := by
  have hf : Integrable (fun x => covectorPair G x (asCovector α x) (asCovector β.val x))
      (riemannianVolumeMeasure I M G) := by
    simp_rw [covectorPair_symm G _ (asCovector α _)]
    exact compactCovectorPair_integrable G β α
  apply physicalIntegral_test_limit G (fun n => (a n).val - α) _ _ _ hι h0
    (fun n => compactCovectorPair_integrable G (a n) β.val) hf
    (rootGraph_memLp G β.val (sqrt_compactGraph_integrable G β)) (fun _ => Real.sqrt_nonneg _)
  intro n x
  have he : covectorPair G x (asCovector ((a n).val - α) x) (asCovector β.val x) =
      covectorPair G x (asCovector (a n).val x) (asCovector β.val x) -
        covectorPair G x (asCovector α x) (asCovector β.val x) := by
    rw [asCovector_sub]
    simp only [covectorPair, sub_apply]
  rw [← he]
  exact covectorPair_error_bound G x _ β.val

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem compactTwoTest_memLp (G : SmoothRiemannianMetric I M)
    (β : compactForms (I := I) (M := M) 2) :
    MemLp (fun x => Real.sqrt (twoFormPair G x β.val β.val)) 2 (riemannianVolumeMeasure I M G) := by
  apply (memLp_two_iff_integrable_sq
    ((twoFormPair_self_continuous G β.val).sqrt.aestronglyMeasurable)).2
  simpa only [Real.sq_sqrt (twoFormPair_self_nonneg G β.val _)] using
    compactTwoFormPair_integrable G β β.val

private theorem twoTest_limit (G : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (a : ℕ → compactForms (I := I) (M := M) 1)
    (hι : ∀ n, Integrable (formGraphSq G ((a n).val - α)) (riemannianVolumeMeasure I M G))
    (h0 : Tendsto (fun n => physicalGraphNorm G ((a n).val - α)) atTop (𝓝 0))
    (β : compactForms (I := I) (M := M) 2) :
    Tendsto (fun n => ∫ x, twoFormPair G x (DifferentialForm.exteriorDerivative (a n).val) β.val
      ∂(riemannianVolumeMeasure I M G)) atTop
      (𝓝 (∫ x, twoFormPair G x (DifferentialForm.exteriorDerivative α) β.val
        ∂(riemannianVolumeMeasure I M G))) := by
  have hf : Integrable (fun x => twoFormPair G x (DifferentialForm.exteriorDerivative α) β.val)
      (riemannianVolumeMeasure I M G) := by
    simp_rw [twoFormPair_symm G _ (DifferentialForm.exteriorDerivative α)]
    exact compactTwoFormPair_integrable G β (DifferentialForm.exteriorDerivative α)
  apply physicalIntegral_test_limit G (fun n => (a n).val - α) _ _ _ hι h0
    (fun n => compactTwoFormPair_integrable G (compactExterior (a n)) β.val) hf
    (compactTwoTest_memLp G β) (fun _ => Real.sqrt_nonneg _)
  intro n x
  have he :
      twoFormPair G x (DifferentialForm.exteriorDerivative ((a n).val - α)) β.val =
      twoFormPair G x (DifferentialForm.exteriorDerivative (a n).val) β.val -
        twoFormPair G x (DifferentialForm.exteriorDerivative α) β.val := by
    rw [exteriorDerivative_sub_one]
    simp only [twoFormPair, DifferentialForm.sub_apply, neg_one_smul,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply, add_mul,
      neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  change |twoFormPair G x (DifferentialForm.exteriorDerivative (a n).val) β.val -
    twoFormPair G x (DifferentialForm.exteriorDerivative α) β.val| ≤ _
  rw [← he]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).1
  rw [sq_abs, mul_pow, Real.sq_sqrt (formGraphSq_nonneg G _ x),
    Real.sq_sqrt (twoFormPair_self_nonneg G β.val x)]
  exact (twoFormPair_sq_bound G x _ _).trans
    (mul_le_mul_of_nonneg_right (derivative_graph_domination G x _)
      (twoFormPair_self_nonneg G β.val x))

private theorem scalarTest_limit (G : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (a : ℕ → compactForms (I := I) (M := M) 1)
    (hι : ∀ n, Integrable (formGraphSq G ((a n).val - α)) (riemannianVolumeMeasure I M G))
    (h0 : Tendsto (fun n => physicalGraphNorm G ((a n).val - α)) atTop (𝓝 0))
    (f : compactScalars (I := I) (M := M)) :
    Tendsto (fun n => ∫ x, deltaOne G (a n).val x * f.val x
      ∂(riemannianVolumeMeasure I M G)) atTop
      (𝓝 (∫ x, deltaOne G α x * f.val x ∂(riemannianVolumeMeasure I M G))) := by
  obtain ⟨fα, hfα, _⟩ := deltaOne_smooth_realization G α
  have hf : Integrable (fun x => deltaOne G α x * f.val x) (riemannianVolumeMeasure I M G) := by
    simp_rw [← hfα, mul_comm (fα _)]
    exact compactScalarPair_integrable G f fα
  have hm : MemLp (fun x => |f.val x|) 2 (riemannianVolumeMeasure I M G) := by
    apply (memLp_two_iff_integrable_sq f.val.contMDiff.continuous.abs.aestronglyMeasurable).2
    rw [show (fun x => |f.val x| ^ 2) = (fun x => f.val x * f.val x) from
      funext fun x => (sq_abs (f.val x)).trans (pow_two (f.val x))]
    exact compactScalarPair_integrable G f f.val
  apply physicalIntegral_test_limit G (fun n => (a n).val - α) _ _ _ hι h0
    (fun n => compactScalarPair_integrable G (compactDelta G (a n)) f.val) hf hm
    (fun _ => abs_nonneg _)
  intro n x
  change |deltaOne G (a n).val x * f.val x - deltaOne G α x * f.val x| ≤ _
  rw [← sub_mul, ← deltaOne_sub]
  exact scalarForm_error_bound G x _ (f.val x)

private theorem physicalGraphNorm_core (G : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    physicalGraphNorm G α.val = ‖coreInclusion (physicalCoreMaps G) α‖ := by
  unfold physicalGraphNorm
  rw [← coreNorm_eq, Real.sqrt_sq (norm_nonneg _)]

private theorem coreSequence_represents (G : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (a : ℕ → compactForms (I := I) (M := M) 1)
    (u : graphDomain (physicalCoreMaps G))
    (hu : Tendsto (fun n => coreInclusion (physicalCoreMaps G) (a n)) atTop (𝓝 u))
    (hι : ∀ n, Integrable (formGraphSq G ((a n).val - α)) (riemannianVolumeMeasure I M G))
    (h0 : Tendsto (fun n => physicalGraphNorm G ((a n).val - α)) atTop (𝓝 0)) :
    Represents (physicalCoreMaps G) u α := by
  let B := physicalCoreMaps G
  have h₁ := ((realize B).continuous.tendsto u).comp hu
  have h₂ := (((WithLp.fstL 2 ℝ _ _).comp (derivatives B)).continuous.tendsto u).comp hu
  have h₀ := (((WithLp.sndL 2 ℝ _ _).comp (derivatives B)).continuous.tendsto u).comp hu
  refine ⟨fun β => ?_, fun β => ?_, fun f => ?_⟩
  · have h := h₁.inner (𝕜 := ℝ) (tendsto_const_nhds (x := oneL2 B β))
    change Tendsto
      (fun n => ⟪oneL2 (physicalCoreMaps G) (a n), oneL2 (physicalCoreMaps G) β⟫_ℝ) _ _ at h
    apply tendsto_nhds_unique h
    simp only [oneL2_physical]
    exact covectorTest_limit G α a hι h0 β
  · have h := h₂.inner (𝕜 := ℝ) (tendsto_const_nhds (x := twoL2 B β))
    change Tendsto (fun n => ⟪twoL2 (physicalCoreMaps G) (compactExterior (a n)),
      twoL2 (physicalCoreMaps G) β⟫_ℝ) _ _ at h
    apply tendsto_nhds_unique h
    simp only [twoL2_physical]
    exact twoTest_limit G α a hι h0 β
  · have h := h₀.inner (𝕜 := ℝ) (tendsto_const_nhds (x := scalarL2 B f))
    change Tendsto (fun n => ⟪scalarL2 (physicalCoreMaps G) (compactDelta G (a n)),
      scalarL2 (physicalCoreMaps G) f⟫_ℝ) _ _ at h
    apply tendsto_nhds_unique h
    simp only [scalarL2_physical]
    exact scalarTest_limit G α a hι h0 f

private theorem physicalSameCutoff {a b : ℝ} (G : Icc a b → SmoothRiemannianMetric I M)
    (L : C^∞⟮I, M; ℝ⟯) : SameCutoffInclusion G (fun t => physicalCoreMaps (G t)) L := by
  intro h t α C hC hbound hα
  let g := G t
  let B := physicalCoreMaps g
  obtain ⟨hc, hi, hlim⟩ := sameCutoffFormCore G L h t α C hC hbound hα
  let f (n : ℕ) := multiply (DifferentialGeometry.Analysis.sublevelCutoff L ((n : ℝ) + 1)) α
  let v (n : ℕ) : compactForms (I := I) (M := M) 1 := ⟨f n, by
    change IsCompact (closure {x : M | f n x ≠ 0})
    have hh : {x : M | asCovector (f n) x ≠ 0} = {x : M | f n x ≠ 0} := by
      ext x
      exact not_congr (covector_zero_iff (f n) x)
    rw [← hh]
    exact hc n⟩
  let err (n : ℕ) := f n - α
  let u (n : ℕ) := coreInclusion B (v n)
  have h0 : Tendsto (fun n => physicalGraphNorm g (err n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, physicalGraphNorm, g, err, f] using hlim.sqrt
  have hdiff (m n : ℕ) : (v m - v n).val = err m - err n := by
    change f m - f n = f m - α - (f n - α)
    abel
  have hdist (m n : ℕ) : ‖u m - u n‖ ≤
      physicalGraphNorm g (err m) + physicalGraphNorm g (err n) := by
    change ‖coreInclusion B (v m) - coreInclusion B (v n)‖ ≤ _
    rw [← (coreInclusion B).map_sub, ← physicalGraphNorm_core, hdiff]
    exact physicalGraphNorm_sub_le g (err m) (err n) (hi m) (hi n)
  have hcauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h0.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact (hdist m n).trans_lt (by linarith [hN m hm, hN n hn])
  let _ := graphDomain_complete B
  obtain ⟨z, hconv⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨z, v, fun _ => rfl, hconv, coreSequence_represents g α v z hconv hi h0, fun m => ?_⟩
  have hd (n : ℕ) : |‖u m - u n‖ - physicalGraphNorm g (err m)| ≤
      physicalGraphNorm g (err n) := by
    rw [abs_le]
    have h₁ := hdist m n
    have hz (x : M) : pointwiseJet g x (0 : DifferentialForm I M 1) = 0 := by
      have hh := pointwiseJet_sub g x (err n) (err n)
      simpa only [sub_self] using hh
    have he (x : M) : formGraphSq g (-err n) x = formGraphSq g (err n) x := by
      rw [← pointwiseJet_norm_sq, ← pointwiseJet_norm_sq, ← zero_sub,
        pointwiseJet_sub, hz, zero_sub, norm_neg]
    have hn : Integrable (formGraphSq g (-err n)) (riemannianVolumeMeasure I M g) := by
      exact (hi n).congr (Eventually.of_forall fun x => (he x).symm)
    have hp : physicalGraphNorm g (-err n) = physicalGraphNorm g (err n) := by
      simp_rw [physicalGraphNorm, he]
    have h₂ := physicalGraphNorm_sub_le g (err m - err n) (-err n)
      (formGraphSq_sub_integrable g (err m) (err n) (hi m) (hi n)) hn
    rw [show err m - err n - -err n = err m by abel, hp] at h₂
    have hnorm : physicalGraphNorm g (err m - err n) = ‖u m - u n‖ := by
      rw [← hdiff, physicalGraphNorm_core]
      exact congrArg norm ((coreInclusion B).map_sub (v m) (v n))
    rw [hnorm] at h₂
    exact ⟨by linarith, by linarith⟩
  have htest : Tendsto (fun n => ‖u m - u n‖) atTop
      (𝓝 (physicalGraphNorm g (err m))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => norm_nonneg _)
    intro n
    simpa only [Real.norm_eq_abs] using hd n
  have he := tendsto_nhds_unique ((tendsto_const_nhds (x := u m)).sub hconv).norm htest
  change ‖u m - z‖ ^ 2 = _
  rw [he, physicalGraphNorm, Real.sq_sqrt (integral_nonneg (formGraphSq_nonneg g _))]

/-- The identical C5–C6 sequence converges in the fixed-slice minimal form domain. -/
theorem physicalMinimalHodgeForm_sameCutoffs {a b : ℝ} (G : Icc a b → SmoothRiemannianMetric I M)
    (L : C^∞⟮I, M; ℝ⟯) : WholeWithSameCutoffs G L :=
  ⟨fun t => (physicalMinimalHodgeForm (G t)).1, fun t => physicalCoreMaps (G t),
    fun t => ⟨physicalCoreMapIdentities (G t), nativeClosability (G t),
      physicalClosedForm (G t), physicalNativeGreen (G t)⟩, physicalSameCutoff G L⟩

end DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
