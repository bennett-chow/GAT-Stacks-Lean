/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.LocalizedCompletion
import RicciFlow.Analysis.Parabolic.MovingMass.NativeH10Multiplier
import Mathlib.Topology.DenseEmbedding

/-! SOURCE candidates: full-zero-trace H¹ is the original native closure. No maximal
Sobolev domain, raw-field density theorem, or additional boundary regularity is substituted. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [I.Boundaryless]
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩

/-- The algebraic H¹ core has the same smooth compact tensors but its native H¹ norm. -/
def coreH1ToL2 (h : SmoothRiemannianMetric I M) (r s : ℕ) :
    SmoothCcTensorH1 h r s →ₗ[ℝ] SmoothCcTensor h r s where
  toFun := SmoothCcTensorH1.toCcTensor
  map_add' := SmoothCcTensorH1.toCcTensor_add
  map_smul' := SmoothCcTensorH1.toCcTensor_smul
/-- This submodule imposes the original full interior support condition. -/
def interiorH1Core (h : SmoothRiemannianMetric I M) (Ω : Set M) (r s : ℕ) :
    Submodule ℝ (SmoothCcTensorH1 h r s) :=
  (interiorCore h Ω r s).comap (coreH1ToL2 h r s)
/-- The fixed original H¹ completion, restricted to the supported core. -/
def interiorH1Map (h : SmoothRiemannianMetric I M) (Ω : Set M) (r s : ℕ) :
    interiorH1Core h Ω r s →ₗ[ℝ] TensorH1Compl h r s :=
  (smoothToTensorH1Compl h r s).toLinearMap.comp (interiorH1Core h Ω r s).subtype
/-- There is no new H¹ space: the two definitions of the original closure agree exactly. -/
theorem nativeH10_eq_closedCoreRange (h : SmoothRiemannianMetric I M)
    (Ω : Set M) (r s : ℕ) :
    nativeH10 h Ω r s = closedCoreRange (interiorH1Map h Ω r s) := by
  have he : {u : TensorH1Compl h r s | ∃ v : SmoothCcTensorH1 h r s,
      u = smoothToTensorH1Compl h r s v ∧
      closure {x | v.toCcTensor.toSection x ≠ 0} ⊆ Ω} =
      Set.range (interiorH1Map h Ω r s) := by
    ext u
    constructor
    · rintro ⟨v,rfl,hv⟩
      exact ⟨⟨v,hv⟩,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨v.val,rfl,v.property⟩
  unfold nativeH10 closedCoreRange
  rw [he,span_core_range]

/-- Multiplication and its inverse act on the actual H¹ core before norm estimates. -/
def interiorH1Multiplier (ref h g : SmoothRiemannianMetric I M) (Ω : Set M) :
    interiorH1Core ref Ω 0 1 ≃ₗ[ℝ] interiorH1Core ref Ω 0 1 where
  toFun u := ⟨⟨coreMultiply ref h g u.val.toCcTensor⟩, by
    change closure {x | (coreMultiply ref h g u.val.toCcTensor).toSection x ≠ 0} ⊆ Ω
    rw [coreMultiply_support]
    exact u.property⟩
  invFun u := ⟨⟨coreMultiply ref g h u.val.toCcTensor⟩, by
    change closure {x | (coreMultiply ref g h u.val.toCcTensor).toSection x ≠ 0} ⊆ Ω
    rw [coreMultiply_support]
    exact u.property⟩
  left_inv u := Subtype.ext (SmoothCcTensorH1.ext (coreMultiply_inverse ref h g _))
  right_inv u := Subtype.ext (SmoothCcTensorH1.ext (coreMultiply_inverse ref g h _))
  map_add' u v := Subtype.ext (SmoothCcTensorH1.ext
    ((coreMultiplierEquiv ref h g).map_add _ _))
  map_smul' c u := Subtype.ext (SmoothCcTensorH1.ext
    ((coreMultiplierEquiv ref h g).map_smul c _))

/-- The actual H¹ extension. Its estimates must come from the compact first-order
coefficient bounds; they have not been inserted into any geometric headline as assumptions. -/
def localizedH10Equiv (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (hf : ∃ C : ℝ, ∀ u : interiorH1Core h Ω 0 1,
      ‖interiorH1Map h Ω 0 1 (interiorH1Multiplier h h g Ω u)‖ ≤
        C * ‖interiorH1Map h Ω 0 1 u‖)
    (hi : ∃ C : ℝ, ∀ u : interiorH1Core h Ω 0 1,
      ‖interiorH1Map h Ω 0 1 ((interiorH1Multiplier h h g Ω).symm u)‖ ≤
        C * ‖interiorH1Map h Ω 0 1 u‖) :
    nativeH10 h Ω 0 1 ≃L[ℝ] nativeH10 h Ω 0 1 := by
  rewrite [nativeH10_eq_closedCoreRange]
  exact closedCoreMultiplier (interiorH1Map h Ω 0 1) (interiorH1Multiplier h h g Ω) hf hi

section Intertwining
variable {C V W : Type*} [AddCommGroup C] [Module ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
/-- Inclusion intertwining is obtained from the genuine core action and native density,
not prescribed as an independent map on the completed spaces. -/
theorem intertwine_of_actual_core (e : C →ₗ[ℝ] V) (he : DenseRange e)
    (ι : V →L[ℝ] W) (A : W →L[ℝ] W) (A1 : V →L[ℝ] V) (B : C →ₗ[ℝ] C)
    (hV : ∀ c, A1 (e c) = e (B c))
    (hW : ∀ c, A (ι (e c)) = ι (e (B c))) :
    ∀ v, ι (A1 v) = A (ι v) := by
  have heq : (fun v => ι (A1 v)) = (fun v => A (ι v)) :=
    he.equalizer (ι.continuous.comp A1.continuous) (A.continuous.comp ι.continuous)
      (by funext c; dsimp; rw [hV,hW])
  exact fun v => congrFun heq v
end Intertwining
end Pro.MovingMass
