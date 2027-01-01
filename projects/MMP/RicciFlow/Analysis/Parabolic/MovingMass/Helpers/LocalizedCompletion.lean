/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.SmoothCoreMultiplier
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.DenseCoreExtension
import Mathlib.Topology.Constructions

/-! SOURCE candidates for localized native completion; no raw-field density is assumed
or claimed. The closed range below is identified with the already specified nativeDomainL2. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace

section Closure
variable {C W : Type*} [AddCommGroup C] [Module ℝ C]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
/-- The same closed submodule supplied by the native core image. -/
def closedCoreRange (e : C →ₗ[ℝ] W) : Submodule ℝ W := e.range.topologicalClosure
/-- A core maps into its actual closed range. -/
def intoClosedCoreRange (e : C →ₗ[ℝ] W) : C →ₗ[ℝ] closedCoreRange e :=
  e.codRestrict _ (fun c => e.range.le_topologicalClosure ⟨c, rfl⟩)
omit [CompleteSpace W] in
/-- Density in this explicit closure is proved. It is not a density assertion about
all raw measurable fields on a manifold. -/
theorem intoClosedCoreRange_dense (e : C →ₗ[ℝ] W) : DenseRange (intoClosedCoreRange e) := by
  intro x
  rw [closure_subtype]
  have he : Subtype.val '' Set.range (intoClosedCoreRange e) = Set.range e := by
    ext w
    constructor
    · rintro ⟨z, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨intoClosedCoreRange e c, ⟨c, rfl⟩, rfl⟩
  rw [he]
  exact x.property
omit [CompleteSpace W] in
/-- The core span introduces no extra vectors because the map is linear. -/
theorem span_core_range (e : C →ₗ[ℝ] W) :
    Submodule.span ℝ (Set.range e) = e.range := by
  exact Submodule.span_eq (e.range : Submodule ℝ W)
/-- The actual closed range inherits completeness from its ambient complete space. -/
instance closedCoreRangeCompleteSpace (e : C →ₗ[ℝ] W) : CompleteSpace (closedCoreRange e) := by
  change CompleteSpace e.range.topologicalClosure
  infer_instance
/-- A bound on the actual localized core extends its linear equivalence to precisely
that closed native space, including zero-dimensional or empty core spaces. -/
def closedCoreMultiplier (e : C →ₗ[ℝ] W) (B : C ≃ₗ[ℝ] C)
    (hf : ∃ K : ℝ, ∀ c, ‖e (B c)‖ ≤ K * ‖e c‖)
    (hi : ∃ K : ℝ, ∀ c, ‖e (B.symm c)‖ ≤ K * ‖e c‖) :
    closedCoreRange e ≃L[ℝ] closedCoreRange e :=
  extendCoreEquiv B (intoClosedCoreRange e) (intoClosedCoreRange_dense e) hf hi
/-- The multiplier is the original physical action on every core element. -/
theorem closedCoreMultiplier_apply (e : C →ₗ[ℝ] W) (B : C ≃ₗ[ℝ] C)
    (hf : ∃ K : ℝ, ∀ c, ‖e (B c)‖ ≤ K * ‖e c‖)
    (hi : ∃ K : ℝ, ∀ c, ‖e (B.symm c)‖ ≤ K * ‖e c‖) (c : C) :
    (closedCoreMultiplier e B hf hi (intoClosedCoreRange e c)).val = e (B c) := by
  exact congrArg Subtype.val
    (extendCoreEquiv_core B (intoClosedCoreRange e) (intoClosedCoreRange_dense e) hf hi c)
end Closure

universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The actual interior-supported core is a linear subspace before taking any completion. -/
def interiorCore (h : SmoothRiemannianMetric I M) (Ω : Set M) (r s : ℕ) :
    Submodule ℝ (SmoothCcTensor h r s) where
  carrier := {u | closure {x | u.toSection x ≠ 0} ⊆ Ω}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    change closure {x | (u + v).toSection x ≠ 0} ⊆ Ω
    apply subset_trans (closure_mono (t := {x | u.toSection x ≠ 0} ∪
      {x | v.toSection x ≠ 0}) ?_)
    · rw [closure_union]
      exact union_subset hu hv
    · intro x hx
      by_contra hn
      have he : u.toSection x = 0 ∧ v.toSection x = 0 := by simpa using hn
      apply hx
      simp [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, he.1, he.2]
  smul_mem' := by
    intro c u hu
    change closure {x | (c • u).toSection x ≠ 0} ⊆ Ω
    apply subset_trans (closure_mono (t := {x | u.toSection x ≠ 0}) ?_) hu
    intro x hx he
    exact hx (by simp [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, he])

/-- Its actual physical L² core map is the original native completion coercion. -/
def interiorL2Map (h : SmoothRiemannianMetric I M) (Ω : Set M) (r s : ℕ) :
    interiorCore h Ω r s →ₗ[ℝ] TensorL2 r s h :=
  (UniformSpace.Completion.toComplL : SmoothCcTensor h r s →L[ℝ]
    TensorL2 r s h).toLinearMap.comp (interiorCore h Ω r s).subtype

/-- The original definition is exactly the closure of this genuine linear core range. -/
theorem nativeDomainL2_eq_closedCoreRange (h : SmoothRiemannianMetric I M)
    (Ω : Set M) (r s : ℕ) :
    nativeDomainL2 h Ω r s = closedCoreRange (interiorL2Map h Ω r s) := by
  have he : {u : TensorL2 r s h | ∃ v : SmoothCcTensor h r s,
      u = (v : TensorL2 r s h) ∧ closure {x | v.toSection x ≠ 0} ⊆ Ω} =
      Set.range (interiorL2Map h Ω r s) := by
    ext u
    constructor
    · rintro ⟨v, rfl, hv⟩
      exact ⟨⟨v,hv⟩,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨v.val,rfl,v.property⟩
  unfold nativeDomainL2 closedCoreRange
  rw [he, span_core_range]

/-- Exact support preservation gives the actual interior-core equivalence. -/
def interiorMultiplier (ref h g : SmoothRiemannianMetric I M) (Ω : Set M) :
    interiorCore ref Ω 0 1 ≃ₗ[ℝ] interiorCore ref Ω 0 1 where
  toFun u := ⟨coreMultiply ref h g u.val, by
    change closure {x | (coreMultiply ref h g u.val).toSection x ≠ 0} ⊆ Ω
    rw [coreMultiply_support]
    exact u.property⟩
  invFun u := ⟨coreMultiply ref g h u.val, by
    change closure {x | (coreMultiply ref g h u.val).toSection x ≠ 0} ⊆ Ω
    rw [coreMultiply_support]
    exact u.property⟩
  left_inv u := Subtype.ext (coreMultiply_inverse ref h g u.val)
  right_inv u := Subtype.ext (coreMultiply_inverse ref g h u.val)
  map_add' u v := Subtype.ext ((coreMultiplierEquiv ref h g).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((coreMultiplierEquiv ref h g).map_smul c u.val)

/-- Native closed-space action, after the still-required geometric estimates are
supplied by CompactCoefficientBounds. The estimates are helper inputs, not headline
assumptions; this body discharges the analytic completion step. -/
def localizedL2Equiv (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (hf : ∃ C : ℝ, ∀ u : interiorCore h Ω 0 1,
      ‖interiorL2Map h Ω 0 1 (interiorMultiplier h h g Ω u)‖ ≤
        C * ‖interiorL2Map h Ω 0 1 u‖)
    (hi : ∃ C : ℝ, ∀ u : interiorCore h Ω 0 1,
      ‖interiorL2Map h Ω 0 1 ((interiorMultiplier h h g Ω).symm u)‖ ≤
        C * ‖interiorL2Map h Ω 0 1 u‖) :
    nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1 := by
  rewrite [nativeDomainL2_eq_closedCoreRange]
  exact closedCoreMultiplier (interiorL2Map h Ω 0 1) (interiorMultiplier h h g Ω) hf hi
end Pro.MovingMass
