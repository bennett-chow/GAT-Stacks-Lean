/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Metrizable.Uniformity
public import DGExt.Geometry.Metric.SpaceOfMetrics.Defs
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.SmoothCompatibility
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.TensorReference
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Metric.Tensor.CompactBounds
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.ChartNormEquivalence
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-!
# Basic properties of `SymmTensor02Field` and `Met^∞(M)`

This file proves the core topological and metric-space properties of
`SymmTensor02Field I M` and `Met I M` defined in
`DGExt.Geometry.Metric.SpaceOfMetrics.Defs`:
- Existence of a smooth Riemannian metric on any finite-dimensional real `σ`-compact Hausdorff
  smooth manifold (without requiring `[InnerProductSpace ℝ E]`).
- Reference-metric independence of the `C^∞` seminorms (`tensor02Seminorm_le_of_reference_change`),
  showing that any fixed `gRef` generates the same `C^∞` topology (`WithSeminorms`), and on
  compact `M` the countable family `p ↦ tensor02Seminorm gRef isCompact_univ p` generates it.
- Characterization of convergence in `SymmTensor02Field I M` and `Met I M` in terms of
  `metricDerivNormSupOn` and `CheegerGromovCompactness.MetricCInfConvergenceOnCompacts`, as well
  as equivalence with uniform convergence of all chart derivatives on compact sets
  (`MapCInfConvergenceOnCompacts`).
- Injectivity of `Met.toSymmTensor02Field` and openness of its image on compact `M`
  (`paper/generic-type-i.tex`, line 514), yielding an open embedding into `SymmTensor02Field I M`.
- Continuity of scaling `c • g` on `(0, ∞)` and affine lines `x ↦ g + x • v`
  (`paper/generic-type-i.tex`, line 17879).
- `T2Space`, `FirstCountableTopology`, and `PseudoMetrizableSpace` on compact `M`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff _root_.Topology BigOperators Uniformity
open _root_.Topology (IsInducing IsEmbedding IsOpenEmbedding)
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Tensor
open DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.SpaceOfMetrics

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def basisInnerCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E →L[ℝ] E →L[ℝ] ℝ :=
  let b := Module.finBasis ℝ E
  ∑ i : Fin (Module.finrank ℝ E),
    ((b.coord i).toContinuousLinearMap).smulRight ((b.coord i).toContinuousLinearMap)

private lemma basisInnerCLM_apply (v w : E) :
    basisInnerCLM E v w =
      ∑ i : Fin (Module.finrank ℝ E),
        (Module.finBasis ℝ E).repr v i * (Module.finBasis ℝ E).repr w i := by
  simp only [basisInnerCLM, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, smul_eq_mul]

private lemma basisInnerCLM_symm (v w : E) :
    basisInnerCLM E v w = basisInnerCLM E w v := by
  simp only [basisInnerCLM_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma basisInnerCLM_pos {v : E} (hv : v ≠ 0) :
    0 < basisInnerCLM E v v := by
  rw [basisInnerCLM_apply]
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
      0 ≤ (Module.finBasis ℝ E).repr v i * (Module.finBasis ℝ E).repr v i := fun i _ =>
    mul_self_nonneg _
  have hge : 0 ≤ ∑ i : Fin (Module.finrank ℝ E),
      (Module.finBasis ℝ E).repr v i * (Module.finBasis ℝ E).repr v i :=
    Finset.sum_nonneg hnn
  refine lt_of_le_of_ne hge (fun hzero => hv ?_)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero.symm
  apply (Module.finBasis ℝ E).repr.injective
  ext i
  simp [mul_self_eq_zero.mp (hall i (Finset.mem_univ i))]

private def localBasisCLM (x₀ x : M) : TangentSpace I x →L[ℝ] E :=
  (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x

private def localBasisFiber (x₀ x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (basisInnerCLM E).bilinearComp (localBasisCLM x₀ x) (localBasisCLM x₀ x)

private lemma localBasisFiber_apply (x₀ x : M) (v w : TangentSpace I x) :
    localBasisFiber (I := I) x₀ x v w =
      basisInnerCLM E (localBasisCLM (I := I) x₀ x v) (localBasisCLM (I := I) x₀ x w) :=
  rfl

private lemma localBasisFiber_symm (x₀ x : M) (v w : TangentSpace I x) :
    localBasisFiber (I := I) x₀ x v w = localBasisFiber (I := I) x₀ x w v := by
  rw [localBasisFiber_apply, localBasisFiber_apply, basisInnerCLM_symm]

private lemma localBasisFiber_pos (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < localBasisFiber (I := I) x₀ x v v := by
  rw [localBasisFiber_apply]
  apply basisInnerCLM_pos
  change ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x : E →L[ℝ] E) v ≠ 0
  rw [show ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x : E →L[ℝ] E) v =
      (trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x hx v from
    congrFun ((trivializationAt E (TangentSpace I) x₀).coe_continuousLinearEquivAt_eq
      (R := ℝ) hx).symm v]
  exact ((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x
    hx).map_ne_zero_iff.mpr hv

omit [FiniteDimensional ℝ E] in
private lemma localOneForm_continuousLinearMapAt (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (φ : TangentSpace I x →L[ℝ] ℝ) (w : E) :
    ((trivializationAt (E →L[ℝ] ℝ) (fun y => TangentSpace I y →L[ℝ] ℝ)
        x₀).continuousLinearMapAt ℝ x φ) w =
      φ ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x w) := by
  have hb : x ∈ (trivializationAt (E →L[ℝ] ℝ) (fun y => TangentSpace I y →L[ℝ] ℝ)
      x₀).baseSet := by
    rw [hom_trivializationAt (RingHom.id ℝ) x₀, Bundle.Trivialization.baseSet_continuousLinearMap]
    exact ⟨hx, mem_baseSet_trivializationAt ℝ (Bundle.Trivial M ℝ) x₀⟩
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb]
  have h := hom_trivializationAt_apply (RingHom.id ℝ) (F₁ := E) (E₁ := TangentSpace I)
    (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) x₀ ⟨x, φ⟩
  rw [congrArg Prod.snd h, ContinuousLinearMap.inCoordinates]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  have hbx : x ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) x₀).baseSet := by simp
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hbx]
  rfl

private lemma coord_localBasisFiber (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀
        ⟨x, localBasisFiber (I := I) x₀ x⟩).2 = basisInnerCLM E := by
  have h := hom_trivializationAt_apply (RingHom.id ℝ) (F₁ := E) (E₁ := TangentSpace I)
    (F₂ := E →L[ℝ] ℝ) (E₂ := fun y => TangentSpace I y →L[ℝ] ℝ) x₀
    ⟨x, localBasisFiber (I := I) x₀ x⟩
  rw [congrArg Prod.snd h]
  set e₁ := trivializationAt E (TangentSpace I) x₀
  ext v w
  rw [ContinuousLinearMap.inCoordinates]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [localOneForm_continuousLinearMapAt x₀ hx]
  change localBasisFiber (I := I) x₀ x (e₁.symmL ℝ x v) (e₁.symmL ℝ x w) = basisInnerCLM E v w
  rw [localBasisFiber_apply, localBasisCLM, e₁.continuousLinearMapAt_symmL hx v,
    e₁.continuousLinearMapAt_symmL hx w]

private lemma localBasisFiber_contMDiffOn (x₀ : M) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) (⊤ : ℕ∞)
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (localBasisFiber (I := I) x₀ x))
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  have hbsub : (trivializationAt E (TangentSpace I) x₀).baseSet ⊆
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀).baseSet := by
    rw [hom_trivializationAt (RingHom.id ℝ) x₀, Bundle.Trivialization.baseSet_continuousLinearMap]
    intro y hy
    refine ⟨hy, ?_⟩
    rw [hom_trivializationAt (RingHom.id ℝ) x₀, Bundle.Trivialization.baseSet_continuousLinearMap]
    exact ⟨hy, mem_baseSet_trivializationAt ℝ (Bundle.Trivial M ℝ) x₀⟩
  rw [Bundle.Trivialization.contMDiffOn_section_iff
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀)
      (trivializationAt E (TangentSpace I) x₀).open_baseSet hbsub]
  refine ContMDiffOn.congr (contMDiffOn_const (c := basisInnerCLM E)) ?_
  intro x hx
  exact coord_localBasisFiber x₀ hx

private def localPosDefForms (x : M) :
    Set (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  {φ | (∀ v w, φ v w = φ w v) ∧ (∀ v, v ≠ 0 → 0 < φ v v)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma convex_localPosDefForms (x : M) : Convex ℝ (localPosDefForms (I := I) x) := by
  rintro φ hφ ψ hψ a b ha hb hab
  refine ⟨fun v w => ?_, fun v hv => ?_⟩
  · simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hφ.1 v w, hψ.1 v w]
  · simp only [add_apply, smul_apply, smul_eq_mul]
    have h1 : 0 ≤ a * (φ v v) := mul_nonneg ha (hφ.2 v hv).le
    have h2 : 0 ≤ b * (ψ v v) := mul_nonneg hb (hψ.2 v hv).le
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hψ.2 v hv
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hφ.2 v hv)) h2

/-- Every `σ`-compact Hausdorff smooth manifold modelled on a finite-dimensional real normed
space admits a `SmoothRiemannianMetric I M` (generalizing
`nonempty_contMDiffRiemannianMetric_of_sigmaCompact` by dropping `[InnerProductSpace ℝ E]`). -/
theorem exists_smoothRiemannianMetric [SigmaCompactSpace M] [T2Space M] :
    Nonempty (SmoothRiemannianMetric I M) := by
  obtain ⟨s, hs⟩ :=
    exists_contMDiffSection_forall_mem_convex_of_local (M := M) (n := (⊤ : ℕ∞)) I
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (fun x => localPosDefForms (I := I) x)
      (fun x => convex_localPosDefForms (I := I) x)
      (fun x₀ => by
        refine ⟨(trivializationAt E (TangentSpace I) x₀).baseSet,
          (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt E (TangentSpace I) x₀),
          localBasisFiber (I := I) x₀, localBasisFiber_contMDiffOn x₀, ?_⟩
        intro y hy
        exact ⟨fun v w => localBasisFiber_symm (I := I) x₀ y v w,
          fun v hv => localBasisFiber_pos (I := I) x₀ hy v hv⟩)
  refine ⟨{
    inner := fun x => s x
    symm := fun x v w => (hs x).1 v w
    pos := fun x v hv => (hs x).2 v hv
    isVonNBounded := fun x => posDef_isVonNBounded (E := E) ((s x : E →L[ℝ] E →L[ℝ] ℝ))
      (fun v hv => (hs x).2 v hv)
    contMDiff := s.contMDiff }⟩

end Existence

section ReferenceIndependence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

attribute [local instance] DifferentialGeometry.Analysis.completeSpace_of_finiteDimensional

/-- Changing the background metric `g₀ ↦ g₁` rescales `tensor02Seminorm` on any compact set `K`
by a constant depending only on `(g₀, g₁, K, p)`.
Uses `exists_uniform_tensor02_covariant_norm_reference_bound`, `equivOn_compact`, and
`exists_pos_bound_norm_on_compact`. -/
theorem tensor02Seminorm_le_of_reference_change
    (g₀ g₁ : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : SymmTensor02Field I M,
      tensor02Seminorm g₁ hK p A ≤ C * tensor02Seminorm g₀ hK p A := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : IsManifold I 1 M := SymmTensor02Field.isManifold_one
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := SymmTensor02Field.isManifold_succ_infty
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨A₀, hA₀, hequiv⟩ := equivOn_compact (I := I) hK' g₀ g₁
  have hjetB : ∀ j : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K',
      Real.sqrt (normSq0S (I := I) g₁ x (2 + j)
        (iterCov (I := I) g₀ 2 (metricTensorField (I := I) g₁) j x)) ≤ B := fun j =>
    exists_pos_bound_norm_on_compact (I := I) g₁
      (iterCov (I := I) g₀ 2 (metricTensorField (I := I) g₁) j) hK'
  choose B_fun hBpos hB_le using hjetB
  have hne : (Finset.range (p + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos p)⟩
  let B : ℝ := (Finset.range (p + 1)).sup' hne B_fun
  have hB : 0 < B :=
    (hBpos 0).trans_le (Finset.le_sup' B_fun (Finset.mem_range.2 (Nat.zero_lt_succ p)))
  obtain ⟨D, hD, hbound0⟩ :=
    exists_uniform_tensor02_covariant_norm_reference_bound (I := I) (M := M) p hA₀ hB.le
  have hbound := hbound0 (interior K') isOpen_interior g₀ g₁
    (fun x hx => hequiv x (interior_subset hx))
    (fun x hx j _ hjp =>
      (hB_le j x (interior_subset hx)).trans
        (Finset.le_sup' B_fun (Finset.mem_range.2 (Nat.lt_succ_of_le hjp))))
  let C : ℝ := max 1 (D * ((p : ℝ) + 1))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun A => ?_⟩
  have hCnn : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  refine tensor02SeminormFun_le_of_forall g₁ K p A
    (mul_nonneg hCnn (tensor02SeminormFun_nonneg g₀ K p A))
    (fun r hr x hx => ?_)
  have hpt := hbound A.toTensor0SField r hr x (hKK' hx)
  have hsum : (∑ j ∈ Finset.range (p + 1),
      tensor02CovDerivNormWith (I := I) j A.toTensor0SField g₀ g₀ x) ≤
      ((p : ℝ) + 1) * tensor02Seminorm g₀ hK p A := by
    have hle : ∀ j ∈ Finset.range (p + 1),
        tensor02CovDerivNormWith (I := I) j A.toTensor0SField g₀ g₀ x ≤
          tensor02Seminorm g₀ hK p A := fun j hj =>
      tensor02CovDerivNormWith_le_tensor02SeminormFun g₀ hK
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hx A
    calc (∑ j ∈ Finset.range (p + 1),
          tensor02CovDerivNormWith (I := I) j A.toTensor0SField g₀ g₀ x)
        ≤ ∑ _j ∈ Finset.range (p + 1), tensor02Seminorm g₀ hK p A :=
          Finset.sum_le_sum hle
      _ = ((p : ℝ) + 1) * tensor02Seminorm g₀ hK p A := by
          simp [Finset.card_range, nsmul_eq_mul]
  calc tensor02CovDerivNormWith (I := I) r A.toTensor0SField g₁ g₁ x
      ≤ D * ∑ j ∈ Finset.range (p + 1),
          tensor02CovDerivNormWith (I := I) j A.toTensor0SField g₀ g₀ x := hpt
    _ ≤ D * (((p : ℝ) + 1) * tensor02Seminorm g₀ hK p A) :=
        mul_le_mul_of_nonneg_left hsum hD
    _ = (D * ((p : ℝ) + 1)) * tensor02Seminorm g₀ hK p A := by ring
    _ ≤ C * tensor02Seminorm g₀ hK p A :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (tensor02SeminormFun_nonneg g₀ K p A)

/-- For any fixed background metric `gRef`, the fixed-reference family
`tensor02SeminormFamilyOf gRef` generates the `C^∞` topology on `SymmTensor02Field I M`. -/
theorem withSeminorms_tensor02SeminormFamilyOf (gRef : SmoothRiemannianMetric I M) :
    WithSeminorms (tensor02SeminormFamilyOf (I := I) (M := M) gRef) := by
  refine (withSeminorms_tensor02SeminormFamily (I := I) (M := M)).congr ?_ ?_
  · intro ⟨⟨K, hK⟩, p⟩
    refine ⟨{⟨gRef, K, hK, p⟩}, 1, fun A => ?_⟩
    simp [Finset.sup_singleton, tensor02SeminormFamily, tensor02SeminormFamilyOf]
  · intro ⟨g₁, K, hK, p⟩
    obtain ⟨C, hC, hle⟩ := tensor02Seminorm_le_of_reference_change gRef g₁ hK p
    let c : NNReal := ⟨C, hC.le⟩
    refine ⟨{⟨⟨K, hK⟩, p⟩}, c, fun A => ?_⟩
    rw [Finset.sup_singleton, Seminorm.comp_apply, LinearMap.id_apply, smul_apply,
      NNReal.smul_def, smul_eq_mul]
    exact hle A

/-- On a compact manifold `M`, the countable seminorm family
`p ↦ tensor02Seminorm gRef isCompact_univ p` generates the `C^∞` topology on
`SymmTensor02Field I M`. -/
theorem withSeminorms_tensor02CompactSeminormFamily [CompactSpace M]
    (gRef : SmoothRiemannianMetric I M) :
    WithSeminorms (tensor02CompactSeminormFamily (I := I) (M := M) gRef) := by
  refine (withSeminorms_tensor02SeminormFamilyOf (I := I) (M := M) gRef).congr ?_ ?_
  · intro p
    refine ⟨{⟨⟨Set.univ, isCompact_univ⟩, p⟩}, 1, fun A => ?_⟩
    simp [Finset.sup_singleton, tensor02SeminormFamilyOf, tensor02CompactSeminormFamily]
  · intro ⟨⟨K, hK⟩, p⟩
    refine ⟨{p}, 1, fun A => ?_⟩
    simp only [Finset.sup_singleton, one_smul, tensor02SeminormFamilyOf,
      tensor02CompactSeminormFamily, tensor02Seminorm_apply]
    refine tensor02SeminormFun_le_of_forall gRef K p A
      (tensor02SeminormFun_nonneg gRef Set.univ p A)
      (fun a ha x _ => tensor02CovDerivNormWith_le_tensor02SeminormFun gRef isCompact_univ ha
        (Set.mem_univ x) A)

end ReferenceIndependence

section ConvergenceCharacterizations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

attribute [local instance] DifferentialGeometry.Analysis.completeSpace_of_finiteDimensional

/-- Convergence in `SymmTensor02Field I M` along any filter `l` is equivalent to convergence of all
seminorms with respect to a fixed reference metric `gRef`. -/
theorem SymmTensor02Field.tendsto_iff_fixed_reference
    (gRef : SmoothRiemannianMetric I M)
    {α : Type*} {l : Filter α} {u : α → SymmTensor02Field I M} {A₀ : SymmTensor02Field I M} :
    Tendsto u l (𝓝 A₀) ↔
      ∀ (K : Set M), IsCompact K → ∀ (p : ℕ),
        Tendsto (fun i => tensor02SeminormFun gRef K p (u i - A₀)) l (𝓝 0) := by
  rw [(withSeminorms_tensor02SeminormFamilyOf (I := I) (M := M) gRef).tendsto_nhds u A₀]
  constructor
  · intro h K hK p
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine (h ⟨⟨K, hK⟩, p⟩ ε hε).mono fun i hi => ?_
    simpa [tensor02SeminormFamilyOf, tensor02Seminorm_apply, Real.dist_eq,
      abs_of_nonneg (tensor02SeminormFun_nonneg gRef K p (u i - A₀))] using hi
  · intro h ⟨⟨K, hK⟩, p⟩ ε hε
    have ht := (Metric.tendsto_nhds.mp (h K hK p)) ε hε
    refine ht.mono fun i hi => ?_
    simpa [tensor02SeminormFamilyOf, tensor02Seminorm_apply, Real.dist_eq,
      abs_of_nonneg (tensor02SeminormFun_nonneg gRef K p (u i - A₀))] using hi

/-- On compact `M`, convergence in `SymmTensor02Field I M` is equivalent to convergence of
`tensor02SeminormFun gRef Set.univ p (u i - A₀)` to `0` for every `p : ℕ`. -/
theorem SymmTensor02Field.tendsto_iff_compact [CompactSpace M]
    (gRef : SmoothRiemannianMetric I M)
    {α : Type*} {l : Filter α} {u : α → SymmTensor02Field I M} {A₀ : SymmTensor02Field I M} :
    Tendsto u l (𝓝 A₀) ↔
      ∀ p : ℕ, Tendsto (fun i => tensor02SeminormFun gRef Set.univ p (u i - A₀)) l (𝓝 0) := by
  rw [(withSeminorms_tensor02CompactSeminormFamily (I := I) (M := M) gRef).tendsto_nhds u A₀]
  constructor
  · intro h p
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine (h p ε hε).mono fun i hi => ?_
    simpa [tensor02CompactSeminormFamily, tensor02Seminorm_apply, Real.dist_eq,
      abs_of_nonneg (tensor02SeminormFun_nonneg gRef Set.univ p (u i - A₀))] using hi
  · intro h p ε hε
    have ht := (Metric.tendsto_nhds.mp (h p)) ε hε
    refine ht.mono fun i hi => ?_
    simpa [tensor02CompactSeminormFamily, tensor02Seminorm_apply, Real.dist_eq,
      abs_of_nonneg (tensor02SeminormFun_nonneg gRef Set.univ p (u i - A₀))] using hi

lemma metricDerivNorm_eq_tensor02CovDerivNormWith
    (g h gRef : SmoothRiemannianMetric I M) (a : ℕ) (x : M) :
    metricDerivNorm (I := I) a g h gRef x =
      tensor02CovDerivNormWith (I := I) a
        (g.toSymmTensor02Field - h.toSymmTensor02Field).toTensor0SField gRef gRef x := by
  classical
  let : IsManifold I 1 M := SymmTensor02Field.isManifold_one
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := SymmTensor02Field.isManifold_succ_infty
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := I) gRef x
  have hinv : MetricInverseInBasis (I := I) gRef x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have hb := metricInverseInBasis_of_orthonormal (I := I) gRef basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using hb i j
  rw [metricDerivNorm_eq_iterCov (I := I) g h gRef a basis hinv,
    tensor02CovDerivNormWith_eq_iterCov (I := I)
      (g.toSymmTensor02Field - h.toSymmTensor02Field).toTensor0SField gRef a basis hinv]
  rfl

/-- `tensor02Seminorm` applied to `g.toSymmTensor02Field - h.toSymmTensor02Field` coincides
exactly with DG's `metricDerivNormSupOn K p g.toMetric h.toMetric gRef`. -/
lemma tensor02Seminorm_metric_diff_eq
    (g h : Met I M) (gRef : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K) (p : ℕ) :
    tensor02Seminorm gRef hK p (g.toSymmTensor02Field - h.toSymmTensor02Field) =
      metricDerivNormSupOn (I := I) K p g.toMetric h.toMetric gRef := by
  simp only [tensor02Seminorm_apply, tensor02SeminormFun, metricDerivNormSupOn]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, x, hx, rfl⟩
    exact ⟨a, ha, x, hx, by
      simpa [Met.toSymmTensor02Field] using
        metricDerivNorm_eq_tensor02CovDerivNormWith g.toMetric h.toMetric gRef a x⟩
  · rintro ⟨a, ha, x, hx, rfl⟩
    exact ⟨a, ha, x, hx, by
      simpa [Met.toSymmTensor02Field] using
        (metricDerivNorm_eq_tensor02CovDerivNormWith g.toMetric h.toMetric gRef a x).symm⟩

/-- Convergence in `Met I M` along any filter `l` holds iff for a fixed reference metric `gRef`,
all `metricDerivNormSupOn K p` distances to the limit tend to `0`. -/
theorem Met.tendsto_iff_metricDerivNormSupOn
    (gRef : SmoothRiemannianMetric I M)
    {α : Type*} {l : Filter α} {u : α → Met I M} {g₀ : Met I M} :
    Tendsto u l (𝓝 g₀) ↔
      ∀ (K : Set M), IsCompact K → ∀ (p : ℕ),
        Tendsto (fun i => metricDerivNormSupOn (I := I) K p (u i).toMetric g₀.toMetric gRef)
          l (𝓝 0) := by
  rw [Met.isInducing_toSymmTensor02Field.tendsto_nhds_iff,
    SymmTensor02Field.tendsto_iff_fixed_reference gRef]
  refine forall₃_congr fun K hK p => ?_
  have heq : (fun i => tensor02SeminormFun gRef K p
      ((Met.toSymmTensor02Field ∘ u) i - g₀.toSymmTensor02Field)) =
      (fun i => metricDerivNormSupOn (I := I) K p (u i).toMetric g₀.toMetric gRef) := by
    funext i
    exact tensor02Seminorm_metric_diff_eq (u i) g₀ gRef hK p
  rw [heq]

/-- On compact `M`, convergence in `Met I M` holds iff `metricDerivNormSupOn Set.univ p` tends
to `0` for every `p : ℕ` (for any fixed reference metric `gRef`). -/
theorem Met.tendsto_iff_metricDerivNormSupOn_univ [CompactSpace M]
    (gRef : SmoothRiemannianMetric I M)
    {α : Type*} {l : Filter α} {u : α → Met I M} {g₀ : Met I M} :
    Tendsto u l (𝓝 g₀) ↔
      ∀ p : ℕ,
        Tendsto (fun i => metricDerivNormSupOn (I := I) Set.univ p
          (u i).toMetric g₀.toMetric gRef) l (𝓝 0) := by
  rw [Met.isInducing_toSymmTensor02Field.tendsto_nhds_iff,
    SymmTensor02Field.tendsto_iff_compact gRef]
  refine forall_congr' fun p => ?_
  have heq : (fun i => tensor02SeminormFun gRef Set.univ p
      ((Met.toSymmTensor02Field ∘ u) i - g₀.toSymmTensor02Field)) =
      (fun i => metricDerivNormSupOn (I := I) Set.univ p (u i).toMetric g₀.toMetric gRef) := by
    funext i
    exact tensor02Seminorm_metric_diff_eq (u i) g₀ gRef isCompact_univ p
  rw [heq]

/-- Sequential convergence in `Met I M` coincides with DG's `MetricCInfConvergenceOnCompacts`. -/
theorem Met.tendsto_atTop_iff_metricCInfConvergenceOnCompacts
    (gRef : SmoothRiemannianMetric I M)
    {gSeq : ℕ → SmoothRiemannianMetric I M} {gInf : SmoothRiemannianMetric I M} :
    Tendsto (fun n => (⟨gSeq n⟩ : Met I M)) atTop (𝓝 ⟨gInf⟩) ↔
      MetricCInfConvergenceOnCompacts (I := I) gSeq gInf gRef := by
  rw [Met.tendsto_iff_metricDerivNormSupOn gRef]
  refine forall₃_congr fun K hK p => ?_
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun k hk => ?_⟩
    have hk' := hN k hk
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (metricDerivNormSupOn_nonneg K p (gSeq k) gInf gRef)] at hk'
    exact hk'
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (metricDerivNormSupOn_nonneg K p (gSeq k) gInf gRef)]
    exact hN k hk

/-- On compact `M`, sequential convergence in `Met I M` coincides with
`MetricCInfConvergenceOn Set.univ`. -/
theorem Met.tendsto_atTop_iff_metricCInfConvergenceOn_univ [CompactSpace M]
    (gRef : SmoothRiemannianMetric I M)
    {gSeq : ℕ → SmoothRiemannianMetric I M} {gInf : SmoothRiemannianMetric I M} :
    Tendsto (fun n => (⟨gSeq n⟩ : Met I M)) atTop (𝓝 ⟨gInf⟩) ↔
      MetricCInfConvergenceOn (I := I) Set.univ gSeq gInf gRef := by
  rw [Met.tendsto_iff_metricDerivNormSupOn_univ gRef]
  refine forall_congr' fun p => ?_
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun k hk => ?_⟩
    have hk' := hN k hk
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (metricDerivNormSupOn_nonneg Set.univ p (gSeq k) gInf gRef)] at hk'
    exact hk'
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (metricDerivNormSupOn_nonneg Set.univ p (gSeq k) gInf gRef)]
    exact hN k hk

end ConvergenceCharacterizations

section ChartEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

attribute [local instance] DifferentialGeometry.Analysis.completeSpace_of_finiteDimensional

omit [I.Boundaryless] [T2Space M] in
lemma tensor0SModelInChart_sub
    (c : M) (A B : SymmTensor02Field I M) :
    TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
        (fun x => (A - B).toTensor0SField x) =
      TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
          (fun x => A.toTensor0SField x) -
        TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
          (fun x => B.toTensor0SField x) := by
  let _ := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  funext y
  ext v
  dsimp only [TensorLieDeriv.tensor0SModelInChart, TensorLieDeriv.tensor0SModelAt, Pi.sub_apply,
    sub_apply]
  change ((trivializationAt E (TangentSpace I) c).continuousMultilinearMap ℝ 2
      ⟨(extChartAt I c).symm y, (A - B).toTensor0SField ((extChartAt I c).symm y)⟩).2 v =
    ((trivializationAt E (TangentSpace I) c).continuousMultilinearMap ℝ 2
        ⟨(extChartAt I c).symm y, A.toTensor0SField ((extChartAt I c).symm y)⟩).2 v -
      ((trivializationAt E (TangentSpace I) c).continuousMultilinearMap ℝ 2
        ⟨(extChartAt I c).symm y, B.toTensor0SField ((extChartAt I c).symm y)⟩).2 v
  rw [Bundle.Trivialization.continuousMultilinearMap_apply,
    Bundle.Trivialization.continuousMultilinearMap_apply,
    Bundle.Trivialization.continuousMultilinearMap_apply]
  rw [SymmTensor02Field.toTensor0SField_sub, ContMDiffSection.coe_sub]
  rfl

omit [T2Space M] in
lemma tensor0SModelInChart_contDiffOn
    (c : M) (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) 2) :
    ContDiffOn ℝ ∞ (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c (fun x => A x))
      (extChartAt I c).target := by
  rw [contDiffOn_infty]
  intro n y hy
  exact (contDiffAt_tensor0SModelInChart n 2 (fun p => A p) c hy
    ((A.contMDiff ((extChartAt I c).symm y)).of_le (by simp))).contDiffWithinAt

/-- On any compact chart subset `K_E ⊆ (extChartAt I c).target`, the `k`-jet of the chart
representation of `A` is bounded by a constant multiple of the covariant `C^k` seminorm on
`K_M = (extChartAt I c).symm '' K_E`. -/
theorem chart_iteratedFDeriv_le_tensor02Seminorm
    (gRef : SmoothRiemannianMetric I M) (c : M) {K_E : Set E} (hKE : IsCompact K_E)
    (hKt : K_E ⊆ (extChartAt I c).target) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : SymmTensor02Field I M), ∀ y ∈ K_E, ∀ k' ≤ k,
      ‖iteratedFDeriv ℝ k' (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
        (fun x => A.toTensor0SField x)) y‖ ≤
        C * tensor02Seminorm gRef (hKE.image_of_continuousOn
          ((continuousOn_extChartAt_symm c).mono hKt)) k A := by
  let _ := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  have hKW : K_E ⊆ (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' Set.univ := by
    intro y hy
    exact ⟨hKt hy, Set.mem_univ _⟩
  obtain ⟨CA, hCA, hcov⟩ := chartCov (I := I) gRef c isOpen_univ hKE hKW 2 k
  refine ⟨CA * ((k : ℝ) + 1), mul_nonneg hCA (by positivity), fun A y hy k' hk' => ?_⟩
  have hA : ContMDiffOn I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun p => (⟨p, A.toTensor0SField p⟩ : TotalSpace (Tensor0SModel 2 ℝ E)
        (fun q => Tensor0SSpace 2 I q))) Set.univ :=
    A.toTensor0SField.contMDiff.contMDiffOn
  have h1 := hcov (fun p => A.toTensor0SField p) hA y hy k' hk'
  have hKM := hKE.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKt)
  have hsum : (∑ i ∈ Finset.range (k + 1),
      tensor0SFiberNorm gRef ((extChartAt I c).symm y) (2 + i)
        (iteratedMetricCovariantDerivative gRef 2 (fun p => A.toTensor0SField p) i
          ((extChartAt I c).symm y))) ≤
      ((k : ℝ) + 1) * tensor02Seminorm gRef hKM k A := by
    have hterm : ∀ i ∈ Finset.range (k + 1),
        tensor0SFiberNorm gRef ((extChartAt I c).symm y) (2 + i)
          (iteratedMetricCovariantDerivative gRef 2 (fun p => A.toTensor0SField p) i
            ((extChartAt I c).symm y)) ≤ tensor02Seminorm gRef hKM k A := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      obtain ⟨b, hb⟩ := exists_orthonormal_basis (I := I) gRef ((extChartAt I c).symm y)
      have hinv := metricInverseInBasis_identity_of_orthonormal gRef b hb
      dsimp only [tensor0SFiberNorm]
      rw [iteratedMetricCovariantDerivative_eq_iterCov,
        ← tensor02CovDerivNormWith_eq_iterCov A.toTensor0SField gRef i b hinv,
        tensor02Seminorm_apply]
      exact tensor02CovDerivNormWith_le_tensor02SeminormFun gRef hKM hik ⟨y, hy, rfl⟩ A
    calc _ ≤ ∑ _i ∈ Finset.range (k + 1), tensor02Seminorm gRef hKM k A :=
          Finset.sum_le_sum hterm
      _ = ((k : ℝ) + 1) * tensor02Seminorm gRef hKM k A := by
          simp [Finset.card_range, nsmul_eq_mul]
  calc ‖iteratedFDeriv ℝ k' (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
        (fun x => A.toTensor0SField x)) y‖
      ≤ CA * ∑ i ∈ Finset.range (k + 1),
          tensor0SFiberNorm gRef ((extChartAt I c).symm y) (2 + i)
            (iteratedMetricCovariantDerivative gRef 2 (fun p => A.toTensor0SField p) i
              ((extChartAt I c).symm y)) := h1
    _ ≤ CA * (((k : ℝ) + 1) * tensor02Seminorm gRef hKM k A) :=
        mul_le_mul_of_nonneg_left hsum hCA
    _ = CA * ((k : ℝ) + 1) * tensor02Seminorm gRef hKM k A := by ring

/-- Conversely, on any compact chart subset `K_E ⊆ (extChartAt I c).target`, the covariant `C^p`
seminorm on `K_M = (extChartAt I c).symm '' K_E` is bounded by a constant multiple of the
supremum of chart `iteratedFDeriv` norms over `K_E` and orders `≤ p`. -/
theorem tensor02Seminorm_le_chart_iteratedFDeriv
    (gRef : SmoothRiemannianMetric I M) (c : M) {K_E : Set E} (hKE : IsCompact K_E)
    (hKt : K_E ⊆ (extChartAt I c).target) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : SymmTensor02Field I M) {B : ℝ},
      (∀ i ≤ p, ∀ y ∈ K_E,
        ‖iteratedFDeriv ℝ i (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
          (fun x => A.toTensor0SField x)) y‖ ≤ B) →
      0 ≤ B →
      tensor02Seminorm gRef (hKE.image_of_continuousOn
        ((continuousOn_extChartAt_symm c).mono hKt)) p A ≤ C * B := by
  classical
  let _ := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  have hrev := fun j : ℕ => chartCovRev (I := I) gRef c hKE hKt 2 j
  choose Cj hCj0 hCj using hrev
  have hne : (Finset.range (p + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos p)⟩
  let C : ℝ := (Finset.range (p + 1)).sup' hne Cj
  have hC0 : 0 ≤ C :=
    (hCj0 0).trans (Finset.le_sup' Cj (Finset.mem_range.2 (Nat.zero_lt_succ p)))
  refine ⟨C * ((p : ℝ) + 1), mul_nonneg hC0 (by positivity), fun A B hB hB0 => ?_⟩
  have hKM := hKE.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKt)
  refine tensor02SeminormFun_le_of_forall gRef _ p A
    (mul_nonneg (mul_nonneg hC0 (by positivity)) hB0) (fun a ha x hx => ?_)
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨b, hb⟩ := exists_orthonormal_basis (I := I) gRef ((extChartAt I c).symm y)
  have hinv := metricInverseInBasis_identity_of_orthonormal gRef b hb
  rw [tensor02CovDerivNormWith_eq_iterCov A.toTensor0SField gRef a b hinv,
    ← iteratedMetricCovariantDerivative_eq_iterCov]
  have h1 := hCj a Set.univ isOpen_univ (fun _ _ => Set.mem_univ _) (fun p => A.toTensor0SField p)
    A.toTensor0SField.contMDiff.contMDiffOn y hy
  have hsum : (∑ i ∈ Finset.range (a + 1),
      ‖iteratedFDeriv ℝ i (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
        (fun x => A.toTensor0SField x)) y‖) ≤ ((p : ℝ) + 1) * B := by
    have hle : ∀ i ∈ Finset.range (a + 1),
        ‖iteratedFDeriv ℝ i (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
          (fun x => A.toTensor0SField x)) y‖ ≤ B := fun i hi =>
      hB i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans ha) y hy
    calc _ ≤ ∑ _i ∈ Finset.range (a + 1), B := Finset.sum_le_sum hle
      _ = ((a : ℝ) + 1) * B := by simp [Finset.card_range, nsmul_eq_mul]
      _ ≤ ((p : ℝ) + 1) * B := by gcongr
  have hCa : Cj a ≤ C := Finset.le_sup' Cj (Finset.mem_range.2 (Nat.lt_succ_of_le ha))
  calc tensor0SFiberNorm gRef ((extChartAt I c).symm y) (2 + a)
        (iteratedMetricCovariantDerivative gRef 2 (fun p => A.toTensor0SField p) a
          ((extChartAt I c).symm y))
      ≤ Cj a * ∑ i ∈ Finset.range (a + 1),
          ‖iteratedFDeriv ℝ i (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
            (fun x => A.toTensor0SField x)) y‖ := h1
    _ ≤ C * (((p : ℝ) + 1) * B) :=
        mul_le_mul hCa hsum (Finset.sum_nonneg fun _ _ => norm_nonneg _) hC0
    _ = C * ((p : ℝ) + 1) * B := by ring

/-- Equivalence between sequential convergence in `SymmTensor02Field I M` and uniform `C^∞`
convergence of all chart representations on compact subsets of charts
(`MapCInfConvergenceOnCompacts`). This formally justifies that the `C^∞` topology defined via
covariant derivatives coincides with the chart `C^∞` topology. -/
theorem SymmTensor02Field.tendsto_atTop_iff_mapCInfConvergenceOnCompacts
    [SigmaCompactSpace M]
    {A : ℕ → SymmTensor02Field I M} {A₀ : SymmTensor02Field I M} :
    Tendsto A atTop (𝓝 A₀) ↔
      ∀ c : M, MapCInfConvergenceOnCompacts (extChartAt I c).target
        (fun n => TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
          (fun x => (A n).toTensor0SField x))
        (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
          (fun x => A₀.toTensor0SField x)) := by
  classical
  obtain ⟨gRef⟩ := exists_smoothRiemannianMetric (I := I) (M := M)
  rw [SymmTensor02Field.tendsto_iff_fixed_reference gRef]
  constructor
  · intro h c K_E hKE hKt p ε hε
    obtain ⟨C, hC0, hbound⟩ := chart_iteratedFDeriv_le_tensor02Seminorm gRef c hKE hKt p
    have hKM := hKE.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKt)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h _ hKM p) (ε / (C + 1)) (by positivity)
    refine ⟨N, fun n hn r hr y hy => ?_⟩
    have hn' := hN n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (tensor02SeminormFun_nonneg gRef _ p (A n - A₀))] at hn'
    have hsub : (fun y => TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
          (fun x => (A n).toTensor0SField x) y -
        TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
          (fun x => A₀.toTensor0SField x) y) =
        TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
          (fun x => (A n - A₀).toTensor0SField x) := by
      rw [tensor0SModelInChart_sub]
      rfl
    rw [mapDerivNorm, hsub]
    calc ‖iteratedFDeriv ℝ r (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
          (fun x => (A n - A₀).toTensor0SField x)) y‖
        ≤ C * tensor02Seminorm gRef hKM p (A n - A₀) := hbound (A n - A₀) y hy r hr
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hn'.le hC0
      _ ≤ ε := by
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith [hε.le]
  · intro h K hK p
    rw [Metric.tendsto_atTop]
    intro ε hε
    have : LocallyCompactSpace E := inferInstance
    have hchart : ∀ x ∈ K, ∃ K_E : Set E, IsCompact K_E ∧
        K_E ⊆ (extChartAt I x).target ∧
        (extChartAt I x).symm '' interior K_E ∈ 𝓝 x := by
      intro x _
      have hopen : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
      have hx_mem : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
      obtain ⟨L_E, hLE_comp, hxLE, hLE_sub⟩ :=
        exists_compact_between isCompact_singleton hopen
          (Set.singleton_subset_iff.mpr hx_mem)
      refine ⟨L_E, hLE_comp, hLE_sub, ?_⟩
      have hpre : (extChartAt I x).source ∩ (extChartAt I x) ⁻¹' interior L_E ⊆
          (extChartAt I x).symm '' interior L_E := by
        intro z ⟨hzs, hzL⟩
        exact ⟨extChartAt I x z, hzL, (extChartAt I x).left_inv hzs⟩
      refine mem_of_superset ?_ hpre
      refine Filter.inter_mem (extChartAt_source_mem_nhds x) ?_
      exact (continuousAt_extChartAt x).preimage_mem_nhds
        (isOpen_interior.mem_nhds (hxLE (Set.mem_singleton _)))
    choose KE hKE_comp hKE_sub hKE_nhds using fun x : K => hchart x.1 x.2
    have hcover : K ⊆ ⋃ x : K, (extChartAt I x.1).symm '' interior (KE x) := fun y hy =>
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_of_mem_nhds (hKE_nhds ⟨y, hy⟩)⟩
    have hopen_int : ∀ x : K, IsOpen ((extChartAt I x.1).symm '' interior (KE x)) := by
      intro x
      have him : (extChartAt I x.1).symm '' interior (KE x) =
          (extChartAt I x.1).source ∩ (extChartAt I x.1) ⁻¹' interior (KE x) := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hwt := hKE_sub x (interior_subset hw)
          refine ⟨(extChartAt I x.1).map_target hwt, ?_⟩
          rw [Set.mem_preimage, (extChartAt I x.1).right_inv hwt]
          exact hw
        · rintro ⟨hzs, hzL⟩
          exact ⟨extChartAt I x.1 z, hzL, (extChartAt I x.1).left_inv hzs⟩
      rw [him]
      exact (continuousOn_extChartAt x.1).isOpen_inter_preimage
        (isOpen_extChartAt_source x.1) isOpen_interior
    obtain ⟨T, hT⟩ := hK.elim_finite_subcover
      (fun x : K => (extChartAt I x.1).symm '' interior (KE x)) hopen_int hcover
    have hpiece : ∀ x : K, ∃ Nx : ℕ, ∀ n ≥ Nx,
        tensor02Seminorm gRef ((hKE_comp x).image_of_continuousOn
          ((continuousOn_extChartAt_symm x.1).mono (hKE_sub x))) p (A n - A₀) < ε := by
      intro x
      obtain ⟨C, hC0, hbound⟩ :=
        tensor02Seminorm_le_chart_iteratedFDeriv gRef x.1 (hKE_comp x) (hKE_sub x) p
      obtain ⟨Nx, hNx⟩ := h x.1 (KE x) (hKE_comp x) (hKE_sub x) p (ε / (2 * (C + 1)))
        (by positivity)
      refine ⟨Nx, fun n hn => ?_⟩
      have hB : ∀ i ≤ p, ∀ y ∈ KE x,
          ‖iteratedFDeriv ℝ i (TensorLieDeriv.tensor0SModelInChart (I := I) 2 x.1
            (fun z => (A n - A₀).toTensor0SField z)) y‖ ≤ ε / (2 * (C + 1)) := by
        intro i hi y hy
        have hsub : TensorLieDeriv.tensor0SModelInChart (I := I) 2 x.1
              (fun z => (A n - A₀).toTensor0SField z) =
            (fun y => TensorLieDeriv.tensor0SModelInChart (I := I) 2 x.1
                (fun z => (A n).toTensor0SField z) y -
              TensorLieDeriv.tensor0SModelInChart (I := I) 2 x.1
                (fun z => A₀.toTensor0SField z) y) := by
          rw [tensor0SModelInChart_sub]
          rfl
        rw [hsub]
        exact hNx n hn i hi y hy
      calc tensor02Seminorm gRef ((hKE_comp x).image_of_continuousOn
            ((continuousOn_extChartAt_symm x.1).mono (hKE_sub x))) p (A n - A₀)
          ≤ C * (ε / (2 * (C + 1))) := hbound (A n - A₀) hB (by positivity)
        _ < ε := by
            rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
            nlinarith [hC0, hε]
    choose N hN using hpiece
    refine ⟨T.sup N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tensor02SeminormFun_nonneg gRef K p (A n - A₀))]
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hKne
      obtain ⟨x₀, hx₀, _⟩ := Set.mem_iUnion₂.mp (hT hz₀)
      have hTne : T.Nonempty := ⟨x₀, hx₀⟩
      let M0 : ℝ := T.sup' hTne (fun x => tensor02Seminorm gRef
        ((hKE_comp x).image_of_continuousOn
          ((continuousOn_extChartAt_symm x.1).mono (hKE_sub x))) p (A n - A₀))
      have hM0_nn : 0 ≤ M0 := by
        have h0 := tensor02SeminormFun_nonneg gRef
          ((extChartAt I x₀.1).symm '' KE x₀) p (A n - A₀)
        rw [← tensor02Seminorm_apply gRef ((hKE_comp x₀).image_of_continuousOn
          ((continuousOn_extChartAt_symm x₀.1).mono (hKE_sub x₀)))] at h0
        exact h0.trans (Finset.le_sup' (fun x => tensor02Seminorm gRef
          ((hKE_comp x).image_of_continuousOn
            ((continuousOn_extChartAt_symm x.1).mono (hKE_sub x))) p (A n - A₀)) hx₀)
      have hM0_lt : M0 < ε := by
        rw [Finset.sup'_lt_iff]
        intro x hx
        exact hN x n ((Finset.le_sup hx).trans hn)
      refine lt_of_le_of_lt ?_ hM0_lt
      refine tensor02SeminormFun_le_of_forall gRef K p (A n - A₀) hM0_nn (fun a ha z hz => ?_)
      obtain ⟨x, hxT, y, hy, rfl⟩ := Set.mem_iUnion₂.mp (hT hz)
      have hle : tensor02CovDerivNormWith (I := I) a (A n - A₀).toTensor0SField gRef gRef
          ((extChartAt I x.1).symm y) ≤
          tensor02Seminorm gRef ((hKE_comp x).image_of_continuousOn
            ((continuousOn_extChartAt_symm x.1).mono (hKE_sub x))) p (A n - A₀) := by
        rw [tensor02Seminorm_apply]
        exact tensor02CovDerivNormWith_le_tensor02SeminormFun gRef
          ((hKE_comp x).image_of_continuousOn
            ((continuousOn_extChartAt_symm x.1).mono (hKE_sub x)))
          ha ⟨y, interior_subset hy, rfl⟩ (A n - A₀)
      exact hle.trans (Finset.le_sup' (fun x => tensor02Seminorm gRef
        ((hKE_comp x).image_of_continuousOn
          ((continuousOn_extChartAt_symm x.1).mono (hKE_sub x))) p (A n - A₀)) hxT)
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      simpa [tensor02SeminormFun] using hε

end ChartEquivalence

section OpenEmbeddingAndContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

attribute [local instance] DifferentialGeometry.Analysis.completeSpace_of_finiteDimensional

omit [T2Space M] in
/-- The embedding `Met.toSymmTensor02Field : Met I M → SymmTensor02Field I M` is injective. -/
theorem Met.toSymmTensor02Field_injective :
    Function.Injective (Met.toSymmTensor02Field (I := I) (M := M)) := by
  intro g h hgh
  ext x v w
  have := congrArg (fun T : SymmTensor02Field I M => T.apply x v w) hgh
  simpa only [Met.toSymmTensor02Field_apply] using this

/-- `Met.toSymmTensor02Field` is a topological embedding. -/
theorem Met.isEmbedding_toSymmTensor02Field :
    IsEmbedding (Met.toSymmTensor02Field (I := I) (M := M)) :=
  ⟨Met.isInducing_toSymmTensor02Field, Met.toSymmTensor02Field_injective⟩

omit [T2Space M] in
/-- The image of `Met.toSymmTensor02Field` is precisely the cone of positive-definite smooth
symmetric `(0,2)`-tensor fields. -/
theorem Met.range_toSymmTensor02Field :
    Set.range (Met.toSymmTensor02Field (I := I) (M := M)) =
      {A : SymmTensor02Field I M | IsPosDefTensor02 A} := by
  ext A
  constructor
  · rintro ⟨g, rfl⟩
    exact g.isPosDef_toSymmTensor02Field
  · intro hpos
    exact ⟨A.toMet hpos, A.toMet_toSymmTensor02Field hpos⟩

/-- Pointwise bound: if `|A - g|_{g}(x) < 1` at `x : M`, then `A` is positive definite at `x`.
Uses `Tensor0SBundle.abs_apply_le_sqrt_normSq_mul_prod`. -/
lemma isPosDefAt_of_tensor02CovDerivNormWith_zero_lt_one
    (g : SmoothRiemannianMetric I M) (A : SymmTensor02Field I M) (x : M)
    (hsmall : tensor02CovDerivNormWith (I := I) 0
      (A - g.toSymmTensor02Field).toTensor0SField g g x < 1)
    {v : TangentSpace I x} (hv : v ≠ 0) :
    0 < A.apply x v v := by
  have hb := abs_apply_le_sqrt_normSq_mul_prod (I := I) g x 2
    ((A - g.toSymmTensor02Field).toTensor0SField x) ![v, v]
  have hev : (A - g.toSymmTensor02Field).toTensor0SField x ![v, v] =
      A.apply x v v - g.inner x v v := by
    change (A.toTensor0SField x - g.toSymmTensor02Field.toTensor0SField x) ![v, v] = _
    rw [Tensor0SSpace.sub_apply]
    exact congrArg₂ (· - ·) rfl (g.toSymmTensor02Field_apply x v v)
  have hgnn : 0 ≤ g.inner x v v := metric_inner_self_nonneg g x v
  have hgpos : 0 < g.inner x v v := g.pos x v hv
  rw [hev, Fin.prod_univ_two] at hb
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.mul_self_sqrt hgnn] at hb
  have hnorm : Real.sqrt (normSq0S (I := I) g x 2
      ((A - g.toSymmTensor02Field).toTensor0SField x)) < 1 := hsmall
  have hlt : |A.apply x v v - g.inner x v v| < g.inner x v v := by
    calc |A.apply x v v - g.inner x v v|
        ≤ Real.sqrt (normSq0S (I := I) g x 2
            ((A - g.toSymmTensor02Field).toTensor0SField x)) * g.inner x v v := hb
      _ < 1 * g.inner x v v := mul_lt_mul_of_pos_right hnorm hgpos
      _ = g.inner x v v := one_mul _
  linarith [(abs_lt.mp hlt).1]

/-- On a compact manifold `M`, any symmetric `(0,2)`-tensor `A` within `C^0` seminorm `< 1` of a
metric `g` is positive definite. -/
theorem isPosDefTensor02_of_seminorm_sub_lt_one [CompactSpace M]
    (g : Met I M) (A : SymmTensor02Field I M)
    (hsmall : tensor02Seminorm g.toMetric isCompact_univ 0 (A - g.toSymmTensor02Field) < 1) :
    IsPosDefTensor02 A := by
  intro x v hv
  refine isPosDefAt_of_tensor02CovDerivNormWith_zero_lt_one g.toMetric A x ?_ hv
  exact lt_of_le_of_lt
    (tensor02CovDerivNormWith_le_tensor02SeminormFun g.toMetric isCompact_univ
      (le_refl 0) (Set.mem_univ x) (A - g.toSymmTensor02Field))
    hsmall

/-- On a compact manifold `M`, the image of `Met.toSymmTensor02Field` is open in
`SymmTensor02Field I M` (`paper/generic-type-i.tex`, line 514). -/
theorem Met.isOpen_range_toSymmTensor02Field [CompactSpace M] :
    IsOpen (Set.range (Met.toSymmTensor02Field (I := I) (M := M))) := by
  rw [(withSeminorms_tensor02SeminormFamily (I := I) (M := M)).isOpen_iff_mem_balls]
  intro A₀ hA₀
  rw [Met.range_toSymmTensor02Field] at hA₀ ⊢
  let g₀ : Met I M := A₀.toMet hA₀
  refine ⟨{⟨g₀.toMetric, Set.univ, isCompact_univ, 0⟩}, 1, zero_lt_one, fun A hA => ?_⟩
  simp only [Finset.sup_singleton, Seminorm.mem_ball, tensor02SeminormFamily,
    tensor02Seminorm_apply] at hA
  refine isPosDefTensor02_of_seminorm_sub_lt_one g₀ A ?_
  simpa [g₀] using hA

/-- On a compact manifold `M`, `Met.toSymmTensor02Field` is an open embedding. -/
theorem Met.isOpenEmbedding_toSymmTensor02Field [CompactSpace M] :
    IsOpenEmbedding (Met.toSymmTensor02Field (I := I) (M := M)) :=
  ⟨Met.isEmbedding_toSymmTensor02Field, Met.isOpen_range_toSymmTensor02Field⟩

/-- On a compact manifold `M`, `Met I M` is homeomorphic to an open subset of the locally convex
space `SymmTensor02Field I M`. -/
def Met.homeomorphRange [CompactSpace M] :
    Met I M ≃ₜ Set.range (Met.toSymmTensor02Field (I := I) (M := M)) :=
  Met.isEmbedding_toSymmTensor02Field.toHomeomorph

/-- Joint continuity of positive scalar multiplication `(c, g) ↦ c • g` on `(0, ∞) × Met I M`. -/
theorem Met.continuous_scale :
    Continuous (fun p : Set.Ioi (0 : ℝ) × Met I M => p.2.scale p.1.1 p.1.2) := by
  rw [Met.isInducing_toSymmTensor02Field.continuous_iff]
  have heq : (Met.toSymmTensor02Field ∘
      fun p : Set.Ioi (0 : ℝ) × Met I M => p.2.scale p.1.1 p.1.2) =
      fun p => (p.1 : ℝ) • p.2.toSymmTensor02Field := by
    funext p
    exact Met.toSymmTensor02Field_scale p.1.1 p.1.2 p.2
  rw [heq]
  exact (continuous_subtype_val.comp continuous_fst).smul
    (Met.isInducing_toSymmTensor02Field.continuous.comp continuous_snd)

/-- Continuity of `c ↦ c • g` on `(0, ∞)` for a fixed metric `g`. -/
theorem Met.continuous_scale_left (g : Met I M) :
    Continuous (fun c : Set.Ioi (0 : ℝ) => g.scale c.1 c.2) :=
  Met.continuous_scale.comp (continuous_id.prodMk continuous_const)

/-- Continuity of an affine line `x ↦ g + x • v` on the subtype of parameters `x : ℝ` where
`g + x • v` is positive definite (`paper/generic-type-i.tex`, line 17879). -/
theorem Met.continuous_addSmul (g : Met I M) (v : SymmTensor02Field I M) :
    Continuous (fun x : {x : ℝ // IsPosDefTensor02 (g.toSymmTensor02Field + x • v)} =>
      g.addSmul v x.1 x.2) := by
  rw [Met.isInducing_toSymmTensor02Field.continuous_iff]
  have heq : (Met.toSymmTensor02Field ∘
      fun x : {x : ℝ // IsPosDefTensor02 (g.toSymmTensor02Field + x • v)} =>
        g.addSmul v x.1 x.2) =
      fun x => g.toSymmTensor02Field + x.1 • v := by
    funext x
    exact Met.toSymmTensor02Field_addSmul g v x.1 x.2
  rw [heq]
  exact continuous_const.add (continuous_subtype_val.smul continuous_const)

/-- Continuity on `S ⊆ ℝ` of any map `f : ℝ → Met I M` agreeing with `g + x • v` on `S`. -/
theorem Met.continuousOn_of_eq_addSmul {S : Set ℝ} (g : Met I M) (v : SymmTensor02Field I M)
    (f : ℝ → Met I M)
    (hf : ∀ x ∈ S, (f x).toSymmTensor02Field = g.toSymmTensor02Field + x • v) :
    ContinuousOn f S := by
  rw [Met.isInducing_toSymmTensor02Field.continuousOn_iff]
  refine ((continuousOn_const (c := g.toSymmTensor02Field)).add
    (continuousOn_id.smul (continuousOn_const (c := v)))).congr ?_
  intro x hx
  exact hf x hx

/-- On a compact manifold `M`, for every metric `g` and symmetric tensor `v`, there is `δ > 0`
such that `g + x • v` is positive definite for all `|x| < δ`. -/
theorem Met.exists_pos_ball_isPosDef [CompactSpace M]
    (g : Met I M) (v : SymmTensor02Field I M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball (0 : ℝ) δ,
      IsPosDefTensor02 (g.toSymmTensor02Field + x • v) := by
  let N : ℝ := tensor02Seminorm g.toMetric isCompact_univ 0 v
  refine ⟨(N + 1)⁻¹, inv_pos.mpr (by positivity), fun x hx => ?_⟩
  refine isPosDefTensor02_of_seminorm_sub_lt_one g (g.toSymmTensor02Field + x • v) ?_
  rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs]
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
  have hN0 : 0 ≤ N := apply_nonneg _ _
  calc |x| * N < (N + 1)⁻¹ * (N + 1) := by
        by_cases hNpos : N = 0
        · simp [hNpos]
        · have hNgt : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hNpos)
          calc |x| * N < (N + 1)⁻¹ * N := mul_lt_mul_of_pos_right hx hNgt
            _ ≤ (N + 1)⁻¹ * (N + 1) := by gcongr; linarith
    _ = 1 := inv_mul_cancel₀ (by positivity)

end OpenEmbeddingAndContinuity

section SeparationAndCountability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

attribute [local instance] DifferentialGeometry.Analysis.completeSpace_of_finiteDimensional

/-- On a `σ`-compact Hausdorff manifold, `SymmTensor02Field I M` is Hausdorff (`T2Space`). -/
instance instT2SpaceSymmTensor02Field [SigmaCompactSpace M] :
    T2Space (SymmTensor02Field I M) := by
  obtain ⟨gRef⟩ := exists_smoothRiemannianMetric (I := I) (M := M)
  have hsep : ∀ A : SymmTensor02Field I M, A ≠ 0 →
      ∃ idx : {K : Set M // IsCompact K} × ℕ,
        tensor02SeminormFamilyOf (I := I) (M := M) gRef idx A ≠ 0 := by
    intro A hA
    have hx : ∃ x : M, A.toTensor0SField x ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hA
      apply SymmTensor02Field.ext
      ext x v
      simp [hnone x]
    obtain ⟨x, hx⟩ := hx
    refine ⟨⟨⟨{x}, isCompact_singleton⟩, 0⟩, fun hzero => hx ?_⟩
    have hle : tensor02CovDerivNormWith (I := I) 0 A.toTensor0SField gRef gRef x ≤ 0 := by
      rw [← hzero]
      exact tensor02CovDerivNormWith_le_tensor02SeminormFun gRef isCompact_singleton
        (le_refl 0) (Set.mem_singleton x) A
    have h0 : tensor02CovDerivNormWith (I := I) 0 A.toTensor0SField gRef gRef x = 0 :=
      le_antisymm hle (Real.sqrt_nonneg _)
    unfold tensor02CovDerivNormWith at h0
    rw [Real.sqrt_eq_zero (normSq0S_nonneg gRef x 2 _)] at h0
    exact (normSq0S_eq_zero_iff gRef x 2 _).mp h0
  have : T1Space (SymmTensor02Field I M) :=
    (withSeminorms_tensor02SeminormFamilyOf (I := I) (M := M) gRef).T1_of_separating hsep
  exact IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr isClosed_singleton

/-- On a `σ`-compact Hausdorff manifold, `Met I M` is Hausdorff (`T2Space`). -/
instance instT2SpaceMet [SigmaCompactSpace M] : T2Space (Met I M) :=
  Met.isEmbedding_toSymmTensor02Field.t2Space

/-- On a compact Hausdorff manifold, `SymmTensor02Field I M` is first-countable. -/
instance instFirstCountableTopologySymmTensor02Field [CompactSpace M] :
    FirstCountableTopology (SymmTensor02Field I M) := by
  obtain ⟨gRef⟩ := exists_smoothRiemannianMetric (I := I) (M := M)
  exact (withSeminorms_tensor02CompactSeminormFamily (I := I) (M := M) gRef).firstCountableTopology

/-- On a compact Hausdorff manifold, `Met I M` is first-countable. -/
instance instFirstCountableTopologyMet [CompactSpace M] :
    FirstCountableTopology (Met I M) :=
  Met.isInducing_toSymmTensor02Field.firstCountableTopology

/-- On a compact Hausdorff manifold, `SymmTensor02Field I M` is pseudometrizable (and since it is
`T2Space`, it is metrizable). -/
instance instPseudoMetrizableSpaceSymmTensor02Field [CompactSpace M] :
    _root_.TopologicalSpace.PseudoMetrizableSpace (SymmTensor02Field I M) := by
  let : UniformSpace (SymmTensor02Field I M) :=
    IsTopologicalAddGroup.rightUniformSpace (SymmTensor02Field I M)
  have : IsUniformAddGroup (SymmTensor02Field I M) := isUniformAddGroup_of_addCommGroup
  have : (𝓤 (SymmTensor02Field I M)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  exact UniformSpace.pseudoMetrizableSpace

/-- On a compact Hausdorff manifold, `Met I M` is pseudometrizable (and since it is `T2Space`,
it is metrizable). -/
instance instPseudoMetrizableSpaceMet [CompactSpace M] :
    _root_.TopologicalSpace.PseudoMetrizableSpace (Met I M) :=
  Met.isInducing_toSymmTensor02Field.pseudoMetrizableSpace

end SeparationAndCountability

end DifferentialGeometry.SpaceOfMetrics
