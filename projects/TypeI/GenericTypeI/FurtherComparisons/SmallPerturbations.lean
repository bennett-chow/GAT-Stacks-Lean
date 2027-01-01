/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Defs.FurtherComparisons
public import GenericTypeI.Statements.Section16
public import DGExt.Geometry.Metric.SpaceOfMetrics.Baire
public import DifferentialGeometry.Geometry.Connection.MetricTrace.IteratedCovariantCalculus
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 16: small perturbations and the linear algebra of joint responses

This file formalizes the measure-theoretic and functional-analytic cores of
`cor:small-perturbations`, `cor:joint-fast-responses` and the Baire-category half of
`prop:genuine-type-ii-kernel-count` in `paper/generic-type-i.tex` (lines 26383--26525 and
26805--26818).

Main results:

* `exists_hilbertCubeMap`: the explicit fast-decaying series `Φ(t) = ∑' j, t_j ε_j e_j` is
  continuous on the Hilbert cube, affine on coordinate lines, and maps the cube into any
  prescribed neighborhood of `0`.
* `corSmallPerturbations_of_closedCover` and `corSmallPerturbations_of_uniformClosedCover`:
  the Hilbert-cube construction of the probability measure and the Fubini argument showing that
  a closed cover with null affine sections is null.
* `not_corSmallPerturbationsStatement`: the statement without the positive-definiteness of
  the base tensor `w` is false; the faithful version assumes `IsPosDefTensor02 w`.
* `jointMap_surjective_of_linearIndependent` and
  `exists_rightInverse_of_linearIndependent`: the linear algebra behind `cor:joint-fast-responses`.
* `meagre_union_ker_of_countable`: the Baire-category half of
  `prop:genuine-type-ii-kernel-count`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open DifferentialGeometry
open DifferentialGeometry.SpaceOfMetrics
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.CheegerGromovCompactness
open scoped BigOperators ENNReal Topology Manifold ContDiff

namespace GenericTypeI

/-! ## Linear algebra of joint responses (`cor:joint-fast-responses`) -/

section LinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The joint map `v ↦ (T₁ v, L₁ v, …, T_r v, L_r v)` of `cor:joint-fast-responses`, with
the two coordinates of each index packaged as a pair. -/
def jointMap {r : ℕ} (T L : Fin r → V →ₗ[ℝ] ℝ) : V →ₗ[ℝ] (Fin r → ℝ × ℝ) where
  toFun v i := (T i v, L i v)
  map_add' v w := by
    ext i <;> simp [map_add]
  map_smul' c v := by
    ext i <;> simp [map_smul]

@[simp]
lemma jointMap_apply {r : ℕ} (T L : Fin r → V →ₗ[ℝ] ℝ) (v : V) (i : Fin r) :
    jointMap T L v i = (T i v, L i v) :=
  rfl

/-- The `2r` functionals of `cor:joint-fast-responses`, indexed by `Fin r × Bool`, where
`true` selects the axial functional and `false` the time functional. -/
def pairFamily {r : ℕ} (T L : Fin r → V →ₗ[ℝ] ℝ) (p : Fin r × Bool) : V →ₗ[ℝ] ℝ :=
  if p.2 then L p.1 else T p.1

@[simp]
lemma pairFamily_false {r : ℕ} (T L : Fin r → V →ₗ[ℝ] ℝ) (i : Fin r) :
    pairFamily T L (i, false) = T i := by
  simp [pairFamily]

@[simp]
lemma pairFamily_true {r : ℕ} (T L : Fin r → V →ₗ[ℝ] ℝ) (i : Fin r) :
    pairFamily T L (i, true) = L i := by
  simp [pairFamily]

/-- A linear functional on a finite product of copies of `ℝ` is the sum of its values on the
standard basis vectors times the coordinate projections. -/
lemma eq_sum_single_smul_proj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : (ι → ℝ) →ₗ[ℝ] ℝ) :
    φ = ∑ i, (φ (Pi.single i 1)) • LinearMap.proj i := by
  apply LinearMap.ext
  intro x
  have hx : x = ∑ i, x i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
    rw [← Finset.univ_sum_single (x : ι → ℝ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext k
    by_cases hik : k = i <;> simp [Pi.single_apply, hik]
  rw [hx, map_sum]
  simp only [map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply]
  rw [← hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- If finitely many linear functionals on `V` are linearly independent, then the coordinate
map `v ↦ (L i v)` is surjective onto `ι → ℝ`. -/
theorem pi_surjective_of_linearIndependent {ι : Type*} [Fintype ι]
    (s : Finset ι) (hs : s = Finset.univ)
    (L : ι → V →ₗ[ℝ] ℝ) (hL : LinearIndependent ℝ L) :
    Function.Surjective (fun v : V => fun i => L i v) := by
  classical
  change Function.Surjective (LinearMap.pi L)
  rw [← LinearMap.dualMap_injective_iff]
  intro φ ψ hφψ
  have hzero : (φ - ψ).comp (LinearMap.pi L) = 0 := by
    rw [LinearMap.sub_comp]
    exact sub_eq_zero.mpr hφψ
  have hcoeff : ∀ i, (φ - ψ) (Pi.single i 1) = 0 := by
    intro i
    have hsum : ∑ j, ((φ - ψ) (Pi.single j 1)) • L j = 0 := by
      apply LinearMap.ext
      intro v
      have hpoint : ((φ - ψ).comp (LinearMap.pi L)) v = 0 := by
        rw [hzero]
        rfl
      have hpoint' : (φ - ψ) (fun j => L j v) = 0 := by
        rw [LinearMap.comp_apply] at hpoint
        change (φ - ψ) (fun j => L j v) = 0 at hpoint
        exact hpoint
      -- Expand `(φ - ψ)` on the coordinate vector `(L j v)`.
      have hexp := congrArg (fun g : (ι → ℝ) →ₗ[ℝ] ℝ => g (fun j => L j v))
        (eq_sum_single_smul_proj (φ - ψ))
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul] at hexp
      rw [hpoint'] at hexp
      simpa [LinearMap.pi_apply, mul_comm] using hexp.symm
    have hsum' : ∑ j ∈ s, ((φ - ψ) (Pi.single j 1)) • L j = 0 := by
      rw [hs]
      simpa using hsum
    have hzero' := (linearIndependent_iff'.mp hL) s
      (fun j => (φ - ψ) (Pi.single j 1)) hsum'
    exact hzero' i (by rw [hs]; simp)
  apply LinearMap.ext
  intro x
  have hexp := congrArg (fun g : (ι → ℝ) →ₗ[ℝ] ℝ => g x)
    (eq_sum_single_smul_proj (φ - ψ))
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul] at hexp
  simp only [hcoeff, zero_mul, Finset.sum_const_zero, LinearMap.sub_apply,
    sub_eq_zero] at hexp
  exact hexp

/-- The joint map of `cor:joint-fast-responses` is surjective when the `2r` functionals are
linearly independent. -/
theorem jointMap_surjective_of_linearIndependent {r : ℕ}
    (T L : Fin r → V →ₗ[ℝ] ℝ)
    (h : LinearIndependent ℝ (pairFamily T L)) :
    Function.Surjective (jointMap T L) := by
  have hcoord : Function.Surjective
      (fun v : V => fun p : Fin r × Bool => pairFamily T L p v) :=
    pi_surjective_of_linearIndependent Finset.univ rfl (pairFamily T L) h
  intro y
  obtain ⟨v, hv⟩ := hcoord (fun p : Fin r × Bool =>
    if p.2 then (y p.1).2 else (y p.1).1)
  refine ⟨v, ?_⟩
  funext i
  exact Prod.ext (by simpa [jointMap, pairFamily] using congrFun hv (i, false))
    (by simpa [jointMap, pairFamily] using congrFun hv (i, true))

/-- If the `2r` joint functionals are linearly independent, then the joint map admits
an `ℝ`-linear right inverse, packaged in the curried form used by
`CorJointFastResponsesStatement`. -/
theorem exists_rightInverse_of_linearIndependent {r : ℕ}
    (T L : Fin r → V →ₗ[ℝ] ℝ)
    (h : LinearIndependent ℝ (pairFamily T L)) :
    ∃ rightInverse : (Fin r → ℝ) → (Fin r → ℝ) → V,
      (∀ (cT cL : Fin r → ℝ) (i : Fin r),
        T i (rightInverse cT cL) = cT i ∧ L i (rightInverse cT cL) = cL i) ∧
      (∀ (cT cT' cL cL' : Fin r → ℝ),
        rightInverse (cT + cT') (cL + cL') =
          rightInverse cT cL + rightInverse cT' cL') ∧
      (∀ (a : ℝ) (cT cL : Fin r → ℝ),
        rightInverse (a • cT) (a • cL) = a • rightInverse cT cL) := by
  have hsurj : Function.Surjective (jointMap T L) :=
    jointMap_surjective_of_linearIndependent T L h
  obtain ⟨rightInv, hright⟩ :=
    LinearMap.exists_rightInverse_of_surjective (jointMap T L)
      (LinearMap.range_eq_top.mpr hsurj)
  let rightInverse : (Fin r → ℝ) → (Fin r → ℝ) → V :=
    fun cT cL => rightInv (fun i => (cT i, cL i))
  refine ⟨rightInverse, ?_, ?_, ?_⟩
  · intro cT cL i
    have hpoint := congrFun (congrArg (fun g : (Fin r → ℝ × ℝ) →ₗ[ℝ] (Fin r → ℝ × ℝ) =>
      g (fun i => (cT i, cL i))) hright) i
    have hpair : jointMap T L (rightInverse cT cL) i = (cT i, cL i) := by
      simpa [rightInverse] using hpoint
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  · intro cT cT' cL cL'
    simp only [rightInverse]
    have harg : (fun i => ((cT + cT') i, (cL + cL') i)) =
        (fun i => (cT i, cL i)) + (fun i => (cT' i, cL' i)) := by
      funext i
      rfl
    rw [harg, map_add]
  · intro a cT cL
    simp only [rightInverse]
    have harg : (fun i => ((a • cT) i, (a • cL) i)) =
        a • (fun i => (cT i, cL i)) := by
      funext i
      rfl
    rw [harg, map_smul]

end LinearAlgebra

/-! ## The Hilbert-cube product measure and Fubini sections -/

section CubeMeasure

@[simp] lemma piOption_symm_none {ι : Type*} {X : Option ι → Type*} [∀ a, MeasurableSpace (X a)]
    (y : (i : ι) → X (some i)) (z : X none) :
    (MeasurableEquiv.piOptionEquivProd X).symm (y, z) none = z := by
  change (Equiv.piOptionEquivProd (β := X)).symm (z, y) none = z
  simp

@[simp] lemma piOption_symm_some {ι : Type*} {X : Option ι → Type*} [∀ a, MeasurableSpace (X a)]
    (y : (i : ι) → X (some i)) (z : X none) (i : ι) :
    (MeasurableEquiv.piOptionEquivProd X).symm (y, z) (some i) = y i := by
  change (Equiv.piOptionEquivProd (β := X)).symm (z, y) (some i) = y i
  simp

lemma infinitePi_option_map_piOptionEquivProd
    {ι : Type*} {X : Option ι → Type*} [∀ a, MeasurableSpace (X a)]
    (ν : ∀ a, Measure (X a)) [∀ a, IsProbabilityMeasure (ν a)] :
    ((Measure.infinitePi fun i : ι => ν (some i)).prod (ν none)).map
        (MeasurableEquiv.piOptionEquivProd X).symm = Measure.infinitePi ν := by
  classical
  refine Measure.eq_infinitePi (μ := ν) ?_
  intro s t ht
  have hpre : (MeasurableEquiv.piOptionEquivProd X).symm ⁻¹' Set.pi s t =
      (Set.pi (s.eraseNone) (fun i => t (some i))) ×ˢ
        (if h : none ∈ s then t none else Set.univ) := by
    ext p
    rcases p with ⟨y, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have hh := h (some i) (by simpa using hi)
        rwa [piOption_symm_some] at hh
      · by_cases hn : none ∈ s
        · have hh := h none hn
          rw [piOption_symm_none] at hh
          simpa [hn] using hh
        · simp [hn]
    · rintro ⟨hy, hz⟩ a ha
      cases a with
      | none =>
          by_cases hn : none ∈ s
          · rw [piOption_symm_none]
            simpa [hn] using hz
          · exact absurd ha hn
      | some i =>
          rw [piOption_symm_some]
          exact hy i (by simpa using ha)
  rw [Measure.map_apply (MeasurableEquiv.measurable _)
      (MeasurableSet.pi s.countable_toSet (fun a _ => ht a)),
    hpre, Measure.prod_prod]
  have hpi : Measure.infinitePi (fun i : ι => ν (some i))
      (Set.pi (s.eraseNone) (fun i => t (some i))) =
      ∏ i ∈ s.eraseNone, ν (some i) (t (some i)) := by
    refine Measure.infinitePi_pi _ ?_
    intro i hi
    exact ht (some i)
  rw [hpi]
  by_cases hn : none ∈ s
  · have hs : s = Finset.insertNone s.eraseNone := by
      rw [Finset.insertNone_eraseNone, Finset.insert_eq_of_mem hn]
    rw [hs, Finset.prod_insertNone]
    simp [hn, mul_comm]
  · have hs : s = (s.eraseNone).map Function.Embedding.some := by
      rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem hn]
    rw [hs, Finset.prod_map, Function.Embedding.some_apply]
    simp [hn]


end CubeMeasure

/-! ## Countable unions of kernels are meagre (`prop:genuine-type-ii-kernel-count`) -/

section MeagreKernels

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- The complement of the set where a countable family of nonzero continuous linear functionals
is simultaneously nonzero is meagre: it is the countable union of the closed, nowhere dense
kernels.  This is the Baire-category content of `prop:genuine-type-ii-kernel-count`
(`paper/generic-type-i.tex`, lines 26805--26818). -/
theorem meagre_union_ker_of_countable
    (L : ℕ → E →L[ℝ] ℝ) (hL : ∀ n, L n ≠ 0) :
    IsMeagre {v : E | ∀ n, L n v ≠ 0}ᶜ := by
  have hset : {v : E | ∀ n, L n v ≠ 0}ᶜ = ⋃ n, {v : E | L n v = 0} := by
    ext v
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      by_contra hnone
      apply h
      intro n
      by_contra hn
      exact hnone ⟨n, by simpa using hn⟩
    · rintro ⟨n, hn⟩ h
      exact h n hn
  rw [hset]
  refine isMeagre_iUnion fun n => ?_
  have hker : IsClosed {v : E | L n v = 0} := (L n).isClosed_ker
  have hproper : LinearMap.ker (L n).toLinearMap ≠ ⊤ := by
    intro htop
    apply hL n
    ext v
    have hv : v ∈ LinearMap.ker (L n).toLinearMap := by
      rw [htop]
      exact Submodule.mem_top
    simpa [LinearMap.mem_ker] using hv
  have hempty : interior {v : E | L n v = 0} = ∅ := by
    by_contra hne
    have hnon : (interior (LinearMap.ker (L n).toLinearMap : Set E)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (fun hzero => hne hzero)
    exact hproper (Submodule.eq_top_of_nonempty_interior' _ hnon)
  exact (hker.isNowhereDense_iff.mpr hempty).isMeagre

end MeagreKernels

/-! ## The missing positive-definiteness hypothesis in `cor:small-perturbations` -/

section Counterexample



variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]

omit [ConnectedSpace M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M] in
/-- Pointwise evaluation of a symmetric two-tensor is bounded by its `C^0` seminorm times the
squared length of the test vector. -/
lemma abs_apply_le_seminorm
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (x : M) (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)
    (A : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    |A.apply x u u| ≤ g.toMetric.inner x u u *
      tensor02Seminorm g.toMetric isCompact_univ 0 A := by
  have hb := Tensor0SBundle.abs_apply_le_sqrt_normSq_mul_prod
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) g.toMetric x 2 (A.toTensor0SField x) ![u, u]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.prod_univ_two,
    Real.mul_self_sqrt (metric_inner_self_nonneg g.toMetric x u)] at hb
  have hnorm : Real.sqrt (normSq0S (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      g.toMetric x 2 (A.toTensor0SField x)) =
      tensor02CovDerivNormWith (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 0
        A.toTensor0SField g.toMetric g.toMetric x := rfl
  rw [hnorm] at hb
  calc
    |A.apply x u u| ≤ tensor02CovDerivNormWith (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 0
        A.toTensor0SField g.toMetric g.toMetric x * g.toMetric.inner x u u := hb
    _ ≤ tensor02Seminorm g.toMetric isCompact_univ 0 A * g.toMetric.inner x u u :=
      mul_le_mul_of_nonneg_right
        (tensor02CovDerivNormWith_le_tensor02SeminormFun g.toMetric isCompact_univ
          (le_refl 0) (Set.mem_univ x) A)
        (metric_inner_self_nonneg g.toMetric x u)
    _ = g.toMetric.inner x u u * tensor02Seminorm g.toMetric isCompact_univ 0 A := by
      ring

local instance measurableSpaceSymmTensor02Field :
    MeasurableSpace (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
  borel (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)

local instance borelSpaceSymmTensor02Field :
    BorelSpace (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) := ⟨rfl⟩

/-- `cor:small-perturbations` without the hypothesis `IsPosDefTensor02 w` is false: the
conclusion requires `w + v` to be positive definite for every `v` in a compact set of full
measure contained in every prescribed neighborhood of `0`.  For `w = -g`, where `g` is any
metric, no sufficiently small neighborhood of `0` contains such a `v`. -/
theorem not_corSmallPerturbationsStatement :
    ¬ CorSmallPerturbationsStatement (M := M) := by
  intro hstat
  classical
  obtain ⟨g₀⟩ := DifferentialGeometry.SpaceOfMetrics.exists_smoothRiemannianMetric
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
  let g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M := ⟨g₀⟩
  let w : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
    -g.toSymmTensor02Field
  let p : Seminorm ℝ (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
    tensor02Seminorm g.toMetric isCompact_univ 0
  let U : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
    {v | p v < 1 / 2}
  have hU : U ∈ 𝓝 (0 : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) := by
    have hcont : Continuous p :=
      (withSeminorms_tensor02CompactSeminormFamily g.toMetric).continuous_seminorm 0
    have hpre : U = p ⁻¹' Set.Iio (1 / 2 : ℝ) := rfl
    rw [hpre]
    exact (isOpen_Iio.preimage hcont).mem_nhds (by
      change tensor02SeminormFun g.toMetric Set.univ 0 0 < (1 / 2 : ℝ)
      rw [tensor02SeminormFun_zero]
      norm_num)
  obtain ⟨μ, Kset, hprob, hcompact, hcompl, hKU, hpos, hnull⟩ := hstat w U hU
  have hKmeas : MeasurableSet Kset := hcompact.isClosed.measurableSet
  have hKpos : 0 < μ Kset := by
    have hsum := measure_add_measure_compl (μ := μ) hKmeas
    rw [hprob.measure_univ, hcompl, add_zero] at hsum
    rw [hsum]
    norm_num
  have hKne : Kset ≠ ∅ := by
    intro hempty
    rw [hempty, measure_empty] at hKpos
    exact lt_irrefl 0 hKpos
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hKne
  have hvU : p v < 1 / 2 := hKU hv
  have hposv : IsPosDefTensor02 (w + v) := hpos v hv
  let x : M := Classical.choice (inferInstance : Nonempty M)
  have hfr : 0 < Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) := by
    have heq : Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := rfl
    rw [heq]
    norm_num
  have hnt : Nontrivial (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
    Module.nontrivial_of_finrank_pos hfr
  obtain ⟨u, hu⟩ := @exists_ne (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) hnt 0
  have hgpos : 0 < g.toMetric.inner x u u := g.toMetric.pos x u hu
  have hbound : |v.apply x u u| ≤ g.toMetric.inner x u u * p v :=
    abs_apply_le_seminorm g x u v
  have hsmall : |v.apply x u u| < g.toMetric.inner x u u / 2 := by
    calc
      |v.apply x u u| ≤ g.toMetric.inner x u u * p v := hbound
      _ < g.toMetric.inner x u u * (1 / 2) := by gcongr
      _ = g.toMetric.inner x u u / 2 := by ring
  have heval : (w + v).apply x u u = -g.toMetric.inner x u u + v.apply x u u := by
    simp [w, g]
  have hneg : (w + v).apply x u u < 0 := by
    have hvle : v.apply x u u ≤ |v.apply x u u| := le_abs_self _
    rw [heval]
    linarith
  exact (not_lt_of_ge (le_of_lt (hposv x u hu))) hneg

end Counterexample

/-- Fubini for the infinite product of probability measures on `ℝ`: if one coordinate has all
its one-dimensional sections null, then the measurable set is null. -/
lemma infinitePi_real_eq_zero_of_coordinate_sections
    (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    {s : Set (ℕ → ℝ)} (hs : MeasurableSet s) (j : ℕ)
    (h : ∀ x : ℕ → ℝ, μ j {t : ℝ | Function.update x j t ∈ s} = 0) :
    Measure.infinitePi μ s = 0 := by
  classical
  let ι := {n : ℕ // n ≠ j}
  let e : Option ι ≃ ℕ :=
    { toFun := fun a => match a with | none => j | some i => i.1
      invFun := fun n => if hn : n = j then none else some ⟨n, hn⟩
      left_inv := by
        rintro (_ | ⟨n, hn⟩)
        · simp
        · simp [hn]
      right_inv := by
        intro n
        by_cases hn : n = j <;> simp [hn] }
  let ν : Option ι → Measure ℝ := fun a => μ (e a)
  let Ee : (Option ι → ℝ) ≃ᵐ (ℕ → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  let t : Set (Option ι → ℝ) := Ee ⁻¹' s
  have ht : MeasurableSet t := hs.preimage Ee.measurable
  have hmap : (Measure.infinitePi ν).map Ee = Measure.infinitePi μ := by
    simpa [ν, Ee] using Measure.infinitePi_map_piCongrLeft (X := fun _ : ℕ => ℝ) (μ := μ) e
  have h1 : Measure.infinitePi μ s = Measure.infinitePi ν t := by
    rw [← hmap, Measure.map_apply Ee.measurable hs]
  have hsplit := infinitePi_option_map_piOptionEquivProd (X := fun _ : Option ι => ℝ) ν
  let split : (Option ι → ℝ) ≃ᵐ (ι → ℝ) × ℝ :=
    MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => ℝ)
  let A : Set ((ι → ℝ) × ℝ) := split.symm ⁻¹' t
  have hA : MeasurableSet A := ht.preimage split.symm.measurable
  have h2 : Measure.infinitePi ν t =
      ((Measure.infinitePi fun i : ι => ν (some i)).prod (ν none)) A := by
    rw [← hsplit, Measure.map_apply split.symm.measurable ht]
  have hzero : ((Measure.infinitePi fun i : ι => ν (some i)).prod (ν none)) A = 0 := by
    refine Measure.measure_prod_null_of_ae_null hA (Filter.Eventually.of_forall ?_)
    intro y
    let u0 : ℕ → ℝ := Ee (fun a : Option ι => match a with | none => 0 | some i => y i)
    have hsec : Prod.mk y ⁻¹' A = {z : ℝ | Function.update u0 j z ∈ s} := by
      ext z
      have hpack : (fun a : Option ι => match a with | none => z | some i => y i) =
          split.symm (y, z) := by
        funext a
        cases a with
        | none => simp [split, piOption_symm_none]
        | some i => simp [split, piOption_symm_some]
      have hupd : Ee (split.symm (y, z)) = Function.update u0 j z := by
        rw [← hpack]
        change Ee (fun a : Option ι => match a with | none => z | some i => y i) =
          Function.update (Ee (fun a : Option ι => match a with | none => 0 | some i => y i)) j z
        funext n
        by_cases hn : n = j
        · rw [hn, Function.update_self]
          have he_none : e none = j := rfl
          rw [← he_none, MeasurableEquiv.piCongrLeft_apply_apply]
        · rw [Function.update_of_ne hn]
          have he_some : e (some ⟨n, hn⟩) = n := rfl
          rw [← he_some, MeasurableEquiv.piCongrLeft_apply_apply,
            MeasurableEquiv.piCongrLeft_apply_apply]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, t, hupd]
    change ν none (Prod.mk y ⁻¹' A) = 0
    rw [hsec]
    have hxj := h u0
    simpa [ν, e] using hxj
  rw [h1, h2, hzero]



/-! ## The positive-definiteness neighborhood of a positive-definite tensor -/

section PosDefNhds

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [CompactSpace M] [T2Space M]

/-- If `w` is positive definite, the tensors `v` for which `w + v` remains positive definite
form a neighborhood of `0`.  This is the neighborhood used to make the fixed version of
`cor:small-perturbations` faithful: the support of `μ` is chosen inside this neighborhood
and inside the prescribed `U`. -/
lemma isPosDefTensor02_add_mem_nhds
    (w : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (hw : IsPosDefTensor02 w) :
    {v : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
      IsPosDefTensor02 (w + v)} ∈ 𝓝 0 := by
  classical
  let g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M := w.toMet hw
  let p : Seminorm ℝ (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
    tensor02Seminorm g.toMetric isCompact_univ 0
  have hp : Continuous p :=
    (withSeminorms_tensor02CompactSeminormFamily g.toMetric).continuous_seminorm 0
  have hB : {v : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | p v < 1} ∈
      𝓝 (0 : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) := by
    have hpre : {v : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | p v < 1} =
        p ⁻¹' Set.Iio (1 : ℝ) := rfl
    rw [hpre]
    refine (isOpen_Iio.preimage hp).mem_nhds ?_
    change tensor02SeminormFun g.toMetric Set.univ 0 0 < (1 : ℝ)
    rw [tensor02SeminormFun_zero]
    norm_num
  refine Filter.mem_of_superset hB ?_
  intro v hv
  have hA : IsPosDefTensor02 (g.toSymmTensor02Field + v) := by
    refine isPosDefTensor02_of_seminorm_sub_lt_one g (g.toSymmTensor02Field + v) ?_
    simpa [p, g] using hv
  simpa [g] using hA

end PosDefNhds

/-! ## The Hilbert-cube measure construction for `cor:small-perturbations` -/

section HilbertCube

/-- The compact Hilbert cube `[-1,1]^ℕ`. -/
def hilbertCube : Set (ℕ → ℝ) :=
  Set.pi Set.univ (fun _ : ℕ => Set.Icc (-1 : ℝ) 1)

/-- The uniform probability measure on `[-1,1]`. -/
def intervalUniform : Measure ℝ :=
  (ENNReal.ofReal 2)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)

instance : IsProbabilityMeasure intervalUniform := by
  constructor
  rw [intervalUniform, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
    smul_eq_mul]
  have h2 : ENNReal.ofReal (1 - -1 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  rw [h2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  rw [ENNReal.inv_mul_cancel]
  · norm_num
  · norm_num

/-- The product probability measure on the Hilbert cube, extended to all of `ℕ → ℝ`. -/
def hilbertMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => intervalUniform)

lemma hilbertMeasure_eval (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    hilbertMeasure {t : ℕ → ℝ | t n ∈ A} = intervalUniform A := by
  have hmp := measurePreserving_eval_infinitePi (μ := fun _ : ℕ => intervalUniform) n
  calc
    hilbertMeasure {t : ℕ → ℝ | t n ∈ A}
        = (Measure.infinitePi fun _ : ℕ => intervalUniform) (Function.eval n ⁻¹' A) := rfl
    _ = (Measure.map (Function.eval n)
          (Measure.infinitePi fun _ : ℕ => intervalUniform)) A := by
        rw [Measure.map_apply hmp.measurable hA]
    _ = intervalUniform A := by rw [hmp.map_eq]

lemma intervalUniform_compl : intervalUniform (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  have hIcc : intervalUniform (Set.Icc (-1 : ℝ) 1) = 1 := by
    rw [intervalUniform, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
      Set.inter_self, Real.volume_Icc, smul_eq_mul]
    have h2 : ENNReal.ofReal (1 - -1 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    rw [h2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    rw [ENNReal.inv_mul_cancel]
    · norm_num
    · norm_num
  rw [measure_compl measurableSet_Icc (measure_ne_top _ _), hIcc, measure_univ]
  simp

instance : IsProbabilityMeasure hilbertMeasure := by
  rw [hilbertMeasure]
  infer_instance

lemma hilbertMeasure_compl_cube : hilbertMeasure hilbertCubeᶜ = 0 := by
  have hset : hilbertCubeᶜ = ⋃ n : ℕ, {t : ℕ → ℝ | t n ∈ (Set.Icc (-1 : ℝ) 1)ᶜ} := by
    ext t
    simp only [hilbertCube, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc]
    push Not
    rfl
  rw [hset]
  refine measure_iUnion_null fun n => ?_
  rw [hilbertMeasure_eval n measurableSet_Icc.compl]
  exact intervalUniform_compl

lemma intervalUniform_eq_zero_of_volume_eq_zero {S : Set ℝ} (hS : volume S = 0) :
    intervalUniform S = 0 := by
  have hle : (volume.restrict (Set.Icc (-1 : ℝ) 1)) S ≤ volume S :=
    (Measure.restrict_le_self (μ := volume)) S
  have hzero : (volume.restrict (Set.Icc (-1 : ℝ) 1)) S = 0 :=
    le_antisymm (hle.trans_eq hS) zero_le
  rw [intervalUniform, Measure.smul_apply, hzero, smul_zero]

/-- A continuous Hilbert-cube parametrization by an infinite series of directions, with the
affine-section property needed by the Fubini argument.  This packages the construction in
`paper/generic-type-i.tex` lines 26446--26478: `Φ(t) = ∑' j, t_j ε_j e_j`. -/
structure HilbertCubeMap (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (U : Set E) where
  /-- The smooth directions `e_j`. -/
  dir : ℕ → E
  /-- The fast-decaying coefficients `ε_j > 0`. -/
  coeff : ℕ → ℝ
  coeff_pos : ∀ j, 0 < coeff j
  dir_ne : ∀ j, dir j ≠ 0
  /-- The parametrization `Φ`, defined on all of `ℕ → ℝ` (its values off the Hilbert cube
  are irrelevant). -/
  toFun : (ℕ → ℝ) → E
  continuousOn_toFun : ContinuousOn toFun hilbertCube
  /-- The series is affine in each coordinate on the Hilbert cube, with direction
  `ε_j e_j`.  This is the only form needed for the Fubini argument: the section through a
  point of the cube is an affine line. -/
  affine : ∀ (t : ℕ → ℝ) (j : ℕ) (s : ℝ), t ∈ hilbertCube →
    Function.update t j s ∈ hilbertCube →
    toFun (Function.update t j s) = toFun (Function.update t j 0) + s • (coeff j • dir j)
  /-- The image of the Hilbert cube lies in the prescribed neighborhood. -/
  maps_cube : toFun '' hilbertCube ⊆ U

section Construction

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [CompactSpace M] [T2Space M]

local instance : UniformSpace (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
  IsTopologicalAddGroup.rightUniformSpace (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
local instance : IsUniformAddGroup (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
  isUniformAddGroup_of_addCommGroup
local instance : CompleteSpace (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
  DifferentialGeometry.SpaceOfMetrics.completeSpace_symmTensor02Field

-- The triangle inequality for a finite sum in a seminormed group.
omit [CompactSpace M] [T2Space M] in
lemma seminorm_sum_le {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    (p : Seminorm ℝ E) (s : Finset ι) (f : ι → E) :
    p (s.sum f) ≤ s.sum (fun i => p (f i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      calc
        p (f a + s.sum f) ≤ p (f a) + p (s.sum f) := map_add_le_add p _ _
        _ ≤ p (f a) + s.sum (fun i => p (f i)) := add_le_add_right ih (p (f a))

section Generic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The finite maximum of the first `j+1` compact `C^r` seminorms on the `j`-th direction. -/
private def cubeMax {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (e : ℕ → E) (j : ℕ) : ℝ :=
  (Finset.range (j + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩ (fun r => p r (e j))

/-- The fast-decaying base coefficient `2^{-j} / (1 + max_{r ≤ j} p_r(e_j))`. -/
private def cubeB (p : ℕ → Seminorm ℝ E) (e : ℕ → E) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ j / (1 + cubeMax p e j)

omit [TopologicalSpace E] in
private lemma cubeMax_ge (p : ℕ → Seminorm ℝ E) (e : ℕ → E) {r j : ℕ} (hrj : r ≤ j) :
    p r (e j) ≤ cubeMax p e j :=
  Finset.le_sup' (fun r => p r (e j)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hrj))

omit [TopologicalSpace E] in
private lemma cubeMax_nonneg (p : ℕ → Seminorm ℝ E) (e : ℕ → E) (j : ℕ) :
    0 ≤ cubeMax p e j :=
  le_trans (apply_nonneg (p 0) (e j)) (cubeMax_ge p e (Nat.zero_le j))

omit [TopologicalSpace E] in
private lemma cubeB_pos (p : ℕ → Seminorm ℝ E) (e : ℕ → E) (j : ℕ) :
    0 < cubeB p e j := by
  have hM0 := cubeMax_nonneg p e j
  unfold cubeB
  positivity

omit [TopologicalSpace E] in
private lemma cubeB_nonneg (p : ℕ → Seminorm ℝ E) (e : ℕ → E) (j : ℕ) :
    0 ≤ cubeB p e j := (cubeB_pos p e j).le

omit [TopologicalSpace E] in
private lemma cubeB_mul_seminorm_le (p : ℕ → Seminorm ℝ E) (e : ℕ → E)
    {r j : ℕ} (hrj : r ≤ j) :
    cubeB p e j * p r (e j) ≤ (1 / 2 : ℝ) ^ j := by
  have hM := cubeMax_ge p e hrj
  have hM0 := cubeMax_nonneg p e j
  have hden : 0 < 1 + cubeMax p e j := by linarith
  have hdiv : p r (e j) / (1 + cubeMax p e j) ≤ 1 := by
    rw [div_le_one hden]
    linarith
  have hpow : 0 < (1 / 2 : ℝ) ^ j := by positivity
  calc
    cubeB p e j * p r (e j)
        = (1 / 2 : ℝ) ^ j * (p r (e j) / (1 + cubeMax p e j)) := by
          unfold cubeB
          ring
    _ ≤ (1 / 2 : ℝ) ^ j * 1 := mul_le_mul_of_nonneg_left hdiv hpow.le
    _ = (1 / 2 : ℝ) ^ j := mul_one _

omit [TopologicalSpace E] in
private lemma summable_cubeB_mul_seminorm (p : ℕ → Seminorm ℝ E) (e : ℕ → E)
    (r : ℕ) :
    Summable (fun j => cubeB p e j * p r (e j)) := by
  classical
  let f : ℕ → ℝ := fun j => cubeB p e j * p r (e j)
  let g : ℕ → ℝ := fun j => if j < r then f j else (1 / 2 : ℝ) ^ j
  have hgeo : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hfin : Summable (fun j : ℕ => if j < r then f j - (1 / 2 : ℝ) ^ j else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range r) ?_
    intro j hj
    have hj' : ¬ j < r := by simpa [Finset.mem_range] using hj
    simp [hj']
  have hg : Summable g := by
    refine (hgeo.add hfin).congr (fun j => ?_)
    by_cases hj : j < r <;> simp [g, hj]
  refine Summable.of_nonneg_of_le (f := g) (g := f) ?_ ?_ hg
  · intro j
    exact mul_nonneg (cubeB_nonneg p e j) (apply_nonneg (p r) (e j))
  · intro j
    by_cases hj : j < r
    · simp [g, hj]
    · have hrj : r ≤ j := not_lt.mp hj
      simpa [g, hj] using cubeB_mul_seminorm_le p e hrj

omit [TopologicalSpace E] in
private lemma geom_tail_le (N M : ℕ) (_hNM : N ≤ M) :
    Finset.sum (Finset.range M \ Finset.range N) (fun j => (1 / 2 : ℝ) ^ j) ≤
      2 * (1 / 2 : ℝ) ^ N := by
  have hEq : Finset.range M \ Finset.range N = Finset.Ico N M := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hEq, Finset.sum_Ico_eq_sum_range]
  have hpow : ∀ k : ℕ, (1 / 2 : ℝ) ^ (N + k) =
      (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k := fun k => pow_add _ _ _
  rw [Finset.sum_congr rfl (fun k _ => hpow k), ← Finset.mul_sum]
  calc
    (1 / 2 : ℝ) ^ N * Finset.sum (Finset.range (M - N)) (fun k => (1 / 2 : ℝ) ^ k)
        ≤ (1 / 2 : ℝ) ^ N * 2 := by
          gcongr
          exact sum_geometric_two_le (M - N)
    _ = 2 * (1 / 2 : ℝ) ^ N := by ring

/-- The `j`-th term of the Hilbert-cube series. -/
private def seriesTerm (coeff : ℕ → ℝ) (e : ℕ → E) (t : ℕ → ℝ) (j : ℕ) : E :=
  (t j * coeff j) • e j

/-- The `N`-th partial sum of the Hilbert-cube series. -/
private def partialSum (coeff : ℕ → ℝ) (e : ℕ → E) (t : ℕ → ℝ) (N : ℕ) : E :=
  Finset.sum (Finset.range N) (seriesTerm coeff e t)

/-- The limit of the Hilbert-cube series. -/
private def phi (coeff : ℕ → ℝ) (e : ℕ → E) (t : ℕ → ℝ) : E :=
  limUnder atTop (fun N => partialSum coeff e t N)

omit [TopologicalSpace E] in
private lemma partialSum_sub_le
    (p : ℕ → Seminorm ℝ E) (e : ℕ → E) {c : ℝ} (hc : 0 ≤ c)
    (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1)
    {r N M : ℕ} (hNM : N ≤ M) (hrN : r ≤ N) :
    p r (partialSum (fun j => c * cubeB p e j) e t M -
          partialSum (fun j => c * cubeB p e j) e t N) ≤
      c * (2 * (1 / 2 : ℝ) ^ N) := by
  classical
  let coeff : ℕ → ℝ := fun j => c * cubeB p e j
  let sdiff : Finset ℕ := Finset.range M \ Finset.range N
  have hsub : partialSum coeff e t M - partialSum coeff e t N =
      Finset.sum sdiff (fun j => (t j * coeff j) • e j) := by
    have hsplit := Finset.sum_sdiff
      (f := fun j => (t j * coeff j) • e j)
      (Finset.range_subset_range.mpr hNM)
    have hsplit' : Finset.sum (Finset.range M)
        (fun j => (t j * coeff j) • e j) =
        Finset.sum sdiff (fun j => (t j * coeff j) • e j) +
          Finset.sum (Finset.range N) (fun j => (t j * coeff j) • e j) := by
      simp only [sdiff]
      rw [hsplit]
    unfold partialSum seriesTerm
    rw [hsplit']
    abel
  calc
    p r (partialSum coeff e t M - partialSum coeff e t N)
        = p r (Finset.sum sdiff (fun j => (t j * coeff j) • e j)) := by rw [hsub]
    _ ≤ Finset.sum sdiff (fun j => p r ((t j * coeff j) • e j)) :=
      seminorm_sum_le (p r) sdiff _
    _ = Finset.sum sdiff (fun j => |t j * coeff j| * p r (e j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ Finset.sum sdiff (fun j => c * (cubeB p e j * p r (e j))) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hcj : 0 ≤ c * cubeB p e j := mul_nonneg hc (cubeB_nonneg p e j)
      have hpnn : 0 ≤ p r (e j) := apply_nonneg (p r) (e j)
      have hterm : |t j * coeff j| * p r (e j) =
          |t j| * (c * cubeB p e j) * p r (e j) := by
        rw [show coeff j = c * cubeB p e j from rfl, abs_mul,
          abs_of_nonneg hcj]
      rw [hterm]
      calc
        |t j| * (c * cubeB p e j) * p r (e j)
            ≤ 1 * (c * cubeB p e j) * p r (e j) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (ht j) hcj) hpnn
        _ = c * (cubeB p e j * p r (e j)) := by ring
    _ = c * Finset.sum sdiff (fun j => cubeB p e j * p r (e j)) := by
      rw [Finset.mul_sum]
    _ ≤ c * Finset.sum sdiff (fun j => (1 / 2 : ℝ) ^ j) := by
      refine mul_le_mul_of_nonneg_left ?_ hc
      refine Finset.sum_le_sum fun j hj => ?_
      have hNj : N ≤ j := by
        simp only [sdiff, Finset.mem_sdiff, Finset.mem_range] at hj
        omega
      exact cubeB_mul_seminorm_le p e (le_trans hrN hNj)
    _ ≤ c * (2 * (1 / 2 : ℝ) ^ N) := by
      refine mul_le_mul_of_nonneg_left ?_ hc
      exact geom_tail_le N M hNM

end Generic

omit [CompactSpace M] in
private lemma cauchy_partialSum
    (p : ℕ → Seminorm ℝ (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hp : WithSeminorms p)
    (e : ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {c : ℝ} (hc : 0 < c)
    (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) :
    CauchySeq (fun N => partialSum (fun j => c * cubeB p e j) e t N) := by
  classical
  rw [cauchySeq_iff]
  intro V hV
  rw [uniformity_eq_comap_nhds_zero] at hV
  rcases Filter.mem_comap.mp hV with ⟨W, hW, hWV⟩
  rcases (hp.hasBasis_ball (x := 0)).mem_iff.mp hW with ⟨⟨s, ε⟩, hε, hball⟩
  have hgeom : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htend : Tendsto (fun N : ℕ => c * (2 * (1 / 2 : ℝ) ^ N)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := c * 2)).mul hgeom
    simpa [mul_assoc] using h
  have hev : ∀ᶠ N : ℕ in atTop, c * (2 * (1 / 2 : ℝ) ^ N) < ε / 2 :=
    htend.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let N : ℕ := max N₀ (s.sup id)
  have hNge : ∀ r ∈ s, r ≤ N := by
    intro r hr
    exact le_trans (Finset.le_sup (f := id) hr) (le_max_right N₀ (s.sup id))
  have hNsmall : c * (2 * (1 / 2 : ℝ) ^ N) < ε / 2 :=
    hN₀ N (le_max_left N₀ (s.sup id))
  refine ⟨N, ?_⟩
  intro m hm k hk
  have hmem : partialSum (fun j => c * cubeB p e j) e t k -
      partialSum (fun j => c * cubeB p e j) e t m ∈ (s.sup p).ball 0 ε := by
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hε ?_
    intro r hr
    have hb₁ : p r (partialSum (fun j => c * cubeB p e j) e t k -
        partialSum (fun j => c * cubeB p e j) e t N) ≤
        c * (2 * (1 / 2 : ℝ) ^ N) :=
      partialSum_sub_le p e hc.le t ht hk (hNge r hr)
    have hb₂ : p r (partialSum (fun j => c * cubeB p e j) e t m -
        partialSum (fun j => c * cubeB p e j) e t N) ≤
        c * (2 * (1 / 2 : ℝ) ^ N) :=
      partialSum_sub_le p e hc.le t ht hm (hNge r hr)
    have hdiff : partialSum (fun j => c * cubeB p e j) e t k -
        partialSum (fun j => c * cubeB p e j) e t m =
        (partialSum (fun j => c * cubeB p e j) e t k -
          partialSum (fun j => c * cubeB p e j) e t N) -
        (partialSum (fun j => c * cubeB p e j) e t m -
          partialSum (fun j => c * cubeB p e j) e t N) := by
      abel
    rw [hdiff]
    calc
      p r ((partialSum (fun j => c * cubeB p e j) e t k -
            partialSum (fun j => c * cubeB p e j) e t N) -
          (partialSum (fun j => c * cubeB p e j) e t m -
            partialSum (fun j => c * cubeB p e j) e t N))
          ≤ p r (partialSum (fun j => c * cubeB p e j) e t k -
              partialSum (fun j => c * cubeB p e j) e t N) +
            p r (partialSum (fun j => c * cubeB p e j) e t m -
              partialSum (fun j => c * cubeB p e j) e t N) := by
            rw [sub_eq_add_neg]
            calc
              p r ((partialSum (fun j => c * cubeB p e j) e t k -
                    partialSum (fun j => c * cubeB p e j) e t N) +
                  -(partialSum (fun j => c * cubeB p e j) e t m -
                    partialSum (fun j => c * cubeB p e j) e t N))
                  ≤ p r (partialSum (fun j => c * cubeB p e j) e t k -
                      partialSum (fun j => c * cubeB p e j) e t N) +
                    p r (-(partialSum (fun j => c * cubeB p e j) e t m -
                      partialSum (fun j => c * cubeB p e j) e t N)) :=
                map_add_le_add _ _ _
              _ = p r (partialSum (fun j => c * cubeB p e j) e t k -
                    partialSum (fun j => c * cubeB p e j) e t N) +
                  p r (partialSum (fun j => c * cubeB p e j) e t m -
                    partialSum (fun j => c * cubeB p e j) e t N) := by
                rw [map_neg_eq_map]
      _ ≤ c * (2 * (1 / 2 : ℝ) ^ N) + c * (2 * (1 / 2 : ℝ) ^ N) :=
        add_le_add hb₁ hb₂
      _ < ε := by linarith
  have hpair : (fun x : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M ×
      SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M => x.2 - x.1)
      (partialSum (fun j => c * cubeB p e j) e t m,
        partialSum (fun j => c * cubeB p e j) e t k) ∈ W := by
    change partialSum (fun j => c * cubeB p e j) e t k -
      partialSum (fun j => c * cubeB p e j) e t m ∈ W
    exact hball hmem
  exact hWV hpair

private lemma tendsto_partialSum_phi
    (p : ℕ → Seminorm ℝ (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hp : WithSeminorms p)
    (e : ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    {c : ℝ} (hc : 0 < c) (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) :
    Tendsto (fun N => partialSum (fun j => c * cubeB p e j) e t N) atTop
      (𝓝 (phi (fun j => c * cubeB p e j) e t)) :=
  (cauchy_partialSum p hp e hc t ht).tendsto_limUnder

private lemma phi_sub_partialSum_le
    (p : ℕ → Seminorm ℝ (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hp : WithSeminorms p)
    (e : ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    {c : ℝ} (hc : 0 < c) (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1)
    {r N : ℕ} (hrN : r ≤ N) :
    p r (phi (fun j => c * cubeB p e j) e t -
        partialSum (fun j => c * cubeB p e j) e t N) ≤
      c * (2 * (1 / 2 : ℝ) ^ N) := by
  have hconv := tendsto_partialSum_phi p hp e hc t ht
  have hdiff : Tendsto (fun M => partialSum (fun j => c * cubeB p e j) e t M -
      partialSum (fun j => c * cubeB p e j) e t N) atTop
      (𝓝 (phi (fun j => c * cubeB p e j) e t -
        partialSum (fun j => c * cubeB p e j) e t N)) :=
    hconv.sub tendsto_const_nhds
  have hpcont : Tendsto (fun M => p r (partialSum (fun j => c * cubeB p e j) e t M -
      partialSum (fun j => c * cubeB p e j) e t N)) atTop
      (𝓝 (p r (phi (fun j => c * cubeB p e j) e t -
        partialSum (fun j => c * cubeB p e j) e t N))) :=
    ((hp.continuous_seminorm r).tendsto
      (phi (fun j => c * cubeB p e j) e t -
        partialSum (fun j => c * cubeB p e j) e t N)).comp hdiff
  refine le_of_tendsto hpcont ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  exact partialSum_sub_le p e hc.le t ht hM hrN

private lemma abs_le_one_of_mem_hilbertCube {t : ℕ → ℝ} (ht : t ∈ hilbertCube) (j : ℕ) :
    |t j| ≤ 1 := by
  have h := ht j
  simpa [hilbertCube, abs_le] using h

section Generic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

omit [TopologicalSpace E] in
private lemma partialSum_seminorm_le
    (p : ℕ → Seminorm ℝ E) (e : ℕ → E) {c : ℝ} (hc : 0 ≤ c)
    (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (r : ℕ) :
    p r (partialSum (fun j => c * cubeB p e j) e t r) ≤
      c * Finset.sum (Finset.range r) (fun j => cubeB p e j * p r (e j)) := by
  classical
  let coeff : ℕ → ℝ := fun j => c * cubeB p e j
  calc
    p r (partialSum coeff e t r)
        = p r (Finset.sum (Finset.range r) (fun j => (t j * coeff j) • e j)) := rfl
    _ ≤ Finset.sum (Finset.range r) (fun j => p r ((t j * coeff j) • e j)) :=
      seminorm_sum_le (p r) (Finset.range r) _
    _ = Finset.sum (Finset.range r) (fun j => |t j * coeff j| * p r (e j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ Finset.sum (Finset.range r) (fun j => c * (cubeB p e j * p r (e j))) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hcj : 0 ≤ c * cubeB p e j := mul_nonneg hc (cubeB_nonneg p e j)
      have hpnn : 0 ≤ p r (e j) := apply_nonneg (p r) (e j)
      have hterm : |t j * coeff j| * p r (e j) =
          |t j| * (c * cubeB p e j) * p r (e j) := by
        rw [show coeff j = c * cubeB p e j from rfl, abs_mul,
          abs_of_nonneg hcj]
      rw [hterm]
      calc
        |t j| * (c * cubeB p e j) * p r (e j)
            ≤ 1 * (c * cubeB p e j) * p r (e j) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (ht j) hcj) hpnn
        _ = c * (cubeB p e j * p r (e j)) := by ring
    _ = c * Finset.sum (Finset.range r) (fun j => cubeB p e j * p r (e j)) := by
      rw [Finset.mul_sum]

omit [TopologicalSpace E] in
private lemma partialSum_update
    (coeff : ℕ → ℝ) (e : ℕ → E) (t : ℕ → ℝ) {j N : ℕ} (hjN : j < N) (s : ℝ) :
    partialSum coeff e (Function.update t j s) N =
      partialSum coeff e (Function.update t j 0) N + s • (coeff j • e j) := by
  classical
  let f : ℕ → E := fun i => (Function.update t j s i * coeff i) • e i
  let g : ℕ → E := fun i => (Function.update t j 0 i * coeff i) • e i
  have hdiff : partialSum coeff e (Function.update t j s) N -
      partialSum coeff e (Function.update t j 0) N = s • (coeff j • e j) := by
    have hfg : partialSum coeff e (Function.update t j s) N -
        partialSum coeff e (Function.update t j 0) N =
        Finset.sum (Finset.range N) (fun i => f i - g i) := by
      unfold partialSum seriesTerm
      change Finset.sum (Finset.range N) f - Finset.sum (Finset.range N) g = _
      rw [← Finset.sum_sub_distrib (f := f) (g := g)]
    have hsingle : Finset.sum (Finset.range N) (fun i => f i - g i) = f j - g j := by
      refine Finset.sum_eq_single (s := Finset.range N)
        (f := fun i => f i - g i) j ?_ ?_
      · intro i _ hij
        simp [f, g, Function.update_of_ne hij]
      · intro hj
        exact absurd (Finset.mem_range.mpr hjN) hj
    rw [hfg, hsingle]
    simp [f, g, Function.update_self, smul_smul]
  rw [← hdiff]
  abel

end Generic

private lemma phi_affine
    (p : ℕ → Seminorm ℝ (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hp : WithSeminorms p)
    (e : ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    {c : ℝ} (hc : 0 < c) (t : ℕ → ℝ) (ht : t ∈ hilbertCube) (j : ℕ) (s : ℝ)
    (hupd : Function.update t j s ∈ hilbertCube) :
    phi (fun j => c * cubeB p e j) e (Function.update t j s) =
      phi (fun j => c * cubeB p e j) e (Function.update t j 0) +
        s • ((c * cubeB p e j) • e j) := by
  classical
  let coeff : ℕ → ℝ := fun j => c * cubeB p e j
  have hzs : Function.update t j 0 ∈ hilbertCube := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp
    · rw [Function.update_of_ne hij]
      exact ht i
  have ht1 : ∀ i, |Function.update t j s i| ≤ 1 :=
    fun i => abs_le_one_of_mem_hilbertCube hupd i
  have hz1 : ∀ i, |Function.update t j 0 i| ≤ 1 :=
    fun i => abs_le_one_of_mem_hilbertCube hzs i
  have hconv_s := tendsto_partialSum_phi p hp e hc (Function.update t j s) ht1
  have hconv_0 := tendsto_partialSum_phi p hp e hc (Function.update t j 0) hz1
  have hconv_rhs : Tendsto (fun N => partialSum coeff e (Function.update t j 0) N +
      s • (coeff j • e j)) atTop
      (𝓝 (phi coeff e (Function.update t j 0) + s • (coeff j • e j))) :=
    hconv_0.add tendsto_const_nhds
  have heq : (fun N => partialSum coeff e (Function.update t j s) N) =ᶠ[atTop]
      (fun N => partialSum coeff e (Function.update t j 0) N + s • (coeff j • e j)) :=
    eventually_atTop.mpr ⟨j + 1, fun N hN =>
      partialSum_update coeff e t (Nat.lt_of_succ_le hN) s⟩
  exact tendsto_nhds_unique hconv_s (hconv_rhs.congr' heq.symm)

private lemma phi_seminorm_le
    (p : ℕ → Seminorm ℝ (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hp : WithSeminorms p)
    (e : ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    {c : ℝ} (hc : 0 < c) (t : ℕ → ℝ) (ht : t ∈ hilbertCube) (r : ℕ) :
    p r (phi (fun j => c * cubeB p e j) e t) ≤
      c * (Finset.sum (Finset.range r) (fun j => cubeB p e j * p r (e j)) +
        2 * (1 / 2 : ℝ) ^ r) := by
  have ht1 : ∀ j, |t j| ≤ 1 := fun j => abs_le_one_of_mem_hilbertCube ht j
  have htail := phi_sub_partialSum_le p hp e hc t ht1 (r := r) (N := r) le_rfl
  have hS := partialSum_seminorm_le (p := p) (e := e) hc.le t ht1 r
  have htri : p r (phi (fun j => c * cubeB p e j) e t) ≤
      p r (phi (fun j => c * cubeB p e j) e t -
        partialSum (fun j => c * cubeB p e j) e t r) +
        p r (partialSum (fun j => c * cubeB p e j) e t r) := by
    have h := map_add_le_add (p r)
      (phi (fun j => c * cubeB p e j) e t -
        partialSum (fun j => c * cubeB p e j) e t r)
      (partialSum (fun j => c * cubeB p e j) e t r)
    simpa [sub_add_cancel] using h
  calc
    p r (phi (fun j => c * cubeB p e j) e t)
        ≤ p r (phi (fun j => c * cubeB p e j) e t -
            partialSum (fun j => c * cubeB p e j) e t r) +
            p r (partialSum (fun j => c * cubeB p e j) e t r) := htri
    _ ≤ c * (2 * (1 / 2 : ℝ) ^ r) +
          c * Finset.sum (Finset.range r) (fun j => cubeB p e j * p r (e j)) :=
      add_le_add htail hS
    _ = c * (Finset.sum (Finset.range r) (fun j => cubeB p e j * p r (e j)) +
          2 * (1 / 2 : ℝ) ^ r) := by ring

private lemma continuousOn_phi
    (p : ℕ → Seminorm ℝ (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hp : WithSeminorms p)
    (e : ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    {c : ℝ} (hc : 0 < c) :
    ContinuousOn (phi (fun j => c * cubeB p e j) e) hilbertCube := by
  classical
  let coeff : ℕ → ℝ := fun j => c * cubeB p e j
  let S : (ℕ → ℝ) → ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
    fun y N => partialSum coeff e y N
  let F : (ℕ → ℝ) → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
    fun y => phi coeff e y
  change ContinuousOn F hilbertCube
  intro x hx
  rw [ContinuousWithinAt]
  rw [hp.tendsto_nhds]
  intro r ε hε
  have hgeom : Tendsto (fun N : ℕ => c * (2 * (1 / 2 : ℝ) ^ N)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h := (tendsto_const_nhds (x := c * 2)).mul hbase
    simpa [mul_assoc] using h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hgeom.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4)))
  let N : ℕ := max N₀ r
  have hNge : r ≤ N := le_max_right N₀ r
  have hNsmall : c * (2 * (1 / 2 : ℝ) ^ N) < ε / 4 :=
    hN₀ N (le_max_left N₀ r)
  have hScont : Continuous (fun y : ℕ → ℝ => S y N) := by
    change Continuous (fun y : ℕ → ℝ => partialSum coeff e y N)
    unfold partialSum seriesTerm
    fun_prop
  have hSevent : ∀ᶠ y in 𝓝[hilbertCube] x, p r (S y N - S x N) < ε / 2 := by
    have hcont : Continuous (fun y : ℕ → ℝ => p r (S y N - S x N)) :=
      (hp.continuous_seminorm r).comp (hScont.sub continuous_const)
    have hzero : p r (S x N - S x N) = 0 := by simp
    have htend : Tendsto (fun y : ℕ → ℝ => p r (S y N - S x N))
        (𝓝[hilbertCube] x) (𝓝 0) := by
      have h := (hcont.continuousAt (x := x)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := hilbertCube))
      simpa [hzero] using h
    exact (tendsto_order.1 htend).2 (ε / 2) (by linarith)
  filter_upwards [hSevent, self_mem_nhdsWithin] with y hy hyc
  have hty : ∀ j, |y j| ≤ 1 := fun j => abs_le_one_of_mem_hilbertCube hyc j
  have htx : ∀ j, |x j| ≤ 1 := fun j => abs_le_one_of_mem_hilbertCube hx j
  have htail_y : p r (F y - S y N) ≤ c * (2 * (1 / 2 : ℝ) ^ N) :=
    phi_sub_partialSum_le p hp e hc y hty hNge
  have htail_x : p r (F x - S x N) ≤ c * (2 * (1 / 2 : ℝ) ^ N) :=
    phi_sub_partialSum_le p hp e hc x htx hNge
  have hneg : p r (S x N - F x) = p r (F x - S x N) := by
    rw [show S x N - F x = -(F x - S x N) by abel, map_neg_eq_map]
  have htri : p r (F y - F x) ≤
      p r (F y - S y N) + p r (S y N - S x N) + p r (S x N - F x) := by
    have h1 := map_add_le_add (p r) (F y - S y N) (S y N - S x N)
    have h2 := map_add_le_add (p r) ((F y - S y N) + (S y N - S x N)) (S x N - F x)
    have heq : F y - F x = ((F y - S y N) + (S y N - S x N)) + (S x N - F x) := by
      abel
    rw [heq]
    linarith
  rw [hneg] at htri
  linarith

/-- The explicit Hilbert-cube parametrization of `paper/generic-type-i.tex` lines
26446--26478: for any nonzero directions `e_j` and any neighborhood `U` of `0` in the
`C^∞` topology, the series `Φ(t) = ∑' j, t_j ε_j e_j` with `ε_j = c 2^{-j}/(1 + ‖e_j‖_{C^j})`
converges uniformly on the Hilbert cube, is continuous there, is affine on every coordinate
line, and maps the cube into `U`. -/
theorem exists_hilbertCubeMap
    (e : ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (hne : ∀ j, e j ≠ 0)
    (U : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hU : U ∈ 𝓝 0) :
    ∃ P : HilbertCubeMap (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) U,
      P.dir = e := by
  classical
  obtain ⟨gRef⟩ := DifferentialGeometry.SpaceOfMetrics.exists_smoothRiemannianMetric
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
  let p : ℕ → Seminorm ℝ (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
    fun r => tensor02Seminorm gRef isCompact_univ r
  have hp : WithSeminorms p := withSeminorms_tensor02CompactSeminormFamily gRef
  obtain ⟨⟨s, ε⟩, hε, hball⟩ := (hp.hasBasis_ball (x := 0)).mem_iff.mp hU
  let B : ℕ → ℝ := fun r =>
    Finset.sum (Finset.range r) (fun j => cubeB p e j * p r (e j)) + 2
  let Btotal : ℝ := Finset.sum s B + 1
  let c : ℝ := ε / (2 * Btotal)
  have hB_nonneg : ∀ r, 0 ≤ B r := by
    intro r
    unfold B
    have hsum : 0 ≤ Finset.sum (Finset.range r)
        (fun j => cubeB p e j * p r (e j)) :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (cubeB_nonneg p e j) (apply_nonneg (p r) (e j))
    linarith
  have hBtotal_pos : 0 < Btotal := by
    unfold Btotal
    have hsum : 0 ≤ Finset.sum s B := Finset.sum_nonneg fun r _ => hB_nonneg r
    linarith
  have hB_le_total : ∀ r ∈ s, B r ≤ Btotal := by
    intro r hr
    have hsingle : B r ≤ Finset.sum s B :=
      Finset.single_le_sum (f := B) (fun i _ => hB_nonneg i) hr
    unfold Btotal
    linarith
  have hc : 0 < c := by
    unfold c
    exact div_pos hε (by positivity)
  have hcBtotal : c * Btotal = ε / 2 := by
    unfold c
    field_simp
  have hB_bound : ∀ r ∈ s, c * B r < ε := by
    intro r hr
    have hle := hB_le_total r hr
    calc
      c * B r ≤ c * Btotal := mul_le_mul_of_nonneg_left hle hc.le
      _ = ε / 2 := hcBtotal
      _ < ε := by linarith
  let coeff : ℕ → ℝ := fun j => c * cubeB p e j
  have hcoeff_pos : ∀ j, 0 < coeff j := fun j => mul_pos hc (cubeB_pos p e j)
  have hmaps : phi coeff e '' hilbertCube ⊆ U := by
    rintro v ⟨t, ht, rfl⟩
    apply hball
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hε ?_
    intro r hr
    have hle := phi_seminorm_le p hp e hc t ht r
    have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ r := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hBbound := hB_bound r hr
    calc
      p r (phi coeff e t)
          ≤ c * (Finset.sum (Finset.range r) (fun j => cubeB p e j * p r (e j)) +
              2 * (1 / 2 : ℝ) ^ r) := hle
      _ ≤ c * B r := by
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        unfold B
        nlinarith
      _ < ε := hBbound
  exact ⟨HilbertCubeMap.mk e coeff hcoeff_pos hne (phi coeff e)
    (continuousOn_phi p hp e hc)
    (fun t j s ht hupd => phi_affine p hp e hc t ht j s hupd) hmaps, rfl⟩

end Construction

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]

local instance measurableSpaceSymmTensor02FieldCube :
    MeasurableSpace (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
  borel (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)

local instance borelSpaceSymmTensor02FieldCube :
    BorelSpace (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) := ⟨rfl⟩

omit [ConnectedSpace M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M] in
/-- The measure-theoretic core of `cor:small-perturbations` (`paper/generic-type-i.tex`, lines
26383--26489), with the explicit Hilbert-cube parametrization of lines 26446--26478 supplied as
`P`.  The resulting probability is the pushforward of the product of the uniform probabilities
on `[-1,1]`; the Fubini argument gives nullity of the bad set. -/
theorem corSmallPerturbations_of_closedCover
    (S_bad : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hSbad : MeasurableSet S_bad)
    (K : ℕ → Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (e : ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (hKclosed : ∀ j, IsClosed (K j))
    (hSsub : S_bad ⊆ ⋃ j, K j)
    (hdir : ∀ j, e j ≠ 0)
    (hline : ∀ j, sec16AffineLineNull (K j) (e j))
    (w : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (hw : IsPosDefTensor02 w)
    (U : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hU : U ∈ 𝓝 0) :
    ∃ (μ : Measure (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
      (Kset : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)),
      IsProbabilityMeasure μ ∧ IsCompact Kset ∧ μ Ksetᶜ = 0 ∧ Kset ⊆ U ∧
        (∀ v ∈ Kset, IsPosDefTensor02 (w + v)) ∧
        μ {v : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
          w + v ∈ S_bad} = 0 := by
  classical
  have hUpos : U ∩ {v | IsPosDefTensor02 (w + v)} ∈
      𝓝 (0 : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
    Filter.inter_mem hU (isPosDefTensor02_add_mem_nhds w hw)
  obtain ⟨P, hPdir⟩ := exists_hilbertCubeMap e hdir
    (U ∩ {v | IsPosDefTensor02 (w + v)}) hUpos
  let Pext : (ℕ → ℝ) → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
    Set.piecewise hilbertCube P.toFun (fun _ => 0)
  have hcube_meas : MeasurableSet hilbertCube := by
    rw [hilbertCube]
    exact MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)
  have hPext_meas : Measurable Pext :=
    ContinuousOn.measurable_piecewise P.continuousOn_toFun continuous_zero.continuousOn
      hcube_meas
  let μ : Measure (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
    hilbertMeasure.map Pext
  let Kset : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
    P.toFun '' hilbertCube
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hKcompact : IsCompact Kset := by
    have hcube : IsCompact hilbertCube := by
      simpa [hilbertCube] using
        isCompact_univ_pi (fun _ : ℕ => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    exact hcube.image_of_continuousOn P.continuousOn_toFun
  have hKmeas : MeasurableSet Kset := hKcompact.isClosed.measurableSet
  have hμcompl : μ Ksetᶜ = 0 := by
    rw [show μ = hilbertMeasure.map Pext from rfl,
      Measure.map_apply hPext_meas hKmeas.compl]
    refine measure_mono_null ?_ hilbertMeasure_compl_cube
    intro t ht
    simp only [Set.mem_preimage, Set.mem_compl_iff, Kset, Set.mem_image] at ht ⊢
    intro hmem
    exact ht ⟨t, hmem, by simp [Pext, hmem]⟩
  have hKU : Kset ⊆ U := P.maps_cube.trans Set.inter_subset_left
  have hKpos : ∀ v ∈ Kset, IsPosDefTensor02 (w + v) := by
    intro v hv
    exact (P.maps_cube hv).2
  -- The closed exceptional sets pulled back to the Hilbert cube.
  let A : ℕ → Set (ℕ → ℝ) := fun j =>
    {t | t ∈ hilbertCube ∧ w + P.toFun t ∈ K j}
  have hAmeas : ∀ j, MeasurableSet (A j) := by
    intro j
    have hB : MeasurableSet
        {v : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | w + v ∈ K j} :=
      (hKclosed j).measurableSet.preimage
        (continuous_const.add continuous_id).measurable
    have hEq : A j = hilbertCube ∩ Pext ⁻¹'
        {v : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | w + v ∈ K j} := by
      ext t
      simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨ht, hw⟩
        exact ⟨ht, by simp [Pext, ht, hw]⟩
      · rintro ⟨ht, hw⟩
        exact ⟨ht, by simpa [Pext, ht] using hw⟩
    rw [hEq]
    exact hcube_meas.inter (hB.preimage hPext_meas)
  have hAnull : ∀ j, hilbertMeasure (A j) = 0 := by
    intro j
    refine infinitePi_real_eq_zero_of_coordinate_sections
      (fun _ : ℕ => intervalUniform) (hAmeas j) j ?_
    intro x
    by_cases hx0 : Function.update x j 0 ∈ hilbertCube
    · let t0 : ℕ → ℝ := Function.update x j 0
      have ht0 : t0 ∈ hilbertCube := hx0
      have ht0j : t0 j = 0 := by simp [t0]
      have hsub : {s : ℝ | Function.update x j s ∈ A j} ⊆
          {s : ℝ | (w + P.toFun t0) + s • (P.coeff j • e j) ∈ K j} := by
        intro s hs
        obtain ⟨hupd, hw⟩ := hs
        have hupd' : Function.update t0 j s ∈ hilbertCube := by
          simpa [t0, Function.update_idem] using hupd
        have haff := P.affine t0 j s ht0 hupd'
        have hbase : Function.update t0 j 0 = t0 := by
          rw [← ht0j, Function.update_eq_self]
        have hupd_eq : Function.update x j s = Function.update t0 j s := by
          simp [t0, Function.update_idem]
        have hdir : P.dir j = e j := congrFun hPdir j
        have hmem : w + P.toFun (Function.update t0 j s) ∈ K j := by
          rw [hupd_eq] at hw
          exact hw
        rw [haff, hbase, hdir] at hmem
        simpa [add_assoc] using hmem
      have hline_scaled : volume {s : ℝ |
          (w + P.toFun t0) + s • (P.coeff j • e j) ∈ K j} = 0 := by
        have hset : {s : ℝ |
            (w + P.toFun t0) + s • (P.coeff j • e j) ∈ K j} =
            (fun s : ℝ => P.coeff j * s) ⁻¹'
              {r : ℝ | (w + P.toFun t0) + r • e j ∈ K j} := by
          ext s
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, smul_smul]
          ring_nf
        rw [hset, Real.volume_preimage_mul_left (ne_of_gt (P.coeff_pos j))]
        rw [hline j (w + P.toFun t0)]
        simp
      exact intervalUniform_eq_zero_of_volume_eq_zero
        (measure_mono_null hsub hline_scaled)
    · have hempty : {s : ℝ | Function.update x j s ∈ A j} = ∅ := by
        ext s
        simp only [A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hupd _
        apply hx0
        intro i
        by_cases hij : i = j
        · subst hij
          simp
        · have hi : Function.update x j s i = x i := Function.update_of_ne hij s x
          rw [Function.update_of_ne hij (0 : ℝ) x, ← hi]
          exact hupd i
      rw [hempty, measure_empty]
  have hpreNull : hilbertMeasure (Pext ⁻¹' {v | w + v ∈ S_bad}) = 0 := by
    have hsubA : Pext ⁻¹' {v | w + v ∈ S_bad} ⊆
        (⋃ j, A j) ∪ hilbertCubeᶜ := by
      intro t ht
      by_cases htc : t ∈ hilbertCube
      · left
        have hPt : Pext t = P.toFun t := by simp [Pext, htc]
        have ht' : w + P.toFun t ∈ S_bad := by
          simpa [Set.mem_preimage, hPt] using ht
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hSsub ht')
        exact Set.mem_iUnion.mpr ⟨j, ⟨htc, hj⟩⟩
      · exact Or.inr htc
    refine measure_mono_null hsubA ?_
    exact measure_union_null (measure_iUnion_null hAnull) hilbertMeasure_compl_cube
  have hBnull : μ {v | w + v ∈ S_bad} = 0 := by
    have hmeas : MeasurableSet {v : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
        w + v ∈ S_bad} :=
      hSbad.preimage (continuous_const.add continuous_id).measurable
    rw [show μ = hilbertMeasure.map Pext from rfl,
      Measure.map_apply hPext_meas hmeas]
    exact hpreNull
  exact ⟨μ, Kset, hμprob, hKcompact, hμcompl, hKU, hKpos, hBnull⟩

omit [ConnectedSpace M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M] in
/-- `cor:small-perturbations` in the form supplied by `prop:uniform-closed-cover`: from a
countable closed cover of the bad set with null affine sections in nonzero directions, and a
positive-definite base tensor `w`, one obtains the compactly supported probability measure
whose translate by `w` is null on the bad set. -/
theorem corSmallPerturbations_of_uniformClosedCover
    (S_bad : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hSbad : MeasurableSet S_bad)
    (hcover : sec16UniformClosedCover S_bad)
    (w : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (hw : IsPosDefTensor02 w)
    (U : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (hU : U ∈ 𝓝 0) :
    ∃ (μ : Measure (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
      (Kset : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)),
      IsProbabilityMeasure μ ∧ IsCompact Kset ∧ μ Ksetᶜ = 0 ∧ Kset ⊆ U ∧
        (∀ v ∈ Kset, IsPosDefTensor02 (w + v)) ∧
        μ {v : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
          w + v ∈ S_bad} = 0 := by
  obtain ⟨K, e, hKclosed, hSsub, hline⟩ := hcover
  exact corSmallPerturbations_of_closedCover S_bad hSbad K e hKclosed hSsub
    (fun j => (hline j).1) (fun j => (hline j).2) w hw U hU


end HilbertCube


/-! ## Divergence-free subspace and the right inverse of `cor:joint-fast-responses` -/

section DivFree

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]

/-- The `g`-divergence-free symmetric two-tensors form a real submodule.  This is the space in
which the right inverse of `cor:joint-fast-responses` takes its values. -/
def sec16DivFreeSubmodule
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (frame : (x : M) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    Submodule ℝ (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) where
  carrier := {A | sec16DivFree g.toMetric frame A}
  zero_mem' := by
    change sec16DivFree g.toMetric frame 0
    intro x v
    rw [SymmTensor02Field.toTensor0SField_zero]
    rw [iterCov_zero_field]
    simp
  add_mem' := by
    intro A B hA hB
    change sec16DivFree g.toMetric frame A at hA
    change sec16DivFree g.toMetric frame B at hB
    unfold sec16DivFree at hA hB
    change sec16DivFree g.toMetric frame (A + B)
    intro x v
    rw [SymmTensor02Field.toTensor0SField_add, iterCov_add]
    simp only [ContMDiffSection.coe_add, Pi.add_apply, add_apply, Finset.sum_add_distrib]
    rw [hA x v, hB x v, add_zero]
  smul_mem' := by
    intro c A hA
    change sec16DivFree g.toMetric frame A at hA
    unfold sec16DivFree at hA
    change sec16DivFree g.toMetric frame (c • A)
    intro x v
    rw [SymmTensor02Field.toTensor0SField_smul]
    rw [iterCov_const_smul]
    simp only [ContMDiffSection.coe_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, hA x v, mul_zero]

omit [CompactSpace M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M] in
/-- `cor:joint-fast-responses`, linear-algebra form: the two functionals of every marked
witness, restricted to the `g(0)`-divergence-free subspace, have a common linear right inverse
whenever the `2r` restrictions are linearly independent. -/
theorem corJointFastResponses_of_linearIndependent_divFree
    {r : ℕ} (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (frame : (x : M) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)
    (T L : Fin r → sec16DivFreeSubmodule g frame →ₗ[ℝ] ℝ)
    (h : LinearIndependent ℝ (pairFamily T L)) :
    ∃ rightInverse : (Fin r → ℝ) → (Fin r → ℝ) →
        sec16DivFreeSubmodule g frame,
      (∀ (cT cL : Fin r → ℝ) (i : Fin r),
        T i (rightInverse cT cL) = cT i ∧ L i (rightInverse cT cL) = cL i) ∧
      (∀ (cT cT' cL cL' : Fin r → ℝ),
        rightInverse (cT + cT') (cL + cL') =
          rightInverse cT cL + rightInverse cT' cL') ∧
      (∀ (a : ℝ) (cT cL : Fin r → ℝ),
        rightInverse (a • cT) (a • cL) = a • rightInverse cT cL) ∧
      (∀ (cT cL : Fin r → ℝ), sec16DivFree g.toMetric frame
        (rightInverse cT cL : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)) := by
  obtain ⟨rightInverse, hvals, hadd, hsmul⟩ :=
    exists_rightInverse_of_linearIndependent T L h
  refine ⟨rightInverse, hvals, hadd, hsmul, ?_⟩
  intro cT cL
  exact (rightInverse cT cL).2

end DivFree


/-- `cor:joint-fast-responses`, full-space form: the two functionals of every marked witness
on the whole space of symmetric two-tensors, restricted to the `g(0)`-divergence-free
subspace, have a common linear right inverse whenever the `2r` restrictions are linearly
independent.  This is the form of `CorJointFastResponsesStatement` (the functionals are
defined on the ambient space, and the right inverse lands in the divergence-free subspace). -/
theorem corJointFastResponses_of_linearIndependent_full
    {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [T2Space M]
    {r : ℕ} (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (frame : (x : M) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)
    (T L : Fin r → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M →ₗ[ℝ] ℝ)
    (h : LinearIndependent ℝ (fun p : Fin r × Bool =>
      (pairFamily T L p).comp (sec16DivFreeSubmodule g frame).subtype)) :
    Function.Surjective (jointMap T L) ∧
      ∃ rightInverse : (Fin r → ℝ) → (Fin r → ℝ) →
          SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M,
        (∀ (cT cL : Fin r → ℝ) (i : Fin r),
          T i (rightInverse cT cL) = cT i ∧ L i (rightInverse cT cL) = cL i) ∧
        (∀ (cT cT' cL cL' : Fin r → ℝ),
          rightInverse (cT + cT') (cL + cL') =
            rightInverse cT cL + rightInverse cT' cL') ∧
        (∀ (a : ℝ) (cT cL : Fin r → ℝ),
          rightInverse (a • cT) (a • cL) = a • rightInverse cT cL) ∧
        (∀ (cT cL : Fin r → ℝ),
          sec16DivFree g.toMetric frame (rightInverse cT cL)) := by
  let D := sec16DivFreeSubmodule g frame
  let TD : Fin r → D →ₗ[ℝ] ℝ := fun i => (T i).comp D.subtype
  let LD : Fin r → D →ₗ[ℝ] ℝ := fun i => (L i).comp D.subtype
  have hfun : pairFamily TD LD =
      fun p : Fin r × Bool => (pairFamily T L p).comp D.subtype := by
    funext p
    rcases p with ⟨i, b⟩
    cases b <;> rfl
  have hD : LinearIndependent ℝ (pairFamily TD LD) := by
    rw [hfun]
    exact h
  obtain ⟨rightInverseD, hvalsD, haddD, hsmulD⟩ :=
    exists_rightInverse_of_linearIndependent TD LD hD
  let rightInverse : (Fin r → ℝ) → (Fin r → ℝ) →
      SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
    fun cT cL => (rightInverseD cT cL : D)
  have hsurj : Function.Surjective (jointMap T L) := by
    intro y
    obtain ⟨vD, hvD⟩ := jointMap_surjective_of_linearIndependent TD LD hD y
    exact ⟨(vD : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M), hvD⟩
  refine ⟨hsurj, rightInverse, ?_, ?_, ?_, ?_⟩
  · intro cT cL i
    exact hvalsD cT cL i
  · intro cT cT' cL cL'
    exact congrArg (fun A : D =>
      (A : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
      (haddD cT cT' cL cL')
  · intro a cT cL
    exact congrArg (fun A : D =>
      (A : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
      (hsmulD a cT cL)
  · intro cT cL
    exact (rightInverseD cT cL).2

end GenericTypeI


