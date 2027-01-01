/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable Helper1, Claude-assisted)
-/
/-
UNIT L2 — test forms and the native LF topology (FC3, FC4, FC5, O2).

STATUS: elaborated in the final whole-chain run (the project notes). It contains no
`sorry`, `admit`, `axiom`, `native_decide` or placeholder proof, and no hypothesis containing
its conclusion.

Base module: the fixed contract
the project notes (sha256 71909cd8…),
installed as `RicciFlow.Analysis.Complex.CanonicalPotentialCurrent`. This file does not modify
the contract. The §0 binders and local instances are repeated verbatim.

Out of scope here (unit L1): J-pullbacks, dᶜ/ddᶜ, degree casts. None is mentioned.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent

/-!
# Test forms and the native LF topology (FC3–FC5, O2)

Helper1 unit L2 (frozen seal 81d8f7b5), as a fresh proof copy with the disclosed P002 repairs
(module docstring; `private` borel instances; no local `LocallyCompactSpace` instance;
`rfl` after `simp only` in `nhds_formSmooth`; `let` for two proof-local topologies; minimal
section variables).
-/

noncomputable section

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent

open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge reindex chartTopCoefficient
  chartTopIntegral chartPullback)
open DifferentialGeometry.ComplexDifferential (manifoldDc manifoldDdc)
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)

universe uE uM

/-! ## §0 (verbatim from the contract) -/

-- (P003 proof-copy repair) Only the binders these lemmas use (`unusedSectionVars`; P002's `omit`
-- route cascaded).
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

-- The real manifold structure of the original holomorphic atlas, as in the accepted
-- `ComplexTopFormIntegral` leaf.
attribute [local instance] ComplexManifold.realIsManifold

-- The Borel σ-algebra of the ORIGINAL topology.
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

-- (P002 repair, as A03 in the statement) The derived local compactness has no synthesis order as a
-- local instance; it is not needed in this file (`μ` carries its own `letI`).

-- (repair 3, project review) The existing DG normed structures on tangent spaces, as local instances.
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

/-! ## FC3: support, test forms, Fréchet pieces -/

section FC3

variable {k : ℕ}

/-! ### `VanishesOff` -/

/-- The zero form vanishes off every set. -/
theorem vanishesOff_zero (K : Set M) : VanishesOff (0 : Form E M k) K :=
  fun _ _ => rfl

/-- Vanishing off a set persists for every larger set. -/
theorem VanishesOff.mono {α : Form E M k} {K L : Set M} (h : VanishesOff α K)
    (hKL : K ⊆ L) : VanishesOff α L :=
  fun x hx => h x fun hxK => hx (hKL hxK)

/-- Support of a sum: two forms vanishing off `K` have a sum vanishing off `K`. -/
theorem VanishesOff.add {α β : Form E M k} {K : Set M} (ha : VanishesOff α K)
    (hb : VanishesOff β K) : VanishesOff (α + β) K :=
  fun x hx => by simp [ha x hx, hb x hx]

/-- Support of a scalar multiple. -/
theorem VanishesOff.smul {α : Form E M k} {K : Set M} (c : ℝ) (h : VanishesOff α K) :
    VanishesOff (c • α) K :=
  fun x hx => by simp [h x hx]

/-- Support of a negative. -/
theorem VanishesOff.neg {α : Form E M k} {K : Set M} (h : VanishesOff α K) :
    VanishesOff (-α) K := by
  rw [← neg_one_smul ℝ α]
  exact h.smul (-1)

/-- Support of a difference. -/
theorem VanishesOff.sub {α β : Form E M k} {K : Set M} (ha : VanishesOff α K)
    (hb : VanishesOff β K) : VanishesOff (α - β) K := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

/-- Support of a finite sum. -/
theorem vanishesOff_finsetSum {ι : Type*} (s : Finset ι) {α : ι → Form E M k} {K : Set M}
    (h : ∀ i ∈ s, VanishesOff (α i) K) : VanishesOff (∑ i ∈ s, α i) K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact vanishesOff_zero K
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### `IsTestForm` -/

/-- A form vanishing off a compact set is a test form. -/
theorem IsTestForm.of_vanishesOff {α : Form E M k} {K : Set M} (hK : IsCompact K)
    (h : VanishesOff α K) : IsTestForm α :=
  ⟨K, hK, h⟩

/-- The zero form is a test form (support `∅`). -/
theorem isTestForm_zero : IsTestForm (0 : Form E M k) :=
  ⟨∅, isCompact_empty, vanishesOff_zero ∅⟩

/-- Sum of test forms; the support is contained in the union of the two supports. -/
theorem IsTestForm.add {α β : Form E M k} (ha : IsTestForm α) (hb : IsTestForm β) :
    IsTestForm (α + β) := by
  obtain ⟨K, hK, hαK⟩ := ha
  obtain ⟨L, hL, hβL⟩ := hb
  exact ⟨K ∪ L, hK.union hL, (hαK.mono subset_union_left).add (hβL.mono subset_union_right)⟩

/-- Scalar multiple of a test form; same support. -/
theorem IsTestForm.smul {α : Form E M k} (c : ℝ) (h : IsTestForm α) : IsTestForm (c • α) := by
  obtain ⟨K, hK, hαK⟩ := h
  exact ⟨K, hK, hαK.smul c⟩

/-- Negative of a test form. -/
theorem IsTestForm.neg {α : Form E M k} (h : IsTestForm α) : IsTestForm (-α) := by
  obtain ⟨K, hK, hαK⟩ := h
  exact ⟨K, hK, hαK.neg⟩

/-- Difference of test forms. -/
theorem IsTestForm.sub {α β : Form E M k} (ha : IsTestForm α) (hb : IsTestForm β) :
    IsTestForm (α - β) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

/-- Finite sum of test forms. -/
theorem isTestForm_finsetSum {ι : Type*} (s : Finset ι) {α : ι → Form E M k}
    (h : ∀ i ∈ s, IsTestForm (α i)) : IsTestForm (∑ i ∈ s, α i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isTestForm_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Two test forms vanish off one common compact set. -/
theorem IsTestForm.exists_common {α β : Form E M k} (ha : IsTestForm α) (hb : IsTestForm β) :
    ∃ K : Set M, IsCompact K ∧ VanishesOff α K ∧ VanishesOff β K := by
  obtain ⟨K, hK, hαK⟩ := ha
  obtain ⟨L, hL, hβL⟩ := hb
  exact ⟨K ∪ L, hK.union hL, hαK.mono subset_union_left, hβL.mono subset_union_right⟩

/-! ### The submodules `TestForm` and `SupportedIn` -/

/-- Membership in the test-form submodule. -/
theorem mem_testForm_iff {α : Form E M k} : α ∈ TestForm E M k ↔ IsTestForm α :=
  Iff.rfl

/-- Membership in the submodule of forms vanishing off `K`. -/
theorem mem_supportedIn_iff {α : Form E M k} {K : Set M} :
    α ∈ SupportedIn E M k K ↔ VanishesOff α K :=
  Iff.rfl

/-- A test form is a form supported in some compact set. -/
theorem mem_testForm_iff_exists_supportedIn {α : Form E M k} :
    α ∈ TestForm E M k ↔ ∃ K : Set M, IsCompact K ∧ α ∈ SupportedIn E M k K :=
  Iff.rfl

/-- Every element of the test-form space is a test form. -/
theorem isTestForm_coe (η : TestForm E M k) : IsTestForm (η : Form E M k) :=
  η.property

/-- The Fréchet pieces increase with the compact set. -/
theorem supportedIn_mono {K L : Set M} (hKL : K ⊆ L) :
    SupportedIn E M k K ≤ SupportedIn E M k L :=
  fun _ h => VanishesOff.mono h hKL

/-- Each Fréchet piece over a compact set lies in the test-form space. -/
theorem supportedIn_le_testForm {K : Set M} (hK : IsCompact K) :
    SupportedIn E M k K ≤ TestForm E M k :=
  fun _ h => ⟨K, hK, h⟩

/-- The coercion of test forms to forms is additive. -/
@[simp] theorem testForm_coe_add (η η' : TestForm E M k) :
    ((η + η' : TestForm E M k) : Form E M k) = (η : Form E M k) + (η' : Form E M k) :=
  rfl

/-- The coercion of test forms to forms commutes with real scalars. -/
@[simp] theorem testForm_coe_smul (c : ℝ) (η : TestForm E M k) :
    ((c • η : TestForm E M k) : Form E M k) = c • (η : Form E M k) :=
  rfl

/-- The coercion of test forms to forms sends zero to zero. -/
@[simp] theorem testForm_coe_zero : ((0 : TestForm E M k) : Form E M k) = 0 :=
  rfl

end FC3

/-! ## FC4: the C^∞-on-compacts topology on forms -/

section FC4

/-- The `j`-th coordinate jet of a `k`-form in the smooth chart `e`, as an element of the space
of functions on the chart target with the topology of uniform convergence on compact sets.
These are exactly the defining maps of `formSmoothTopology`. -/
def formJet {k : ℕ} (e : SmoothMapTopology.Chart E M) (j : ℕ) (α : Form E M k) :
    UniformOnFun e.val.target (E [×j]→L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
      {S : Set e.val.target | IsCompact S} :=
  UniformOnFun.ofFun {S : Set e.val.target | IsCompact S}
    (fun z : e.val.target => iteratedFDerivWithin ℝ j (chartPullback e.val α) e.val.target z)

/-- Evaluation of the `j`-th chart jet of a form. -/
theorem formJet_apply {k : ℕ} (e : SmoothMapTopology.Chart E M) (j : ℕ) (α : Form E M k)
    (z : e.val.target) :
    UniformOnFun.toFun {S : Set e.val.target | IsCompact S} (formJet e j α) z =
      iteratedFDerivWithin ℝ j (chartPullback e.val α) e.val.target z :=
  rfl

/-- `formSmoothTopology` is the initial topology of the jet maps. -/
theorem formSmoothTopology_eq (k : ℕ) :
    formSmoothTopology E M k =
      ⨅ (e : SmoothMapTopology.Chart E M) (j : ℕ),
        TopologicalSpace.induced (formJet (k := k) e j) inferInstance :=
  rfl

/-- Every defining jet map is continuous for `formSmoothTopology`. -/
theorem continuous_formJet {k : ℕ} (e : SmoothMapTopology.Chart E M) (j : ℕ) :
    @Continuous (Form E M k) _ (formSmoothTopology E M k) _ (formJet (k := k) e j) := by
  rw [formSmoothTopology_eq]
  exact continuous_iInf_dom (i := e) (continuous_iInf_dom (i := j) continuous_induced_dom)

/-- The neighbourhood filter of `formSmoothTopology`. -/
theorem nhds_formSmooth {k : ℕ} (α : Form E M k) :
    @nhds _ (formSmoothTopology E M k) α =
      ⨅ (e : SmoothMapTopology.Chart E M) (j : ℕ),
        Filter.comap (formJet (k := k) e j) (𝓝 (formJet e j α)) := by
  simp only [nhds_iInf, nhds_induced]
  rfl

/-- Convergence for `formSmoothTopology`, along an arbitrary filter: convergence of every
coordinate jet in every smooth chart. -/
theorem tendsto_formSmooth_iff {k : ℕ} {ι : Type*} {l : Filter ι} {F : ι → Form E M k}
    {β : Form E M k} :
    @Tendsto ι (Form E M k) F l (@nhds _ (formSmoothTopology E M k) β) ↔
      ∀ (e : SmoothMapTopology.Chart E M) (j : ℕ),
        Tendsto (fun i => formJet e j (F i)) l (𝓝 (formJet e j β)) := by
  rw [nhds_formSmooth]
  simp only [tendsto_iInf, tendsto_comap_iff, Function.comp_def]

/-- Convergence for `formSmoothTopology` is uniform convergence on compact subsets of chart
targets of every coordinate derivative of every chart pullback. -/
theorem tendsto_formSmooth_iff_tendstoUniformlyOn {k : ℕ} {ι : Type*} {l : Filter ι}
    {F : ι → Form E M k} {β : Form E M k} :
    @Tendsto ι (Form E M k) F l (@nhds _ (formSmoothTopology E M k) β) ↔
      ∀ (e : SmoothMapTopology.Chart E M) (j : ℕ) (S : Set e.val.target), IsCompact S →
        TendstoUniformlyOn
          (fun i (z : e.val.target) =>
            iteratedFDerivWithin ℝ j (chartPullback e.val (F i)) e.val.target z)
          (fun z : e.val.target =>
            iteratedFDerivWithin ℝ j (chartPullback e.val β) e.val.target z) l S := by
  rw [tendsto_formSmooth_iff]
  refine forall_congr' fun e => forall_congr' fun j => ?_
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  exact Iff.rfl

/-- The same criterion in ε–dist form. -/
theorem tendsto_formSmooth_iff_dist {k : ℕ} {ι : Type*} {l : Filter ι}
    {F : ι → Form E M k} {β : Form E M k} :
    @Tendsto ι (Form E M k) F l (@nhds _ (formSmoothTopology E M k) β) ↔
      ∀ (e : SmoothMapTopology.Chart E M) (j : ℕ) (S : Set e.val.target), IsCompact S →
        ∀ ε > 0, ∀ᶠ i in l, ∀ z ∈ S,
          dist (iteratedFDerivWithin ℝ j (chartPullback e.val β) e.val.target z)
            (iteratedFDerivWithin ℝ j (chartPullback e.val (F i)) e.val.target z) < ε := by
  rw [tendsto_formSmooth_iff_tendstoUniformlyOn]
  simp only [Metric.tendstoUniformlyOn_iff]

/-- `SmoothlyTendsto` is convergence of every coordinate jet in every smooth chart. -/
theorem smoothlyTendsto_iff {k : ℕ} {α : ℕ → Form E M k} {β : Form E M k} :
    SmoothlyTendsto α β ↔ ∀ (e : SmoothMapTopology.Chart E M) (j : ℕ),
      Tendsto (fun n => formJet e j (α n)) atTop (𝓝 (formJet e j β)) :=
  tendsto_formSmooth_iff

/-- `SmoothlyTendsto` as uniform convergence of all chart jets on compacts. -/
theorem smoothlyTendsto_iff_tendstoUniformlyOn {k : ℕ} {α : ℕ → Form E M k}
    {β : Form E M k} :
    SmoothlyTendsto α β ↔
      ∀ (e : SmoothMapTopology.Chart E M) (j : ℕ) (S : Set e.val.target), IsCompact S →
        TendstoUniformlyOn
          (fun n (z : e.val.target) =>
            iteratedFDerivWithin ℝ j (chartPullback e.val (α n)) e.val.target z)
          (fun z : e.val.target =>
            iteratedFDerivWithin ℝ j (chartPullback e.val β) e.val.target z) atTop S :=
  tendsto_formSmooth_iff_tendstoUniformlyOn

/-- The constant sequence converges in `formSmoothTopology`. -/
theorem smoothlyTendsto_const {k : ℕ} (β : Form E M k) : SmoothlyTendsto (fun _ => β) β := by
  let : TopologicalSpace (Form E M k) := formSmoothTopology E M k
  exact tendsto_const_nhds

/-- On a Fréchet piece, every jet map is continuous for the subspace topology. -/
theorem continuous_formJet_piece {k : ℕ} (K : Set M) (e : SmoothMapTopology.Chart E M)
    (j : ℕ) :
    @Continuous {β : Form E M k // VanishesOff β K} _
      (TopologicalSpace.induced Subtype.val (formSmoothTopology E M k)) _
      (fun α => formJet e j α.val) := by
  let : TopologicalSpace (Form E M k) := formSmoothTopology E M k
  exact (continuous_formJet e j).comp continuous_subtype_val

end FC4

/-! ## FC5: the original topology, the LF topology, and O2 -/

section FC5

/-- `testOriginalTop` is finer than the LF topology (Mathlib `TestFunction.originalTop_le`). -/
theorem testOriginalTop_le (k : ℕ) : testOriginalTop E M k ≤ testTopology E M k :=
  le_sInf fun _ ⟨h, _⟩ => h

/-- A locally convex vector topology is coarser than the LF topology iff it is coarser than
`testOriginalTop` (Mathlib `TestFunction.topologicalSpace_le_iff`). -/
theorem testTopology_le_iff {k : ℕ} {t : TopologicalSpace (TestForm E M k)}
    [@IsTopologicalAddGroup _ t _] [@ContinuousSMul ℝ _ _ _ t]
    [@LocallyConvexSpace ℝ _ _ _ _ _ t] :
    testTopology E M k ≤ t ↔ testOriginalTop E M k ≤ t :=
  ⟨le_trans (testOriginalTop_le k), fun H => sInf_le ⟨H, inferInstance, inferInstance,
    inferInstance⟩⟩

/-- The LF topology is a group topology. -/
theorem isTopologicalAddGroup_testTopology (k : ℕ) :
    @IsTopologicalAddGroup (TestForm E M k) (testTopology E M k) _ :=
  isTopologicalAddGroup_sInf fun _ ⟨_, ht, _, _⟩ => ht

/-- Scalar multiplication is continuous for the LF topology. -/
theorem continuousSMul_testTopology (k : ℕ) :
    @ContinuousSMul ℝ (TestForm E M k) _ _ (testTopology E M k) :=
  continuousSMul_sInf fun _ ⟨_, _, ht, _⟩ => ht

/-- The LF topology is locally convex. -/
theorem locallyConvexSpace_testTopology (k : ℕ) :
    @LocallyConvexSpace ℝ (TestForm E M k) _ _ _ _ (testTopology E M k) :=
  LocallyConvexSpace.sInf fun _ ⟨_, _, _, ht⟩ => ht

/-- Each Fréchet piece includes continuously into the LF space
(Mathlib `TestFunction.continuous_ofSupportedIn`). -/
theorem continuous_testIncl {k : ℕ} (K : Set M) (hK : IsCompact K) :
    @Continuous {β : Form E M k // VanishesOff β K} (TestForm E M k)
      (TopologicalSpace.induced Subtype.val (formSmoothTopology E M k)) (testTopology E M k)
      (fun α => (⟨α.val, ⟨K, hK, α.property⟩⟩ : TestForm E M k)) := by
  rw [continuous_iff_coinduced_le]
  exact le_trans
    (le_iSup₂_of_le (f := fun (K' : Set M) (hK' : IsCompact K') =>
        TopologicalSpace.coinduced
          (fun α : {β : Form E M k // VanishesOff β K'} =>
            (⟨α.val, ⟨K', hK', α.property⟩⟩ : TestForm E M k))
          (TopologicalSpace.induced Subtype.val (formSmoothTopology E M k))) K hK le_rfl)
    (testOriginalTop_le k)

/-- UNIVERSAL PROPERTY, general target: a linear map from the test-form space to a locally
convex real topological vector space is LF-continuous iff it is continuous on every Fréchet
piece. Transcription of Mathlib `TestFunction.continuous_iff_continuous_comp`. -/
theorem continuous_testLinear_iff {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    [t : TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [LocallyConvexSpace ℝ V] (T : TestForm E M k →ₗ[ℝ] V) :
    @Continuous _ _ (testTopology E M k) _ T ↔
      ∀ (K : Set M) (hK : IsCompact K),
        @Continuous {β : Form E M k // VanishesOff β K} V
          (TopologicalSpace.induced Subtype.val (formSmoothTopology E M k)) _
          (fun α => T ⟨α.val, ⟨K, hK, α.property⟩⟩) := by
  have h1 : @IsTopologicalAddGroup (TestForm E M k) (TopologicalSpace.induced T t) _ :=
    isTopologicalAddGroup_induced T
  have h2 : @ContinuousSMul ℝ (TestForm E M k) _ _ (TopologicalSpace.induced T t) :=
    continuousSMul_induced T
  have h3 : @LocallyConvexSpace ℝ (TestForm E M k) _ _ _ _ (TopologicalSpace.induced T t) :=
    LocallyConvexSpace.induced T
  calc @Continuous _ _ (testTopology E M k) _ T
      ↔ testTopology E M k ≤ TopologicalSpace.induced T t := continuous_iff_le_induced
    _ ↔ testOriginalTop E M k ≤ TopologicalSpace.induced T t := testTopology_le_iff
    _ ↔ ∀ (K : Set M) (hK : IsCompact K),
          TopologicalSpace.coinduced
              (fun α : {β : Form E M k // VanishesOff β K} =>
                (⟨α.val, ⟨K, hK, α.property⟩⟩ : TestForm E M k))
              (TopologicalSpace.induced Subtype.val (formSmoothTopology E M k)) ≤
            TopologicalSpace.induced T t := iSup₂_le_iff
    _ ↔ ∀ (K : Set M) (hK : IsCompact K),
          @Continuous {β : Form E M k // VanishesOff β K} V
            (TopologicalSpace.induced Subtype.val (formSmoothTopology E M k)) _
            (fun α => T ⟨α.val, ⟨K, hK, α.property⟩⟩) :=
        forall_congr' fun K => forall_congr' fun hK =>
          continuous_iff_le_induced.symm.trans continuous_coinduced_dom

/-- O2, exactly the contract statement. -/
theorem testUniversalProperty : TestUniversalPropertyStatement (E := E) (M := M) :=
  fun _ T => continuous_testLinear_iff T

/-- The direction of O2 used by continuity proofs. -/
theorem continuous_testLinear_of_pieces {k : ℕ} (T : TestForm E M k →ₗ[ℝ] ℝ)
    (h : ∀ (K : Set M) (hK : IsCompact K),
      @Continuous {β : Form E M k // VanishesOff β K} ℝ
        (TopologicalSpace.induced Subtype.val (formSmoothTopology E M k)) _
        (fun α => T ⟨α.val, ⟨K, hK, α.property⟩⟩)) :
    @Continuous _ _ (testTopology E M k) _ T :=
  (testUniversalProperty k T).2 h

end FC5

end ComplexManifold.PotentialCurrent
