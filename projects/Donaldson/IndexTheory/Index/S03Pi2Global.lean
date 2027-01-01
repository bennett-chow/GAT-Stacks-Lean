import IndexTheory.Index.S03Pi2Euclid
import IndexTheory.Index.S03Pi2CotangentWords
import IndexTheory.Index.S03LeibnizGeometry
import IndexTheory.Index.S03ProductsInput
import IndexTheory.Index.SpinorVariationFiniteProduct4
import Mathlib.Tactic.Linter

/-!
# S03 products: Π2 on the manifold

`cliffordH2Bound_holds` proves the frozen `S03Products.CliffordH2Bound`:
`‖β·s‖_{H2} ≤ c ‖β‖_{H3} ‖s‖_{H2}` for Clifford multiplication by a smooth real 1-form `β` on
smooth positive spinors `s`.

The proof follows the template of `VariationFiniteProduct4.exists_uniform_variation_H2_joint_bound`
(positive half):

* `joint_local_bound_pi2`: an abstract joint bound in which the heavy manifold terms enter only
  as opaque families; it combines the level-3 fixed-geometry bound
  `S03LeibnizGeometry.exists_uniform_fixed_word_bound_level` with the Π2 Euclidean core
  `S03Pi2Euclid.exists_pi2_word_bound`;
* `local_H2_bound`: the local Π2 bound on one auxiliary chart, from the cotangent words at
  level 3 (`S03Pi2CotangentWords.exists_realForm_words_le_H3`), the spinor cutoff words and the
  negative-spinor reconstruction;
* `cliffordH2Bound_holds`: the sum over the finite mixed-frame cover.

Transplanted from the pi-products scout probe `scoutpi-33b`.
-/

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.S03Pi2Global
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionChartL2 HermitianSectionL2
open FiniteWordEmbeddings OrderedWordNorm FiniteMixedProducts
open MetricComplexCotangent VariationCompact4 VariationWeitzenbock4 HermitianScalarMultiplier
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

private theorem finite_norm_bound {L X : Type*} [Fintype L] [SeminormedAddCommGroup X]
    (x : X) (ys : L → X) (he : x = ∑ j, ys j) (K : L → ℝ) (M N : ℝ)
    (hb : ∀ j, ‖ys j‖ ≤ K j*M*N) : ‖x‖ ≤ (∑ j, K j)*M*N := by
  have h := (norm_sum_le Finset.univ ys).trans (Finset.sum_le_sum fun j _ => hb j)
  exact (congrArg norm he).trans_le (h.trans_eq (by simp only [Finset.sum_mul]))

variable  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  {κ : Type*} (Q : MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Abstract joint bound for Π2 (template `VariationFiniteProduct4.joint_local_bound`): heavy
manifold terms enter only as opaque families `v`, `u`, `w`. -/
theorem joint_local_bound_pi2 {d : ℕ} {W F G S T : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (hd : d = 4)
    (Z : EuclideanSpace ℝ (Fin d) → W →L[ℝ] (F →L[ℝ] G))
    (hZ : ContDiff ℝ ∞ Z) (hZc : HasCompactSupport Z)
    (v : S → EuclideanSpace ℝ (Fin d) → W) (u : T → EuclideanSpace ℝ (Fin d) → F)
    (w : S → T → EuclideanSpace ℝ (Fin d) → G)
    (np : S → ℝ) (ns : T → ℝ) (no : S → T → ℝ)
    (hnp : ∀ s, 0 ≤ np s) (hns : ∀ s, 0 ≤ ns s)
    (hv : ∀ s, ContDiff ℝ ∞ (v s)) (hvc : ∀ s, HasCompactSupport (v s))
    (hu : ∀ s, ContDiff ℝ ∞ (u s)) (huc : ∀ s, HasCompactSupport (u s))
    (hw : ∀ s t, w s t = fun x => Z x (v s x) (u t x))
    (hc : ∃ A : ℝ, 0 ≤ A ∧ ∀ s, WordL2Bound 3 (v s) (A*np s))
    (hi : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, WordL2Bound 2 (u t) (B*ns t))
    (hr : ∃ D : ℝ, 0 ≤ D ∧ ∀ s t N, 0 ≤ N → WordL2Bound 2 (w s t) N → no s t ≤ D*N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, no s t ≤ K*np s*ns t := by
  obtain ⟨A,hA,hc⟩ := hc
  obtain ⟨B,hB,hi⟩ := hi
  obtain ⟨D,hD,hr⟩ := hr
  obtain ⟨K2,hK2,hfix⟩ :=
    S03LeibnizGeometry.exists_uniform_fixed_word_bound_level Z hZ hZc 3 le_rfl
  obtain ⟨Ce,hCe,hcore⟩ :=
    S03Pi2Euclid.exists_pi2_word_bound (F := F) (G := G) hd (tsupport Z) hZc
  refine ⟨D*Ce*(K2*A)*B, by positivity, ?_⟩
  intro s t
  have hAK : tsupport (fun x => Z x (v s x)) ⊆ tsupport Z := closure_mono (by
    intro x hx
    change Z x (v s x) ≠ 0 at hx
    change Z x ≠ 0
    intro hz
    exact hx (by rw [hz]; rfl))
  have hAw := hfix (v s) (hv s) (hvc s) (A*np s) (mul_nonneg hA (hnp s)) (hc s)
  have hwords : WordL2Bound 2 (w s t) (Ce*(K2*(A*np s))*(B*ns t)) := by
    rw [hw s t]
    intro r hr α
    exact (hcore (fun x => Z x (v s x)) (u t) (hZ.clm_apply (hv s)) (hu t) hAK (huc t)
      _ _ (mul_nonneg hK2 (mul_nonneg hA (hnp s))) (mul_nonneg hB (hns t)) hAw (hi t) r hr α).2
  exact (hr s t _ (by have := hnp s; have := hns t; positivity) hwords).trans_eq (by ring)

/-- One auxiliary chart: the local Π2 bound (template `positive_local_H2_bound`). -/
theorem local_H2_bound
    (c : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hC : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt c))
    (η : M → ℝ) (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηc : tsupport η ⊆ (chartAt H c).source)
    (hηQ : tsupport η ⊆ (trivializationAt C4 Q.complexCore.Fiber c).baseSet)
    (Z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E4)) →
      C4 →L[ℝ] (positiveSpinors →L[ℝ] negativeSpinors))
    (hZ : ContDiff ℝ ∞ Z) (hZc : HasCompactSupport Z)
    (hcoord : ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g),
      chartCoordinatesLinear I c c χ (toSection I _ (positiveVariationSmooth g q hm hq β s)) =
        fun y => Z y (chartCoordinatesLinear I c c η (Q.fromRealForm β) y)
          (chartCoordinatesLinear I c c χ (toSection I _ s) y)) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g),
      ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
          (positiveVariationSmooth g q hm hq β s))‖ ≤
        P * ‖MetricCotangentH3Real.realSmoothH3 Q σ a₀ b₀ ha₀ hb₀ β‖ *
          ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors)
            (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ := by
  have hcoef :=
    S03Pi2CotangentWords.exists_realForm_words_le_H3 Q σ a₀ b₀ ha₀ hb₀ c c ⟨η, hη⟩ hηc hηQ
  have hspin := SpinorFiniteWordBounds4.exists_arbitrary_cutoff_words_le_H2
    (C := C) g q hm hq ρ a b ha hb c c χ hc hC
  have hrec := SpinorWordReconstruction4.exists_negative_H2_cutoff_le_words
    (C := C) g q hm hq ρ a b ha hb c c χ hc hC
  exact joint_local_bound_pi2 (by simp : Module.finrank ℝ E4 = 4) Z hZ hZc
    (fun β => chartCoordinatesLinear I c c η (Q.fromRealForm β))
    (fun s => chartCoordinatesLinear I c c χ (toSection I _ s))
    (fun β s => chartCoordinatesLinear I c c χ
      (toSection I _ (positiveVariationSmooth g q hm hq β s)))
    (fun β => ‖MetricCotangentH3Real.realSmoothH3 Q σ a₀ b₀ ha₀ hb₀ β‖)
    (fun s => ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖)
    (fun β s => ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors)
      (V := C.negativeCore.Fiber) I g ρ a b ha hb (smoothMultiplier I
        (riemannianVolumeMeasure I M g) χ.contMDiff (positiveVariationSmooth g q hm hq β s))‖)
    (fun β => S03Pi2CotangentWords.realSmoothH3_norm_nonneg Q σ a₀ b₀ ha₀ hb₀ β)
    (fun _ => norm_nonneg _)
    (fun β => chartCoordinates_contDiff I c c hη hηc hηQ (Q.fromRealForm β))
    (fun β => chartCoordinates_hasCompactSupport I c c hηc (Q.fromRealForm β))
    (fun s => chartCoordinates_contDiff I c c χ.contMDiff hc hC (toSection I _ s))
    (fun s => chartCoordinates_hasCompactSupport I c c hc (toSection I _ s)) hcoord
    ⟨hcoef.choose, hcoef.choose_spec.1, hcoef.choose_spec.2⟩
    ⟨hspin.choose, hspin.choose_spec.1, hspin.choose_spec.2.1⟩
    ⟨hrec.choose, hrec.choose_spec.1,
      fun β s => hrec.choose_spec.2 (positiveVariationSmooth g q hm hq β s)⟩

include q hm hq ha hb ha₀ hb₀ in
/-- **Π2 proved**: the frozen `S03Products.CliffordH2Bound`, i.e.
`‖β·s‖_{H2} ≤ c ‖β‖_{H3} ‖s‖_{H2}` for every smooth real 1-form `β` and smooth positive spinor
`s`. -/
theorem cliffordH2Bound_holds :
    S03Products.CliffordH2Bound C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ := by
  classical
  obtain ⟨L, hL, χ, c, η, Zp, _Zm, hc, hC, _hQ, hη, _hηK, hηc, _hηC, hηQ, _hone, _hrange,
    hZp, hZpc, _hZm, _hZmc, hlaws⟩ := FiniteMixedFrameFields4.exists_finite_mixed_fields
      (C := C) g Q q hm hq
  have hloc (j : L) := local_H2_bound C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ (c j) (χ j)
    (hc j) (hC j) (η j) (hη j) (hηc j) (hηQ j) (Zp j) (hZp j) (hZpc j)
    (fun β => (hlaws j β).1)
  let P : L → ℝ := fun j => (hloc j).choose
  have hP : 0 ≤ ∑ j, P j := Finset.sum_nonneg fun j _ => (hloc j).choose_spec.1
  refine ⟨∑ j, P j, hP, ?_⟩
  intro β s
  let out := positiveVariationSmooth g q hm hq β s
  let parts : L → NegativeSmoothL2 C g :=
    fun j => smoothMultiplier I (riemannianVolumeMeasure I M g) (χ j).contMDiff out
  let e := HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g ρ a b ha hb
  have he : (∑ j, parts j) = out := by
    change (∑ j, χ j • toSection I (riemannianVolumeMeasure I M g) out :
      ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) = toSection I _ out
    exact DiracChartEstimate4.sum_partition_smul χ (toSection I _ out)
  have hee : e out = ∑ j, e (parts j) :=
    (congrArg e he).symm.trans (map_sum e parts Finset.univ)
  exact finite_norm_bound (e out) (fun j => e (parts j)) hee P _ _
    (fun j => (hloc j).choose_spec.2 β s)

end IndexTheory.Index.S03Pi2Global
#lint- only unusedArguments simpNF checkType synTaut
