import IndexTheory.Index.GardingSmoothAssembly
import IndexTheory.Index.DeltaPieceH4
import IndexTheory.Index.S02aDeltaVanish
import IndexTheory.Index.S02aSmoothInput
import IndexTheory.Index.C6RelocalizationH3
import IndexTheory.Index.CrossFrameJets
import Mathlib.Tactic.Linter

/-!
# S02a, smooth form: `SmoothH4GardingInput` at every literal geometry

`smoothH4GardingInput` proves Pro's interface `S02aSmoothInput.SmoothH4GardingInput` at every
literal geometry: there are an error functional `Δ` and a constant `K` with

  ‖α‖_{H4} ≤ K (‖d⁺α‖_{H3} + Δ α + ‖α‖_{H3})

for every smooth real one-form `α`, and `Δ γₙ → 0` along every sequence of smooth forms that is
Cauchy in H4 and whose codifferential tends to zero in L².

The proof follows Pro's draft P7g (`S02aSmoothProof.smoothH4GardingInput_of_crossFrame`), with the
estimate from `GardingSmoothAssembly.smooth_garding_of_inputs` and the three cross-frame jet bounds
discharged by `CrossFrameJets`.
-/
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Analysis.S02aGarding
open IndexTheory.Index
open Bundle Set Filter Topology Function MeasureTheory DifferentialGeometry MetricComplexCotangent
open CovectorChartZeroExtension4 HermitianSectionChartL2 HermitianSectionL2
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open OrderedWordNorm MetricCovectorFrameCoordinates4 SmoothRealCodifferential4 SmoothDPlus4
open DeltaPieceH4 DeltaPieces S02aDeltaVanish S02aSmoothInput
open Spin4 Spin4.VariationWeitzenbock4 MetricComplexTwoForm4
open scoped Manifold ContDiff ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
universe uM
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M] in
/-- The real embedding of forms is additive under subtraction. -/
theorem fromRealForm_sub (α β : SmoothRealOneForm (I := I) (M := M)) :
    Q.fromRealForm (α - β) = Q.fromRealForm α - Q.fromRealForm β := by
  rw [sub_eq_add_neg, Q.fromRealForm_add, ← neg_one_smul ℝ β, Q.fromRealForm_real_smul,
    neg_one_smul, sub_eq_add_neg]

omit [SigmaCompactSpace M] in
include hm in
/-- The δ term of one refined piece vanishes along H4-Cauchy sequences with `δ → 0`. Stated for an
abstract H4 map `E`, so that no Sobolev norm term is destructured in context. -/
theorem tendsto_piece_zero {X : Type*} [SeminormedAddCommGroup X]
    (E : SmoothRealOneForm (I := I) (M := M) → X) (hE : ∀ α β, E (α - β) = E α - E β)
    (c d b' : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hρc : tsupport (ρ : M → ℝ) ⊆ (chartAt H c).source)
    (hρd : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (hρb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b'))
    (h8c : ∀ (χ : C^∞⟮I,M;ℝ⟯) (_hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
      (hχb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b'))
      (_hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet),
      ∃ D : ℝ, 0 < D ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
        orderedJetNorm 4 (chartZeroVector (spinMetricCover C q hq) c b' χ hχb α) ≤
          ENNReal.ofReal D * ENNReal.ofReal ‖E α‖)
    (u : Fin 3 → Fin (Module.finrank ℝ R4))
    (γ : ℕ → SmoothRealOneForm (I := I) (M := M)) (hC : CauchySeq (fun n => E (γ n)))
    (h0 : Tendsto (fun n => smoothDeltaL2 Q (γ n)) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (orderedPartial 3 u (pushedDelta Q c ρ (γ n))) 2 volume).toReal)
      atTop (𝓝 0) := by
  have hB := exists_pieceTerm_H4_bound C g q hm hq Q c d b' ρ hρc hρd hρb (fun α => ‖E α‖)
    (fun α => norm_nonneg _) h8c u
  exact tendsto_pieceTerm_zero Q c ρ hρc u E hE hB.choose hB.choose_spec.2 γ hC h0

omit [SigmaCompactSpace M] in
include hm in
/-- The δ size vanishes along H4-Cauchy sequences with `δ → 0`, for an abstract H4 map `E`. -/
theorem tendsto_deltaSize_zero {X : Type*} [SeminormedAddCommGroup X]
    (E : SmoothRealOneForm (I := I) (M := M) → X) (hE : ∀ α β, E (α - β) = E α - E β)
    {J₀ : Type*} [Fintype J₀] (σ : SmoothPartitionOfUnity J₀ I M univ) (a₀ b₀ : J₀ → M)
    (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
    (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
    {L : Type*} [Fintype L] (τ : L → C^∞⟮I,M;ℝ⟯) (c : L → M)
    (hτc : ∀ l, tsupport (τ l : M → ℝ) ⊆ C.baseSet (C.indexAt (c l)))
    (h8c : ∀ (c' b' d : M) (χ : C^∞⟮I,M;ℝ⟯) (_hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c').source)
      (hχb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b'))
      (_hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet),
      ∃ D : ℝ, 0 < D ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
        orderedJetNorm 4 (chartZeroVector (spinMetricCover C q hq) c' b' χ hχb α) ≤
          ENNReal.ofReal D * ENNReal.ofReal ‖E α‖)
    (γ : ℕ → SmoothRealOneForm (I := I) (M := M)) (hC : CauchySeq (fun n => E (γ n)))
    (h0 : Tendsto (fun n => smoothDeltaL2 Q (γ n)) atTop (𝓝 0)) :
    Tendsto (fun n => deltaSize g Q σ a₀ τ (γ n)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.univ : Finset J₀) fun k _ =>
    tendsto_finsetSum (Finset.univ : Finset L) fun l _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin 4 → Fin (Module.finrank ℝ R4))) fun w _ =>
        tendsto_piece_zero C g q hm hq Q E hE (a₀ k) (b₀ k) (c l) (σ k * τ l)
          (tsupport_mul_subset_left.trans (ha₀ k)) (tsupport_mul_subset_left.trans (hb₀ k))
          (tsupport_mul_subset_right.trans (hτc l)) (h8c (a₀ k) (c l) (b₀ k))
          (fun i => w i.castSucc) γ hC h0
  rw [Finset.sum_const_zero, Finset.sum_const_zero, Finset.sum_const_zero] at h
  exact h

/-- **S02a, smooth form.** The smooth H4 Gårding estimate with an error vanishing on
H4-Cauchy sequences with `δ → 0`, at one literal geometry. -/
theorem smoothH4GardingInput {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    {J₀ : Type*} [Fintype J₀] (σ : SmoothPartitionOfUnity J₀ I M univ) (a₀ b₀ : J₀ → M)
    (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
    (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet) :
    SmoothH4GardingInput C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ := by
  classical
  obtain ⟨L, hL, τ, c, hτ, hτc⟩ := exists_spin_partition (I := I) C
  obtain ⟨K, -, hbound⟩ := smooth_garding_of_inputs C g q hm hq Q σ a₀ b₀ ha₀ hb₀ ρ a b ha hb
    τ c hτ hτc
    (fun c' b' d χ hχc hχb hχd =>
      CrossFrameJets.exists_spin_chart_jets_le_H3 C q hq Q σ a₀ b₀ ha₀ hb₀ c' b' d χ hχc hχb hχd)
    (fun c' b' d χ hχc hχb hχd =>
      CrossFrameJets.exists_frame_chart_jets_le_spin C q hq Q c' b' d χ hχc hχb hχd)
    (fun c' d _ hχ hχc hχd => C6RelocalizationH3.exists_actual_cutoff_H3_bound_C6 C g ρ a b ha hb
      c' d hχ hχc hχd)
  refine ⟨deltaSize g Q σ a₀ τ, K, hbound, fun γ hC h0 => ?_⟩
  exact tendsto_deltaSize_zero C g q hm hq Q
    (fun α => HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g σ a₀
      b₀ ha₀ hb₀ (Q.fromRealForm α))
    (fun α β => by simp only [fromRealForm_sub g Q α β, map_sub])
    σ a₀ b₀ ha₀ hb₀ τ c hτc
    (fun c' b' d χ hχc hχb hχd =>
      CrossFrameJets.exists_spin_chart_jets_le_H4 C q hq Q σ a₀ b₀ ha₀ hb₀ c' b' d χ hχc hχb hχd)
    γ hC h0

end IndexTheory.Analysis.S02aGarding
