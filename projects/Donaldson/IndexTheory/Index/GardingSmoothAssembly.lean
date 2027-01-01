import IndexTheory.Index.GardingAbstract
import IndexTheory.Index.GardingPiece
import IndexTheory.Index.HermitianSectionChartCover
import Mathlib.Tactic.Linter

/-!
# The smooth H4 Gårding estimate, assembled

This restates Pro's draft `GardingSmooth.smooth_garding_of_inputs` (P7f), with the final
arithmetic moved to the abstract lemma `assemble_garding`. The δ functionals are those of the
draft, copied here because the draft module never compiled.
-/
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Analysis.S02aGarding
open IndexTheory.Index
open Bundle Set Filter Function MeasureTheory DifferentialGeometry MetricComplexCotangent
open CovectorChartZeroExtension4 HermitianSectionChartL2 HermitianSectionL2
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open OrderedWordNorm MetricCovectorFrameCoordinates4 SmoothRealCodifferential4 SmoothDPlus4
open H4GraphRefine GardingPiece Spin4 Spin4.VariationWeitzenbock4 MetricComplexTwoForm4
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
universe uM
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- A finite smooth partition of unity subordinate to the spin-frame base sets. -/
theorem exists_spin_partition :
    ∃ (L : Type uM) (_ : Fintype L) (τ : L → C^∞⟮I,M;ℝ⟯) (c : L → M),
      (∀ x, ∑ l, τ l x = 1) ∧ ∀ l, tsupport (τ l : M → ℝ) ⊆ C.baseSet (C.indexAt (c l)) := by
  classical
  obtain ⟨L, hL, τ, c, -, hτ⟩ := HermitianSectionChartCover.exists_finite_chart_partition_of_nhds
    I (fun x => C.baseSet (C.indexAt x))
    (fun x => (C.isOpen_baseSet _).mem_nhds (C.mem_baseSet_at x))
  refine ⟨L, hL, fun l => τ l, c, fun x => ?_, hτ⟩
  have h := τ.sum_eq_one (mem_univ x)
  rwa [finsum_eq_sum_of_fintype] at h

/-- The δ terms of one refined piece `σ k * τ l`. -/
def pieceDelta {J₀ : Type*} (σ : SmoothPartitionOfUnity J₀ I M univ) (a₀ : J₀ → M)
    {L : Type*} (τ : L → C^∞⟮I,M;ℝ⟯) (k : J₀) (l : L) (α : SmoothRealOneForm (I := I) (M := M)) :
    ℝ :=
  ∑ w : Fin 4 → Fin (Module.finrank ℝ R4),
    (eLpNorm (orderedPartial 3 (fun i => w i.castSucc)
      (pushed I (a₀ k) (fun x => (σ k * τ l : C^∞⟮I,M;ℝ⟯) x * delta0 Q α x))) 2 volume).toReal

/-- The δ size: the third chart derivatives of the pullbacks of `(σ k * τ l) δα`. -/
def deltaSize {J₀ : Type*} [Fintype J₀] (σ : SmoothPartitionOfUnity J₀ I M univ) (a₀ : J₀ → M)
    {L : Type*} [Fintype L] (τ : L → C^∞⟮I,M;ℝ⟯) (α : SmoothRealOneForm (I := I) (M := M)) : ℝ :=
  ∑ k, ∑ l, pieceDelta g Q σ a₀ τ k l α

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
theorem pieceDelta_nonneg {J₀ : Type*} (σ : SmoothPartitionOfUnity J₀ I M univ) (a₀ : J₀ → M)
    {L : Type*} (τ : L → C^∞⟮I,M;ℝ⟯) (k : J₀) (l : L) (α : SmoothRealOneForm (I := I) (M := M)) :
    0 ≤ pieceDelta g Q σ a₀ τ k l α :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **P7f.** The smooth H4 Gårding estimate from the frame-change and `C6` inputs. -/
theorem smooth_garding_of_inputs {J₀ : Type*} [Fintype J₀]
    (σ : SmoothPartitionOfUnity J₀ I M univ) (a₀ b₀ : J₀ → M)
    (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
    (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C6 (complexCore C).Fiber (b j)).baseSet)
    {L : Type*} [Fintype L] (τ : L → C^∞⟮I,M;ℝ⟯) (c : L → M) (hτ : ∀ x, ∑ l, τ l x = 1)
    (hτc : ∀ l, tsupport (τ l : M → ℝ) ⊆ C.baseSet (C.indexAt (c l)))
    (h8a : ∀ (c' b' d : M) (χ : C^∞⟮I,M;ℝ⟯) (_hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c').source)
      (hχb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b'))
      (_hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet),
      ∃ D : ℝ, 0 < D ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
        orderedJetNorm 3 (chartZeroVector (spinMetricCover C q hq) c' b' χ hχb α) ≤
          ENNReal.ofReal D * ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3 (F := C4)
            (V := Q.complexCore.Fiber) I g σ a₀ b₀ ha₀ hb₀ (Q.fromRealForm α)‖)
    (h8b : ∀ (c' b' d : M) (χ : C^∞⟮I,M;ℝ⟯) (_hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c').source)
      (hχb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b'))
      (hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
        orderedJetNorm 4 (chartZeroVector Q c' d χ hχd α) ≤
          ENNReal.ofReal K * orderedJetNorm 4 (chartZeroVector (spinMetricCover C q hq) c' b' χ hχb α))
    (hC6 : ∀ (c' d : M) {χ : M → ℝ} (_hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
      (_hχc : tsupport χ ⊆ (chartAt H c').source)
      (_hχd : tsupport χ ⊆ (trivializationAt C6 (complexCore C).Fiber d).baseSet),
      ∃ K : ℝ, 0 < K ∧ ∀ (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) (r : Fin 6),
        (MemWkp 3 2 (fun y => (chartCoordinatesLinear I c' d χ s y r).re) univ ∧
         iteratedWeakSobolevNorm 3 2 (fun y => (chartCoordinatesLinear I c' d χ s y r).re) univ ≤
           ENNReal.ofReal K * ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3
             (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb s‖) ∧
        (MemWkp 3 2 (fun y => (chartCoordinatesLinear I c' d χ s y r).im) univ ∧
         iteratedWeakSobolevNorm 3 2 (fun y => (chartCoordinatesLinear I c' d χ s y r).im) univ ≤
           ENNReal.ofReal K * ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3
             (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb s‖)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      ‖HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g σ a₀ b₀
          ha₀ hb₀ (Q.fromRealForm α)‖ ≤
        K * (‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b
            ha hb (dPlus C g q hm hq α)‖ + deltaSize g Q σ a₀ τ α +
          ‖HermitianSectionH3.smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g σ a₀ b₀
            ha₀ hb₀ (Q.fromRealForm α)‖) := by
  classical
  let A₃ : SmoothRealOneForm (I := I) (M := M) → ℝ := fun α =>
    ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b
      ha hb (dPlus C g q hm hq α)‖
  let B₃ : SmoothRealOneForm (I := I) (M := M) → ℝ := fun α =>
    ‖HermitianSectionH3.smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g σ a₀ b₀
      ha₀ hb₀ (Q.fromRealForm α)‖
  have hA₃ : ∀ α, 0 ≤ A₃ α := fun α => norm_nonneg _
  have hB₃ : ∀ α, 0 ≤ B₃ α := fun α => norm_nonneg _
  -- one constant per refined piece `σ k * τ l`, uniform in the fourth-order word
  have hpiece : ∀ (k : J₀) (l : L), ∃ Kp : ℝ, 0 ≤ Kp ∧ ∀ (α : SmoothRealOneForm (I := I) (M := M))
      (w₀ : Fin 4 → Fin (Module.finrank ℝ R4)),
      (eLpNorm (orderedPartial 4 w₀ (chartZeroVector Q (a₀ k) (b₀ k) (σ k * τ l)
        (tsupport_mul_subset_left.trans (hb₀ k)) α)) 2 volume).toReal ≤
        Kp * (A₃ α + pieceDelta g Q σ a₀ τ k l α + B₃ α) := by
    intro k l
    have hpc : tsupport ((σ k * τ l : C^∞⟮I,M;ℝ⟯) : M → ℝ) ⊆ (chartAt H (a₀ k)).source :=
      tsupport_mul_subset_left.trans (ha₀ k)
    have hpb : tsupport ((σ k * τ l : C^∞⟮I,M;ℝ⟯) : M → ℝ) ⊆ C.baseSet (C.indexAt (c l)) :=
      tsupport_mul_subset_right.trans (hτc l)
    obtain ⟨KC, hKC, hKCb⟩ := exists_C6_word_bound C (a₀ k) (c l) (σ k * τ l) hpc hpb
      (fun s => ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber) I g
        ρ a b ha hb s‖)
      (hC6 (a₀ k) (c l) (σ k * τ l).contMDiff hpc hpb) (fun s => norm_nonneg _)
    exact exists_piece_bound C g q hm hq Q (a₀ k) (b₀ k) (c l) (σ k * τ l) hpc
      (tsupport_mul_subset_left.trans (hb₀ k)) hpb A₃ B₃ hA₃ hB₃ (h8a (a₀ k) (c l) (b₀ k))
      (h8b (a₀ k) (c l) (b₀ k) (σ k * τ l) hpc hpb (tsupport_mul_subset_left.trans (hb₀ k)))
      ⟨KC, hKC, fun α u => hKCb (dPlus C g q hm hq α) u⟩
  exact assemble_garding (P := J₀ × (Fin (Module.finrank ℝ R4) × (Fin (Module.finrank ℝ R4) ×
      (Fin (Module.finrank ℝ R4) × Fin (Module.finrank ℝ R4))))) Prod.fst
    (fun α => ‖HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g σ a₀
      b₀ ha₀ hb₀ (Q.fromRealForm α)‖) A₃ B₃
    (fun ji l α => (eLpNorm (orderedPartial 4 ![ji.2.1, ji.2.2.1, ji.2.2.2.1, ji.2.2.2.2]
      (chartZeroVector Q (a₀ ji.1) (b₀ ji.1) (σ ji.1 * τ l)
        (tsupport_mul_subset_left.trans (hb₀ ji.1)) α)) 2 volume).toReal)
    (fun k l α => pieceDelta g Q σ a₀ τ k l α) hA₃ hB₃
    (fun k l α => pieceDelta_nonneg g Q σ a₀ τ k l α)
    (smoothH4_le_refined Q σ a₀ b₀ ha₀ hb₀ τ hτ)
    (fun ji l => (hpiece ji.1 l).imp fun _ h => ⟨h.1, fun α => h.2 α _⟩)

end IndexTheory.Analysis.S02aGarding
