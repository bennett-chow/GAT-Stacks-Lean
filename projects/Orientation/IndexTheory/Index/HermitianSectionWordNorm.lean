import IndexTheory.Index.OrderedWordNorm
import IndexTheory.Index.HermitianSectionH4
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.HermitianSectionWordNorm
open Bundle Filter Function MeasureTheory Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)


open OrderedWordNorm
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private theorem eLpNorm_le_of_norm_bound {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] {μ : Measure X} {f : X → Y} (hf : MemLp f 2 μ)
    {N : ℝ} (h : ‖hf.toLp f‖ ≤ N) : eLpNorm f 2 μ ≤ ENNReal.ofReal N := by
  rw [← Lp.enorm_toLp hf, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

private theorem le_four_cases {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (h2 : P 2) (h3 : P 3) (h4 : P 4) (k : ℕ) (hk : k ≤ 4) : P k := by
  interval_cases k <;> assumption

omit [SecondCountableTopology F] in
/-- Every ordered word through four of an ORIGINAL defining cutoff is bounded
by the literal H4 graph norm. This uses only the existing graph projections. -/
theorem defining_word_eLpNorm_le_H4
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (k : ℕ) (hk : k ≤ 4) (α : Fin k → Fin (Module.finrank ℝ E)) :
    eLpNorm (orderedPartial k α
      (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s))) 2 volume ≤
      ENNReal.ofReal ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V)
        I g ρ a b ha hb s‖ := by
  have hf := chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I _ s)
  have hc := chartCoordinates_hasCompactSupport I (a j) (b j) (ha j) (toSection I _ s)
  have h3 := WithLp.norm_fst_le _ (HermitianSectionH4.graphMap (F := F) (V := V) I g ρ a b ha hb s)
  have h2 := (WithLp.norm_fst_le _ (HermitianSectionH3.graphMap (F := F) (V := V) I g ρ a b ha hb s)).trans h3
  have h1 := (WithLp.norm_fst_le _ (HermitianSectionH2.graphMap (F := F) (V := V) I g ρ a b ha hb s)).trans h2
  have hall : ∀ k : ℕ, k ≤ 4 → ∀ α : Fin k → Fin (Module.finrank ℝ E),
      eLpNorm (orderedPartial k α
        (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s))) 2 volume ≤
        ENNReal.ofReal ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V)
          I g ρ a b ha hb s‖ := by
    apply le_four_cases
    · intro α
      apply eLpNorm_le_of_norm_bound (memLp_orderedPartial _ α hf hc)
      change ‖(HermitianSectionH1.graphMap I g ρ a b ha hb s).snd (j, none)‖ ≤ _
      exact (PiLp.norm_apply_le _ _).trans ((WithLp.norm_snd_le _ _).trans h1)
    · intro α
      apply eLpNorm_le_of_norm_bound (memLp_orderedPartial _ α hf hc)
      change ‖(HermitianSectionH1.graphMap I g ρ a b ha hb s).snd (j, some (α 0))‖ ≤ _
      exact (PiLp.norm_apply_le _ _).trans ((WithLp.norm_snd_le _ _).trans h1)
    · intro α
      apply eLpNorm_le_of_norm_bound (memLp_orderedPartial _ α hf hc)
      change ‖(HermitianSectionH2.graphMap I g ρ a b ha hb s).snd (j, α 0, α 1)‖ ≤ _
      exact (PiLp.norm_apply_le _ _).trans ((WithLp.norm_snd_le _ _).trans h2)
    · intro α
      apply eLpNorm_le_of_norm_bound (memLp_orderedPartial _ α hf hc)
      change ‖(HermitianSectionH3.graphMap I g ρ a b ha hb s).snd (j, α 0, α 1, α 2)‖ ≤ _
      exact (PiLp.norm_apply_le _ _).trans ((WithLp.norm_snd_le _ _).trans h3)
    · intro α
      apply eLpNorm_le_of_norm_bound (memLp_orderedPartial _ α hf hc)
      change ‖(HermitianSectionH4.graphMap I g ρ a b ha hb s).snd (j, α 0, α 1, α 2, α 3)‖ ≤
        ‖HermitianSectionH4.graphMap I g ρ a b ha hb s‖
      exact (PiLp.norm_apply_le _ _).trans (WithLp.norm_snd_le _ _)
  exact hall k hk α


private theorem finite_word_count (d : ℕ) (N : ℝ≥0∞) :
    (∑ k ∈ Finset.range 5, ∑ _α : Fin k → Fin d, N) =
      ENNReal.ofReal (∑ k ∈ Finset.range 5, (Fintype.card (Fin k → Fin d) : ℝ)) * N := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Nat.cast_nonneg _)]
  simp

private theorem multiply_estimate (A C : ℝ) (N u : ℝ≥0∞) (hA : 0 ≤ A)
    (hu : u ≤ ENNReal.ofReal C * N) :
    ENNReal.ofReal A * u ≤ ENNReal.ofReal (A * C) * N := by
  rw [ENNReal.ofReal_mul hA, mul_assoc]
  exact mul_le_mul_right hu _

omit [SecondCountableTopology F] in
/-- The complete finite word sum through order four of each original defining
cutoff has an explicit dimension-only bound by the original H4 graph norm. -/
theorem defining_orderedJetNorm_le_H4
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (j : J) :
    orderedJetNorm 4 (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)) ≤
      ENNReal.ofReal (∑ k ∈ Finset.range 5, (Fintype.card (Fin k → Fin (Module.finrank ℝ E)) : ℝ)) *
      ENNReal.ofReal ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb s‖ := by
  calc
    _ ≤ ∑ k ∈ Finset.range 5, ∑ _α : Fin k → Fin (Module.finrank ℝ E),
        ENNReal.ofReal ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb s‖ := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro α _
      exact defining_word_eLpNorm_le_H4 I g ρ a b ha hb s j k (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk)) α
    _ = _ := finite_word_count _ _

omit [SecondCountableTopology F] in
/-- An actual real projection of each original defining cutoff has scalar W4,2
norm controlled by the SAME original H4 norm. Its explicit constant is fixed
before the original section, with no elliptic or arbitrary-cutoff assumption. -/
theorem defining_scalar_weakSobolev_le_H4 (L : F →L[ℝ] ℝ)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (j : J) :
    let f := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)
    MemWkp 4 2 (fun x => L (f x)) univ ∧
    iteratedWeakSobolevNorm 4 2 (fun x => L (f x)) univ ≤
      ENNReal.ofReal (‖L‖ * ∑ k ∈ Finset.range 5,
        (Fintype.card (Fin k → Fin (Module.finrank ℝ E)) : ℝ)) *
      ENNReal.ofReal ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb s‖ := by
  have hw := weakSobolev_comp_le L 4
    (chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I _ s))
    (chartCoordinates_hasCompactSupport I (a j) (b j) (ha j) (toSection I _ s))
  refine ⟨hw.1, hw.2.trans ?_⟩
  exact multiply_estimate _ _ _ _ (norm_nonneg L)
    (defining_orderedJetNorm_le_H4 I g ρ a b ha hb s j)

end IndexTheory.Index.HermitianSectionWordNorm
#lint- only unusedArguments simpNF synTaut
