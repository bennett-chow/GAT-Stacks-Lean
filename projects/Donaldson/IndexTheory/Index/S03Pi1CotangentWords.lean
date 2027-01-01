import IndexTheory.Index.CrossFrameJets
import IndexTheory.Index.CovectorFiniteH1Relocalization4
import IndexTheory.Index.MetricCotangentH1Real
import IndexTheory.Index.FiniteWordEmbeddings
import Mathlib.Tactic.Linter

/-!
# S03 products: cotangent words through order one for real 1-forms (Π1)

Cotangent relocalization at order one in Codex's word form, for real 1-forms, bounded by the
literal `‖β‖_{H1}` (`MetricCotangentH1Real.realSmoothH1`):

* `defining_orderedJetNorm_le_H1`: the defining chart words through order one are bounded by
  the `H1` graph norm;
* `exists_realForm_words_le_H1`: for any auxiliary chart cutoff `χ`, one constant `K` with
  `WordL2Bound 1 (chartCoordinatesLinear I c d χ (Q.fromRealForm β)) (K ‖β‖_{H1})`;
* `realSmoothH1_norm_nonneg`: `0 ≤ ‖β‖_{H1}`, stated here so that the heavy Π1 globalization
  (`S03Pi1Global`) does not have to synthesize it.

Route: defining words `≤` `H1` graph norm → scalar weak `W^{1,2}` of the real chart components
(`weakSobolev_comp_le`) → `CovectorFiniteH1Relocalization4.exists_cutoff_bound_of_finite_local_bounds`
(with `S = T = Q`) → `CrossFrameJets.complex_jets_le_of_real_components` at `k = 1`. Options are
copied from `CrossFrameJets` (no `respectTransparency` override).

Transplanted from the pi-products scout probes `scoutpi-16b` and `scoutpi-34`.
-/

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
open Bundle Set MeasureTheory
open IndexTheory.Index MetricComplexCotangent HermitianSectionChartL2 OrderedWordNorm
  FiniteWordEmbeddings CovectorChartZeroExtension4
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff ENNReal

namespace IndexTheory.Index.S03Pi1CotangentWords

local notation "R4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} [I.Boundaryless] [T2Space M] [CompactSpace M]
  {κ : Type*} (Q : MetricCoframeCover g κ)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem eLpNorm_le_of_norm_bound {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] {μ : Measure X} {f : X → Y} (hf : MemLp f 2 μ)
    {N : ℝ} (h : ‖hf.toLp f‖ ≤ N) : eLpNorm f 2 μ ≤ ENNReal.ofReal N := by
  rw [← Lp.enorm_toLp hf, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

private theorem word_le_jet {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin d) → F) (k : ℕ) (hk : k ≤ 1) (α : Fin k → Fin d) :
    eLpNorm (orderedPartial k α f) 2 volume ≤ orderedJetNorm 1 f := by
  classical
  calc
    _ ≤ ∑ β : Fin k → Fin d, eLpNorm (orderedPartial k β f) 2 volume :=
      Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ α)
    _ ≤ ∑ j ∈ Finset.range 2, ∑ β : Fin j → Fin d,
        eLpNorm (orderedPartial j β f) 2 volume :=
      Finset.single_le_sum (f := fun j => ∑ β : Fin j → Fin d,
        eLpNorm (orderedPartial j β f) 2 volume)
        (fun _ _ => bot_le) (show k ∈ Finset.range 2 from by simp; omega)

section Defining
variable {J₀ : Type*} [Fintype J₀] (σ : SmoothPartitionOfUnity J₀ I M univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)

/-- Defining words through order one are bounded by the H1 graph norm. -/
theorem defining_orderedJetNorm_le_H1 (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber)
    (j : J₀) :
    orderedJetNorm 1 (chartCoordinatesLinear I (a₀ j) (b₀ j) (σ j) s) ≤
      ENNReal.ofReal (∑ k ∈ Finset.range 2,
        (Fintype.card (Fin k → Fin (Module.finrank ℝ R4)) : ℝ)) *
      ENNReal.ofReal ‖HermitianSectionH1.smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber)
        I g σ a₀ b₀ ha₀ hb₀ s‖ := by
  have hf := chartCoordinates_contDiff I (a₀ j) (b₀ j) (σ j).contMDiff (ha₀ j) (hb₀ j) s
  have hc := chartCoordinates_hasCompactSupport I (a₀ j) (b₀ j) (ha₀ j) s
  have hword : ∀ k ∈ Finset.range 2, ∀ α : Fin k → Fin (Module.finrank ℝ R4),
      eLpNorm (orderedPartial k α (chartCoordinatesLinear I (a₀ j) (b₀ j) (σ j) s)) 2 volume ≤
        ENNReal.ofReal ‖HermitianSectionH1.smoothEmbeddingH1 (F := C4)
          (V := Q.complexCore.Fiber) I g σ a₀ b₀ ha₀ hb₀ s‖ := by
    intro k hk α
    have hk1 : k ≤ 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    interval_cases k
    · apply eLpNorm_le_of_norm_bound (memLp_orderedPartial _ α hf hc)
      change ‖(HermitianSectionH1.graphMap (F := C4) (V := Q.complexCore.Fiber)
        I g σ a₀ b₀ ha₀ hb₀ s).snd (j, none)‖ ≤ _
      exact (PiLp.norm_apply_le _ _).trans (WithLp.norm_snd_le _ _)
    · apply eLpNorm_le_of_norm_bound (memLp_orderedPartial _ α hf hc)
      change ‖(HermitianSectionH1.graphMap (F := C4) (V := Q.complexCore.Fiber)
        I g σ a₀ b₀ ha₀ hb₀ s).snd (j, some (α 0))‖ ≤ _
      exact (PiLp.norm_apply_le _ _).trans (WithLp.norm_snd_le _ _)
  calc orderedJetNorm 1 (chartCoordinatesLinear I (a₀ j) (b₀ j) (σ j) s)
      ≤ ∑ k ∈ Finset.range 2, ∑ _α : Fin k → Fin (Module.finrank ℝ R4),
          ENNReal.ofReal ‖HermitianSectionH1.smoothEmbeddingH1 (F := C4)
            (V := Q.complexCore.Fiber) I g σ a₀ b₀ ha₀ hb₀ s‖ :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun α _ => hword k hk α
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
        congr 1
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Nat.cast_nonneg _)]
        simp

/-- **Cotangent words through order one, for real 1-forms, bounded by `‖β‖_{H1}`.** -/
theorem exists_realForm_words_le_H1 (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M),
      WordL2Bound 1 (chartCoordinatesLinear I c d χ (Q.fromRealForm β))
        (K * ‖MetricCotangentH1Real.realSmoothH1 Q σ a₀ b₀ ha₀ hb₀ β‖) := by
  classical
  let L (q : Fin 4) : C4 →L[ℝ] ℝ := Complex.reCLM.comp ((EuclideanSpace.proj q).restrictScalars ℝ)
  let W : ℝ := ∑ k ∈ Finset.range 2, (Fintype.card (Fin k → Fin (Module.finrank ℝ R4)) : ℝ)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let N : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M) → ℝ :=
    fun β => ‖MetricCotangentH1Real.realSmoothH1 Q σ a₀ b₀ ha₀ hb₀ β‖
  have hlocal : ∀ (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M))
      (j : J₀) (r : Fin 4),
      iteratedWeakSobolevNorm 1 2 (fun y => chartZeroVector Q (a₀ j) (b₀ j) (σ j) (hb₀ j) β y r)
        univ ≤ ENNReal.ofReal (‖L r‖ * W) * ENNReal.ofReal (N β) := by
    intro β j r
    have hre : (fun y => chartZeroVector Q (a₀ j) (b₀ j) (σ j) (hb₀ j) β y r) =
        fun y => L r (chartCoordinatesLinear I (a₀ j) (b₀ j) (σ j) (Q.fromRealForm β) y) :=
      funext fun y => (congrArg (fun v : R4 => v r)
        (CovectorOriginalChartJets4.chart_real_part Q (a₀ j) (b₀ j) (σ j) (hb₀ j) β y)).symm
    rw [hre]
    have hw := (weakSobolev_comp_le (L r) 1
      (chartCoordinates_contDiff I (a₀ j) (b₀ j) (σ j).contMDiff (ha₀ j) (hb₀ j)
        (Q.fromRealForm β))
      (chartCoordinates_hasCompactSupport I (a₀ j) (b₀ j) (ha₀ j) (Q.fromRealForm β))).2
    refine hw.trans ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]
    gcongr
    exact defining_orderedJetNorm_le_H1 Q σ a₀ b₀ ha₀ hb₀ _ j
  obtain ⟨D, hD, hbd⟩ := CovectorFiniteH1Relocalization4.exists_cutoff_bound_of_finite_local_bounds
    Q Q σ a₀ b₀ ha₀ hb₀ N (fun _ r => ‖L r‖ * W)
    (fun _ r => mul_nonneg (norm_nonneg _) hW) hlocal c d χ hχc hχd
  refine ⟨4 * D, by positivity, ?_⟩
  intro β r hr α
  have hN (β' : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) (q : Fin 4) :
      iteratedWeakSobolevNorm 1 2
        (fun y => (chartCoordinatesLinear I c d χ (Q.fromRealForm β') y q).re) univ ≤
        ENNReal.ofReal D * ENNReal.ofReal (N β') := by
    have hre : (fun y => (chartCoordinatesLinear I c d χ (Q.fromRealForm β') y q).re) =
        fun y => chartZeroVector Q c d χ hχd β' y q :=
      funext fun y => congrArg (fun v : R4 => v q)
        (CovectorOriginalChartJets4.chart_real_part Q c d χ hχd β' y)
    rw [hre]
    exact (hbd β' q).2
  have hjet := CrossFrameJets.complex_jets_le_of_real_components Q 1 c d χ hχc hχd
    (fun β' => ENNReal.ofReal (N β')) D hN β
  have hword := (word_le_jet _ r hr α).trans hjet
  rw [← ENNReal.ofReal_mul (by positivity)] at hword
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hword
  rw [ENNReal.toReal_ofReal (by positivity)] at this
  exact this

end Defining

/-- `0 ≤ ‖β‖_{H1}` for the real-form `H1` embedding, proved in this light module for use in the
heavy Π1 globalization. -/
theorem realSmoothH1_norm_nonneg
    {J₀ : Type*} [Fintype J₀] (σ : SmoothPartitionOfUnity J₀ I M univ) (a₀ b₀ : J₀ → M)
    (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
    (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    0 ≤ ‖MetricCotangentH1Real.realSmoothH1 Q σ a₀ b₀ ha₀ hb₀ β‖ := norm_nonneg _

end IndexTheory.Index.S03Pi1CotangentWords
#lint- only unusedArguments simpNF checkType synTaut
