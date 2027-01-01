import IndexTheory.Index.SpinorH1Extension4

/-!
Conditional reverse-domain completion on the ORIGINAL H1 and L2 carriers.
The uniform smooth Peetre LOWER estimate and actual smooth graph approximation
remain explicit hypotheses. No first-order commutator, weak regularity theorem,
or replacement graph-completion carrier is assumed to have been constructed.
-/
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option maxHeartbeats 3000000

noncomputable section
namespace IndexTheory.Index.Spin4.WeakGraphCompletion4
open Filter Topology

/-- Graph convergence plus a uniform lower estimate makes the original smooth
images Cauchy in the given complete domain. No weak compactness is used. -/
theorem exists_lift_of_smooth_graph_approximation
    {𝕜 S E L W : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup S] [Module 𝕜 S]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (e : S →ₗ[𝕜] E) (J : E →L[𝕜] L) (D : E →L[𝕜] W)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ s, ‖e s‖ ≤ C * (‖D (e s)‖ + ‖J (e s)‖))
    (s : ℕ → S) (u : L) (f : W)
    (hu : Tendsto (fun n => J (e (s n))) atTop (𝓝 u))
    (hf : Tendsto (fun n => D (e (s n))) atTop (𝓝 f)) :
    ∃ v : E, J v = u ∧ D v = f := by
  have hc : CauchySeq (fun n => e (s n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε / (2 * (C + 1)) := div_pos hε (by positivity)
    obtain ⟨Nu, hNu⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq _ hδ
    obtain ⟨Nf, hNf⟩ := Metric.cauchySeq_iff.mp hf.cauchySeq _ hδ
    refine ⟨max Nu Nf, fun m hm n hn => ?_⟩
    have hu' := hNu m (le_trans (le_max_left _ _) hm) n
      (le_trans (le_max_left _ _) hn)
    have hf' := hNf m (le_trans (le_max_right _ _) hm) n
      (le_trans (le_max_right _ _) hn)
    have hb := hbound (s m - s n)
    simp only [map_sub, ← dist_eq_norm] at hb
    have hsum : dist (D (e (s m))) (D (e (s n))) +
        dist (J (e (s m))) (J (e (s n))) < ε / (C + 1) := by
      calc
        _ < ε / (2 * (C + 1)) + ε / (2 * (C + 1)) := add_lt_add hf' hu'
        _ = ε / (C + 1) := by field_simp; ring
    have hmul := (mul_lt_mul_of_pos_left hsum (by positivity : 0 < C + 1))
    have hcancel : (C + 1) * (ε / (C + 1)) = ε :=
      mul_div_cancel₀ ε (by positivity)
    rw [hcancel] at hmul
    have hnonneg := add_nonneg (dist_nonneg (x := D (e (s m))) (y := D (e (s n))))
      (dist_nonneg (x := J (e (s m))) (y := J (e (s n))))
    nlinarith
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨v, tendsto_nhds_unique (J.continuous.tendsto v |>.comp hv) hu,
    tendsto_nhds_unique (D.continuous.tendsto v |>.comp hv) hf⟩

open Bundle IndexTheory.Index IndexTheory.Index.Spin4 DifferentialGeometry
open IndexTheory.Index.HermitianSectionH1
open IndexTheory.Index.Spin4.WeakDirac4
open scoped Manifold ContDiff

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} (C : SpinCCocycle4 I M ι)
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Actual positive original H1 lift from a smooth graph approximation and
one uniform smooth Peetre lower estimate. Uniqueness uses the proved faithful
original L2 inclusion, not a replacement of H1 by a graph completion. -/
theorem exists_unique_positiveH1_lift
    (D : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      NegativeL2Space C g)
    (hD : ∀ s : PositiveSmoothL2 C g, D (smoothEmbeddingH1 I g ρ a b ha hb s) =
      negativeSmoothEmbedding C g (positiveTestOperator A g q hq R s))
    (K : ℝ) (hK : 0 ≤ K)
    (hlower : ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤
        K * (‖positiveTestOperator A g q hq R s‖ + ‖s‖))
    (s : ℕ → PositiveSmoothL2 C g) (u : PositiveL2Space C g) (f : NegativeL2Space C g)
    (hu : Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop (𝓝 u))
    (hf : Tendsto (fun n => negativeSmoothEmbedding C g
      (positiveTestOperator A g q hq R (s n))) atTop (𝓝 f)) :
    ∃! v : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      inclusion I g ρ a b ha hb v = u ∧ D v = f := by
  have hbnd (t : PositiveSmoothL2 C g) :
      ‖smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb t‖ ≤
      K * (‖D (smoothEmbeddingH1 I g ρ a b ha hb t)‖ +
        ‖inclusion I g ρ a b ha hb (smoothEmbeddingH1 I g ρ a b ha hb t)‖) := by
    rw [hD, inclusion_smoothEmbedding]
    simpa only [LinearIsometry.norm_map] using hlower t
  have hu' : Tendsto (fun n => inclusion I g ρ a b ha hb
      (smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)))
      atTop (𝓝 u) := by
    simpa only [inclusion_smoothEmbedding, positiveSmoothEmbedding] using hu
  have hf' : Tendsto (fun n => D (smoothEmbeddingH1 I g ρ a b ha hb (s n)))
      atTop (𝓝 f) := by simpa only [hD] using hf
  obtain ⟨v, hv⟩ := exists_lift_of_smooth_graph_approximation (𝕜 := ℂ)
    (smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    D K hK hbnd s u f hu' hf'
  refine ⟨v, hv, fun w hw => ?_⟩
  exact inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha hb (hw.1.trans hv.1.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Actual negative original H1 lift from a smooth graph approximation and
one uniform smooth Peetre lower estimate. Uniqueness uses the proved faithful
original L2 inclusion, not a replacement of H1 by a graph completion. -/
theorem exists_unique_negativeH1_lift
    (D : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      PositiveL2Space C g)
    (hD : ∀ s : NegativeSmoothL2 C g, D (smoothEmbeddingH1 I g ρ a b ha hb s) =
      positiveSmoothEmbedding C g (negativeTestOperator A g q hq R s))
    (K : ℝ) (hK : 0 ≤ K)
    (hlower : ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤
        K * (‖negativeTestOperator A g q hq R s‖ + ‖s‖))
    (s : ℕ → NegativeSmoothL2 C g) (u : NegativeL2Space C g) (f : PositiveL2Space C g)
    (hu : Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 u))
    (hf : Tendsto (fun n => positiveSmoothEmbedding C g
      (negativeTestOperator A g q hq R (s n))) atTop (𝓝 f)) :
    ∃! v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      inclusion I g ρ a b ha hb v = u ∧ D v = f := by
  have hbnd (t : NegativeSmoothL2 C g) :
      ‖smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb t‖ ≤
      K * (‖D (smoothEmbeddingH1 I g ρ a b ha hb t)‖ +
        ‖inclusion I g ρ a b ha hb (smoothEmbeddingH1 I g ρ a b ha hb t)‖) := by
    rw [hD, inclusion_smoothEmbedding]
    simpa only [LinearIsometry.norm_map] using hlower t
  have hu' : Tendsto (fun n => inclusion I g ρ a b ha hb
      (smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)))
      atTop (𝓝 u) := by
    simpa only [inclusion_smoothEmbedding, negativeSmoothEmbedding] using hu
  have hf' : Tendsto (fun n => D (smoothEmbeddingH1 I g ρ a b ha hb (s n)))
      atTop (𝓝 f) := by simpa only [hD] using hf
  obtain ⟨v, hv⟩ := exists_lift_of_smooth_graph_approximation (𝕜 := ℂ)
    (smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    D K hK hbnd s u f hu' hf'
  refine ⟨v, hv, fun w hw => ?_⟩
  exact inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g ρ a b ha hb (hw.1.trans hv.1.symm)

end IndexTheory.Index.Spin4.WeakGraphCompletion4
