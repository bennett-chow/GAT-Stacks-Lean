import IndexTheory.Index.SpinorConnectionH1Equivalence4
import IndexTheory.Index.HermitianSectionChartTestReconstruction
import Mathlib.Tactic.Linter

/-! Uniform reconstruction of the original smooth H1 norm from one supported
chart and its ordinary Euclidean L2 first jets. The fixed partition defining H1
and the independent reconstruction chart remain explicit. No H2 realization
or nonsmooth weak-derivative statement is asserted. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.SupportedH1Reconstruction4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2 WeakDirac4
open ConnectionH1Comparison4 ConnectionH1ReverseComparison4
open HermitianScalarMultiplier LocalizedReconstruction ChartTestReconstruction
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- A single constant controls every original smooth positive section fixed
by the chosen cutoff; the H1 carrier is the original partition-defined one. -/
theorem exists_positive_oldH1_le_chart_of_fixed :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s = s →
      ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤
        B * (‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single k 1)
              (toSection I (riemannianVolumeMeasure I M g) s)‖) := by
  obtain ⟨B,hB,hglobal⟩ := exists_positive_H1_le_energy A g q R ρ a b ha hb
  obtain ⟨L,hL,hvalue⟩ := exists_smoothMultiplier_norm_le_chart
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd
  obtain ⟨E,hE,henergy⟩ := exists_positive_cutoff_energy_le_chart A g q R c d χ hc hd
  refine ⟨B * (L + E), mul_nonneg hB (add_nonneg hL.le hE), ?_⟩
  intro s hs
  have hs₀ : (χ • toSection I (riemannianVolumeMeasure I M g) s :
      ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) =
        toSection I (riemannianVolumeMeasure I M g) s := by
    exact congrArg (toSection I (riemannianVolumeMeasure I M g)) hs
  have hv := hvalue s
  rw [hs] at hv
  have he := henergy s
  rw [hs₀] at he
  have hsum : 0 ≤ ∑ k : Fin (Module.finrank ℝ E4),
      ‖derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single k 1)
        (toSection I (riemannianVolumeMeasure I M g) s)‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  calc
    ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤ B *
        (‖s‖ + connectionEnergyNorm A.positiveCovariantDerivative g
          (toSection I (riemannianVolumeMeasure I M g) s)) := hglobal s
    _ ≤ B * ((L + E) * (‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single k 1)
              (toSection I (riemannianVolumeMeasure I M g) s)‖)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      nlinarith [mul_nonneg hL.le hsum]
    _ = _ := (mul_assoc B (L + E) _).symm

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- A single constant controls every original smooth negative section fixed
by the chosen cutoff; the H1 carrier is the original partition-defined one. -/
theorem exists_negative_oldH1_le_chart_of_fixed :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s = s →
      ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤
        B * (‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single k 1)
              (toSection I (riemannianVolumeMeasure I M g) s)‖) := by
  obtain ⟨B,hB,hglobal⟩ := exists_negative_H1_le_energy A g q R ρ a b ha hb
  obtain ⟨L,hL,hvalue⟩ := exists_smoothMultiplier_norm_le_chart
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd
  obtain ⟨E,hE,henergy⟩ := exists_negative_cutoff_energy_le_chart A g q R c d χ hc hd
  refine ⟨B * (L + E), mul_nonneg hB (add_nonneg hL.le hE), ?_⟩
  intro s hs
  have hs₀ : (χ • toSection I (riemannianVolumeMeasure I M g) s :
      ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) =
        toSection I (riemannianVolumeMeasure I M g) s := by
    exact congrArg (toSection I (riemannianVolumeMeasure I M g)) hs
  have hv := hvalue s
  rw [hs] at hv
  have he := henergy s
  rw [hs₀] at he
  have hsum : 0 ≤ ∑ k : Fin (Module.finrank ℝ E4),
      ‖derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single k 1)
        (toSection I (riemannianVolumeMeasure I M g) s)‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  calc
    ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤ B *
        (‖s‖ + connectionEnergyNorm A.negativeCovariantDerivative g
          (toSection I (riemannianVolumeMeasure I M g) s)) := hglobal s
    _ ≤ B * ((L + E) * (‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single k 1)
              (toSection I (riemannianVolumeMeasure I M g) s)‖)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      nlinarith [mul_nonneg hL.le hsum]
    _ = _ := (mul_assoc B (L + E) _).symm

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- Uniform reconstruction for all genuine smooth positive sections supported
where the outer cutoff is one. The support set may in particular be a fixed
compact subset of the two chart domains; no compactness of that set is needed
beyond the already compactly supported outer cutoff. -/
theorem exists_positive_oldH1_le_chart_of_support (K : Set M)
    (hχone : ∀ x ∈ K, χ x = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      tsupport (fun x => ‖toSection I (riemannianVolumeMeasure I M g) s x‖) ⊆ K →
      ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤
        B * (‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single k 1)
              (toSection I (riemannianVolumeMeasure I M g) s)‖) := by
  obtain ⟨B,hB,hbound⟩ := exists_positive_oldH1_le_chart_of_fixed
    A g q R ρ a b ha hb c d χ hc hd
  refine ⟨B,hB,?_⟩
  intro s hs
  apply hbound s
  apply ContMDiffSection.ext
  intro x
  change χ x • toSection I (riemannianVolumeMeasure I M g) s x =
    toSection I (riemannianVolumeMeasure I M g) s x
  by_cases hx : x ∈ K
  · rw [hχone x hx, one_smul]
  · have hz : toSection I (riemannianVolumeMeasure I M g) s x = 0 := by
      apply norm_eq_zero.mp
      exact image_eq_zero_of_notMem_tsupport
        (f := fun y => ‖toSection I (riemannianVolumeMeasure I M g) s y‖)
        (fun h => hx (hs h))
    simp only [hz, smul_zero]

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- Uniform reconstruction for all genuine smooth negative sections supported
where the outer cutoff is one. The support set may in particular be a fixed
compact subset of the two chart domains; no compactness of that set is needed
beyond the already compactly supported outer cutoff. -/
theorem exists_negative_oldH1_le_chart_of_support (K : Set M)
    (hχone : ∀ x ∈ K, χ x = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      tsupport (fun x => ‖toSection I (riemannianVolumeMeasure I M g) s x‖) ⊆ K →
      ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤
        B * (‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single k 1)
              (toSection I (riemannianVolumeMeasure I M g) s)‖) := by
  obtain ⟨B,hB,hbound⟩ := exists_negative_oldH1_le_chart_of_fixed
    A g q R ρ a b ha hb c d χ hc hd
  refine ⟨B,hB,?_⟩
  intro s hs
  apply hbound s
  apply ContMDiffSection.ext
  intro x
  change χ x • toSection I (riemannianVolumeMeasure I M g) s x =
    toSection I (riemannianVolumeMeasure I M g) s x
  by_cases hx : x ∈ K
  · rw [hχone x hx, one_smul]
  · have hz : toSection I (riemannianVolumeMeasure I M g) s x = 0 := by
      apply norm_eq_zero.mp
      exact image_eq_zero_of_notMem_tsupport
        (f := fun y => ‖toSection I (riemannianVolumeMeasure I M g) s y‖)
        (fun h => hx (hs h))
    simp only [hz, smul_zero]

end IndexTheory.Index.Spin4.SupportedH1Reconstruction4
