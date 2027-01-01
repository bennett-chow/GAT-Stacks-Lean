import IndexTheory.Index.S03Pi3Euclid
import IndexTheory.Index.S03SobolevChartSup
import IndexTheory.Index.S03ProductsInput
import IndexTheory.Index.SpinorQuadraticH3Bound4
import IndexTheory.Index.SpinorFiniteWordBounds4
import Mathlib.Tactic.Linter

/-!
# S03 products: Π3 proved

`polarizedH3TameBound_holds`: the frozen `S03Products.PolarizedH3TameBound` (tame `H3` bound for
the SW quadratic polarization `QuadraticSmoothSection4.polarized C g q hm hq s t`) holds for every
geometry and every spinor partition data `ρ a b`.

The proof follows the template of `QuadraticH3Bound4.exists_smooth_polarized_H3_bound`:
* per defining chart, the nested chart identity `QuadraticSmoothSection4.exists_nested_chart_identity`
  writes the chart words of `q(s,t)` as a constant bilinear map applied to chart coordinates of
  `s` (cutoff `η`) and `t` (cutoff `ρ j`);
* the tame Euclidean core `S03Pi3Euclid.exists_tame_bilinear_word_bound` bounds them, with the
  chart sup bound `S03SobolevChartSup.norm_chartCoordinates_le` and spinor relocalization at `H2`
  and `H3` (`SpinorFiniteWordBounds4.exists_arbitrary_cutoff_words_le_H2/H3`);
* `MetricTwoFormH3WordReconstruction4.exists_H3_norm_le_defining_words` reconstructs the C6 `H3`
  norm from the defining words.

The Borel measurable structure is the private `borel M` instance of the scout probe; the proof
elaborates against the frozen statement in `S03ProductsInput`.

Transplanted from the pi-products scout probe `scoutpi-17c`.
-/
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
namespace IndexTheory.Index.S03Pi3Global
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open IndexTheory.Index IndexTheory.Index.Spin4
open MetricComplexTwoForm4 QuadraticPolarization4 QuadraticSmoothSection4
open HermitianSectionChartL2 HermitianSectionL2 WeakDirac4
open FiniteWordEmbeddings OrderedWordNorm FiniteMixedProducts
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance

private theorem tame_algebra {Sv Su X2 X3 Y2 Y3 S2 S3 T2 T3 A : ℝ}
    (hSv : 0 ≤ Sv) (hSu : 0 ≤ Su) (hX2 : 0 ≤ X2) (hX3 : 0 ≤ X3) (hY2 : 0 ≤ Y2) (hY3 : 0 ≤ Y3)
    (hS2 : 0 ≤ S2) (hS3 : 0 ≤ S3) (hT2 : 0 ≤ T2) (hT3 : 0 ≤ T3) (hA : 0 ≤ A) :
    A * ((Sv + S2 * X2) * (T3 * Y3) + S3 * X3 * (Su + T2 * Y2)) ≤
      (A * (1 + S2 + S3 + T2 + T3) ^ 2) * ((Sv + X2) * Y3 + X3 * (Su + Y2)) := by
  set m := 1 + S2 + S3 + T2 + T3 with hm
  have h1 : Sv + S2 * X2 ≤ m * (Sv + X2) := by nlinarith
  have h2 : T3 * Y3 ≤ m * Y3 := by nlinarith
  have h3 : S3 * X3 ≤ m * X3 := by nlinarith
  have h4 : Su + T2 * Y2 ≤ m * (Su + Y2) := by nlinarith
  have hm0 : 0 ≤ m := by positivity
  have e1 : (Sv + S2 * X2) * (T3 * Y3) ≤ (m * (Sv + X2)) * (m * Y3) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have e2 : S3 * X3 * (Su + T2 * Y2) ≤ (m * X3) * (m * (Su + Y2)) :=
    mul_le_mul h3 h4 (by positivity) (by positivity)
  calc A * ((Sv + S2 * X2) * (T3 * Y3) + S3 * X3 * (Su + T2 * Y2))
      ≤ A * ((m * (Sv + X2)) * (m * Y3) + (m * X3) * (m * (Su + Y2))) := by gcongr
    _ = (A * m ^ 2) * ((Sv + X2) * Y3 + X3 * (Su + Y2)) := by ring

theorem polarizedH3TameBound_holds
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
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
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) :
    S03Products.PolarizedH3TameBound C g q hm hq ρ a b ha hb := by
  classical
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  -- the six scalar quantities of a pair of smooth spinors
  let sup : PositiveSmoothL2 C g → ℝ := fun s =>
    ⨆ x, ‖toSection I (riemannianVolumeMeasure I M g) s x‖
  let n2 : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb s‖
  let n3 : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb s‖
  have hsup0 (s : PositiveSmoothL2 C g) : 0 ≤ sup s := Real.iSup_nonneg fun _ => norm_nonneg _
  have hsupx (s : PositiveSmoothL2 C g) (x : M) :
      ‖toSection I (riemannianVolumeMeasure I M g) s x‖ ≤ sup s :=
    S03Sup.norm_le_iSup_norm I g s x
  let T : PositiveSmoothL2 C g → PositiveSmoothL2 C g → ℝ := fun s t =>
    (sup s + n2 s) * n3 t + n3 s * (sup t + n2 t)
  -- one local tame word bound per defining chart
  have hloc (j : J) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : PositiveSmoothL2 C g,
      WordL2Bound 3 (chartCoordinatesLinear I (a j) (b j) (ρ j)
        (polarized C g q hm hq s t)) (K * T s t) := by
    obtain ⟨η, hηc, hηd, -, hrange, hid⟩ :=
      exists_nested_chart_identity C g q hm hq (a j) (b j) (ρ j) (ha j) (hb j)
    obtain ⟨S2, hS2, hs2, -⟩ := SpinorFiniteWordBounds4.exists_arbitrary_cutoff_words_le_H2
      (C := C) g q hm hq ρ a b ha hb (a j) (b j) η hηc hηd
    obtain ⟨S3, hS3, hs3, -⟩ := SpinorFiniteWordBounds4.exists_arbitrary_cutoff_words_le_H3
      (C := C) g q hm hq ρ a b ha hb (a j) (b j) η hηc hηd
    obtain ⟨T2, hT2, ht2, -⟩ := SpinorFiniteWordBounds4.exists_arbitrary_cutoff_words_le_H2
      (C := C) g q hm hq ρ a b ha hb (a j) (b j) (ρ j) (ha j) (hb j)
    obtain ⟨T3, hT3, ht3, -⟩ := SpinorFiniteWordBounds4.exists_arbitrary_cutoff_words_le_H3
      (C := C) g q hm hq ρ a b ha hb (a j) (b j) (ρ j) (ha j) (hb j)
    obtain ⟨A, hA, hprod⟩ := S03Pi3Euclid.exists_tame_bilinear_word_bound polarization
      (by simp : Module.finrank ℝ E4 = 4)
    refine ⟨A * (1 + S2 + S3 + T2 + T3) ^ 2, by positivity, ?_⟩
    intro s t r hr α
    have hsupv (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))) :
        ‖chartCoordinatesLinear I (a j) (b j) η (toSection I _ s) y‖ ≤ sup s :=
      S03SobolevChartSup.norm_chartCoordinates_le I (a j) (b j) (fun x => (hrange x).1)
        (fun x => (hrange x).2) hηd (toSection I _ s) (hsup0 s) (hsupx s) y
    have hsupu (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))) :
        ‖chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ t) y‖ ≤ sup t :=
      S03SobolevChartSup.norm_chartCoordinates_le I (a j) (b j) (fun x => ρ.nonneg j x)
        (fun x => ρ.le_one j x) (hb j) (toSection I _ t) (hsup0 t) (hsupx t) y
    have h := hprod (chartCoordinatesLinear I (a j) (b j) η (toSection I _ s))
      (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ t))
      (chartCoordinates_contDiff I (a j) (b j) η.contMDiff hηc hηd (toSection I _ s))
      (chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I _ t))
      (chartCoordinates_hasCompactSupport I (a j) (b j) hηc (toSection I _ s))
      (chartCoordinates_hasCompactSupport I (a j) (b j) (ha j) (toSection I _ t))
      (sup s) (sup t) (S2 * n2 s) (S3 * n3 s) (T2 * n2 t) (T3 * n3 t)
      (hsup0 s) (hsup0 t) (by positivity) (by positivity) (by positivity) (by positivity)
      hsupv hsupu (hs2 s) (hs3 s) (ht2 t) (ht3 t) r hr α
    rw [hid s t]
    exact h.2.trans (tame_algebra (hsup0 s) (hsup0 t) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) hS2 hS3 hT2 hT3 hA)
  let K (j : J) := (hloc j).choose
  have hK (j : J) : 0 ≤ K j := (hloc j).choose_spec.1
  let L := ∑ j, K j
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ => hK j
  obtain ⟨A, hA, hrec⟩ := MetricTwoFormH3WordReconstruction4.exists_H3_norm_le_defining_words
    C g ρ a b ha hb
  refine ⟨A * L, mul_nonneg hA hL, ?_⟩
  intro s t
  have hT0 : 0 ≤ T s t := by
    have := hsup0 s; have := hsup0 t
    positivity
  have hw (j : J) : WordL2Bound 3
      (chartCoordinatesLinear I (a j) (b j) (ρ j) (polarized C g q hm hq s t)) (L * T s t) := by
    intro r hr α
    exact ((hloc j).choose_spec.2 s t r hr α).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ j))
        hT0)
  have h := hrec (polarized C g q hm hq s t) (L * T s t) hw
  exact h.trans_eq (by ring)

end IndexTheory.Index.S03Pi3Global
#lint- only unusedArguments simpNF checkType synTaut
