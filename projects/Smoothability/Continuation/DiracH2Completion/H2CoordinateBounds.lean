import Continuation.DiracH2Completion.H2Projections
import Continuation.SpinCCompatibility.GraphReverseEnergy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Original H2 coordinate bounds, SpinorH2Dirac4.lean:380–465, fixed 1e3d52b.
The old H1 coordinate estimate is the already accepted identical graph-coordinate bound.
Volume instances use the accepted original Spin4 producers. -/
noncomputable section
namespace IndexTheory.Index.H2JetNorm
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal IndexTheory.Index.ComplexSmoothSections
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  Spin4.volumeFinite g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := Spin4.volumeOpenPositive g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
local notation "dirs" => (fun j : Fin (Module.finrank ℝ E) => EuclideanSpace.single j (1 : ℝ))
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

/-- The unchanged old H1 norm is one of the literal H2 graph factors. -/
theorem smooth_oldH1_le_H2
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤
      ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  have h := HermitianSectionH2.toH1_norm_le I g ρ a b ha hb
    (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s)
  rw [HermitianSectionH2.toH1_smoothEmbedding] at h
  exact h

/-- Every ordered second derivative is a literal bounded coordinate of H2. -/
theorem smooth_second_coordinate_le_H2
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k : Fin (Module.finrank ℝ E)) :
    ‖HermitianSectionH2.secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (dirs i) (dirs k) (toSection I _ s)‖ ≤
        ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  exact (PiLp.norm_apply_le (HermitianSectionH2.graphMap I g ρ a b ha hb s).snd (j,i,k)).trans
    (WithLp.norm_snd_le _ _)

/-- One defining cutoff's entire ordered two-jet has a uniform bound by the
literal H2 norm. This is direct product-coordinate control, not norm equivalence. -/
theorem defining_jet_sum_le_H2
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (j : J) :
    ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ +
      (∑ i, ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (dirs i) (toSection I _ s)‖) +
      (∑ i, ∑ k, ‖HermitianSectionH2.secondDerivativeL2Linear I (a j) (b j)
        (ρ j).contMDiff (ha j) (hb j) (dirs k) (dirs i) (toSection I _ s)‖) ≤
      (1 + (Module.finrank ℝ E : ℝ) + (Module.finrank ℝ E : ℝ)^2) *
        ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  have hN := smooth_oldH1_le_H2 I g ρ a b ha hb s
  have hv := (HermitianSectionH1.graph_coordinate_norm_le I g ρ a b ha hb s (j,none)).trans hN
  have hfirst (i) :=
    (HermitianSectionH1.graph_coordinate_norm_le I g ρ a b ha hb s (j,some i)).trans hN
  have hsecond (i k) := smooth_second_coordinate_le_H2 I g ρ a b ha hb s j k i
  have hs1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hfirst i)
  have hs2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun k _ => hsecond i k))
  have hh := add_le_add (add_le_add hv hs1) hs2
  apply hh.trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A coarse sum bound for the original H1 graph, used only for finite assembly. -/
theorem smooth_oldH1_le_value_add_coordinates
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤
      ‖s‖ + ∑ ji, ‖(graphMap I g ρ a b ha hb s).snd ji‖ := by
  have hsum : 0 ≤ ∑ ji, ‖(graphMap I g ρ a b ha hb s).snd ji‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsqsum := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (fun ji _ => norm_nonneg ((graphMap I g ρ a b ha hb s).snd ji))
  have hsq := smoothEmbeddingH1_norm_sq I g ρ a b ha hb s
  nlinarith [norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb s),
    norm_nonneg s, mul_nonneg (norm_nonneg s) hsum]

end IndexTheory.Index.H2JetNorm
