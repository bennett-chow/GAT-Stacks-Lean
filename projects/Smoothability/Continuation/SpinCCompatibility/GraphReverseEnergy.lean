import Continuation.SpinCCompatibility.Donor.HermitianSectionH1
import Continuation.SpinCCompatibility.GraphPartialEnergy
import Smoothability.Analysis.LpTwoNormIntegral

/-! # Bounds for the donor's unchanged finite-cutoff H1 graph -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionH1
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open scoped IndexTheory.Index.ComplexSmoothSections

section OriginalSections
open Bundle IndexTheory.Index HermitianSectionL2 IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section FiniteCharts
variable [T2Space M] [UnitaryAtlas F V] [SecondCountableTopology F]
private local instance graphReverseEnergyBorel : MeasurableSpace M := borel M
private local instance graphReverseEnergyBorelSpace : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]

variable (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

omit [SecondCountableTopology F] in
/-- Each actual chart coordinate is bounded by the whole H1 graph norm. -/
theorem graph_coordinate_norm_le
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J × Option (Fin (Module.finrank ℝ E))) :
    ‖(graphMap I g ρ a b ha hb s).snd j‖ ≤ ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
  (PiLp.norm_apply_le _ j).trans (WithLp.norm_snd_le _ _)

omit [SecondCountableTopology F] in
/-- The donor's genuine graph norm controls full Euclidean coordinate energy. -/
theorem chart_energy_le_graph_norm_sq
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (j : J) :
    (∫ y, ‖chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s) y‖ ^ 2 +
      ‖fderiv ℝ (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)) y‖ ^ 2) ≤
        (1 + (Module.finrank ℝ E : ℝ) ^ 2) *
          ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ^ 2 := by
  let f := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)
  have hf := chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
    (toSection I _ s)
  have hfc := chartCoordinates_hasCompactSupport I (a j) (b j) (ha j) (toSection I _ s)
  have hfv : MemLp f 2 volume := chartCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I _ s)
  have hfd : MemLp (fderiv ℝ f) 2 volume :=
    (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hfc.fderiv ℝ)
  have hp (k : Fin (Module.finrank ℝ E)) :
      MemLp (fun y => fderiv ℝ f y (EuclideanSpace.single k 1)) 2 volume :=
    chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I _ s) (EuclideanSpace.single k 1)
  have hval : ‖hfv.toLp f‖ ^ 2 ≤ ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ^ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    exact graph_coordinate_norm_le I g ρ a b ha hb s (j, none)
  have hpart (k : Fin (Module.finrank ℝ E)) :
      ‖(hp k).toLp (fun y => fderiv ℝ f y (EuclideanSpace.single k 1))‖ ^ 2 ≤
        ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ^ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    exact graph_coordinate_norm_le I g ρ a b ha hb s (j, some k)
  have hd := Smoothability.SpinSpinCCompatibility.integral_derivative_energy_le f hfd hp
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hpart k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hm := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (Module.finrank ℝ E))
  change (∫ y, ‖f y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2) ≤ _
  rw [integral_add (hfv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    (hfd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)), ← hfv.norm_toLp_sq_integral]
  calc
    _ ≤ ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ^ 2 +
        (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) *
          ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ^ 2) := add_le_add hval (hd.trans hm)
    _ = _ := by ring

end FiniteCharts
end OriginalSections
end IndexTheory.Index.HermitianSectionH1
end
