import Continuation.SpinCCompatibility.Donor.HermitianSectionH1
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
private local instance graphEnergyBorel : MeasurableSpace M := borel M
private local instance graphEnergyBorelSpace : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]

variable (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

omit [SecondCountableTopology F] [Fintype J] in
/-- Each literal value or standard derivative coordinate is bounded by the full chart energy. -/
theorem graph_coordinate_norm_sq_le_energy
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J × Option (Fin (Module.finrank ℝ E))) :
    ‖(graphMap I g ρ a b ha hb s).snd j‖ ^ 2 ≤
      ∫ y, ‖chartCoordinatesLinear I (a j.1) (b j.1) (ρ j.1) (toSection I _ s) y‖ ^ 2 +
        ‖fderiv ℝ (chartCoordinatesLinear I (a j.1) (b j.1) (ρ j.1)
          (toSection I _ s)) y‖ ^ 2 := by
  obtain ⟨j, o⟩ := j
  let f := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)
  have hf := chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
    (toSection I _ s)
  have hfc := chartCoordinates_hasCompactSupport I (a j) (b j) (ha j) (toSection I _ s)
  have hfv : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfc
  have hfd : MemLp (fderiv ℝ f) 2 volume :=
    (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hfc.fderiv ℝ)
  have hiv := hfv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hid := hfd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  cases o with
  | none =>
    change ‖(smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)) s‖ ^ 2 ≤ _
    change ‖(chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I _ s)).toLp f‖ ^ 2 ≤ _
    rw [MemLp.norm_toLp_sq_integral]
    exact integral_mono hiv (hiv.add hid) (fun y => le_add_of_nonneg_right (sq_nonneg _))
  | some k =>
    change ‖(derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (EuclideanSpace.single k 1)) (toSection I _ s)‖ ^ 2 ≤ _
    change ‖(chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I _ s) (EuclideanSpace.single k 1)).toLp
        (fun y => fderiv ℝ f y (EuclideanSpace.single k 1))‖ ^ 2 ≤ _
    rw [MemLp.norm_toLp_sq_integral]
    have hdv := chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I _ s) (EuclideanSpace.single k 1)
    apply integral_mono (hdv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) (hiv.add hid)
    intro y
    have hunit : ‖(EuclideanSpace.single k 1 : EuStd)‖ = 1 := by simp
    have hle := (fderiv ℝ f y).le_opNorm (EuclideanSpace.single k 1)
    rw [hunit, mul_one] at hle
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle).trans
      (le_add_of_nonneg_left (sq_nonneg _))

omit [SecondCountableTopology F] in
/-- Finite actual chart-energy bounds yield a uniform bound for the literal graph norm. -/
theorem graph_norm_le_of_chart_energy_bound
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (n : ℝ) (hn : 0 ≤ n) (C : J → ℝ) (hC : ∀ j, 0 ≤ C j) (hl2 : ‖s‖ ≤ n)
    (hchart : ∀ j,
      (∫ y, ‖chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s) y‖ ^ 2 +
        ‖fderiv ℝ (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)) y‖ ^ 2) ≤
          C j * n ^ 2) :
    ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤
      (1 + ∑ j : J × Option (Fin (Module.finrank ℝ E)), C j.1) * n := by
  let B := ∑ j : J × Option (Fin (Module.finrank ℝ E)), C j.1
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => hC j.1)
  have hsq : ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ^ 2 ≤ (1 + B) * n ^ 2 := by
    rw [smoothEmbeddingH1_norm_sq]
    calc
      _ ≤ n ^ 2 + ∑ j : J × Option (Fin (Module.finrank ℝ E)), C j.1 * n ^ 2 := by
        apply add_le_add ((sq_le_sq₀ (norm_nonneg _) hn).mpr hl2)
        apply Finset.sum_le_sum
        intro j _
        exact (graph_coordinate_norm_sq_le_energy I g ρ a b ha hb s j).trans (hchart j.1)
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hscale : (1 + B) * n ^ 2 ≤ ((1 + B) * n) ^ 2 := by
    nlinarith [mul_nonneg hB (sq_nonneg n), mul_nonneg (sq_nonneg B) (sq_nonneg n)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) hn)).mp (hsq.trans hscale)

end FiniteCharts
end OriginalSections
end IndexTheory.Index.HermitianSectionH1
end
