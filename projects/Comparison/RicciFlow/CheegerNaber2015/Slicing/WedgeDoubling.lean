/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.WedgeVolume
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalDoubling
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Lemma 4.1's comparison after choosing the correction in Theorem 1.32. -/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Integral.Measure Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

universe u

/-- On each positively sized ball admitting an invertible splitting correction
at twice its radius, the original normalized wedge measure is doubling.
Ricci comparison and the near-one Jacobian on a splitting ball provide the
doubling estimate. The correction can be any invertible matrix. -/
theorem exists_pos_slicingMeasure_doubling_of_corrected_splitting
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℕ) :
    ∃ τ C : ℝ, 0 < τ ∧ τ ≤ 1 ∧ 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g)
      (p x : M) (u : Fin k → M → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) {r ε : ℝ},
      0 < r → 2 * r ≤ 1 → A.det ≠ 0 →
      (∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) (riemannianBallOf g x (2 * r))) →
      ricciBoundedBelowOn g (riemannianBallOf g x (2 * r)) (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) →
      IsComponentSplittingOnBall g (fun i y => ∑ a, A i a * u a y) x (2 * r) ε → ε ≤ τ →
      slicingMeasure g u p (riemannianBallOf g x (2 * r)) ≤
        ENNReal.ofReal C * slicingMeasure g u p (riemannianBallOf g x r) := by
  let n := Module.finrank ℝ E
  let a : ℝ := (n - 1 : ℕ)
  let D := max 1 (doublingConstant n a)
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 := zero_lt_one.trans_le hD
  obtain ⟨τ, hτ, hτ1, hcomp⟩ := exists_pos_splitting_wedge_mass_comparison (I := I) k hD
  refine ⟨τ, 3 * D, hτ, hτ1, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p x u A r ε hr h2r hdet hu hRic h hε
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure I M g
  let B := riemannianBallOf g x
  let v := fun i y => ∑ j, A i j * u j y
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hpos : 0 < 2 * r := by linarith
  have hR : -a / (2 * r) ^ 2 ≤ -a := by
    apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
    have hh := (sq_le_sq₀ hpos.le (by norm_num : (0 : ℝ) ≤ 1)).mpr h2r
    nlinarith only [mul_le_mul_of_nonneg_left hh ha]
  have hRic' : ricciBoundedBelowOn g (B (2 * r)) (-a / (2 * r) ^ 2) := by
    intro y hy w
    exact (mul_le_mul_of_nonneg_right hR (metric_inner_self_nonneg g y w)).trans (hRic y hy w)
  have hvol : μ (B (2 * r)) ≤ ENNReal.ofReal D * μ (B r) :=
    (riemannianBallOf_volume_doubling g hg x hn ha hr (by linarith) le_rfl hRic').trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)
  have hinnerfin := (riemannianBall_volume_ne_zero_ne_top g hg x hr).2
  have hratio : μ.real (B (2 * r)) ≤ D * μ.real (B r) := by
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hinnerfin) hvol
    simpa only [measureReal_def, ENNReal.toReal_ofReal_mul _ _ hD0.le] using ht
  have hself : μ.real (B (2 * r)) ≤ D * μ.real (B (2 * r)) :=
    le_mul_of_one_le_left measureReal_nonneg hD
  have hB (t : ℝ) : IsOpen (B t) := isOpen_lt (continuous_riemannianEDist g x) continuous_const
  have hsub : B r ⊆ B (2 * r) := riemannianBallOf_mono g x (by linarith)
  have hinner := (hcomp M g v x h hε (B r) (hB r).measurableSet hsub hratio).1
  have houter := (hcomp M g v x h hε (B (2 * r)) (hB _).measurableSet Subset.rfl hself).2
  have hdet0 : ENNReal.ofReal |A.det| ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet)).ne'
  have htransform (t : ℝ) (ht : B t ⊆ B (2 * r)) :
      differentialWedgeMeasure g v (B t) =
        ENNReal.ofReal |A.det| * differentialWedgeMeasure g u (B t) :=
    differentialWedgeMeasure_matrix_rows_apply g u A (hB t).measurableSet fun y hy j =>
      ((hu j).contMDiffAt ((hB _).mem_nhds (ht hy))).mdifferentiableAt (by simp)
  have hcoef : ENNReal.ofReal (3 / 2) * ENNReal.ofReal D =
      ENNReal.ofReal (3 * D) * ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hraw : differentialWedgeMeasure g v (B (2 * r)) ≤
      ENNReal.ofReal (3 * D) * differentialWedgeMeasure g v (B r) := by
    apply houter.trans
    calc
      _ ≤ ENNReal.ofReal (3 / 2) * (ENNReal.ofReal D * μ (B r)) := mul_le_mul' le_rfl hvol
      _ = ENNReal.ofReal (3 * D) * (ENNReal.ofReal (1 / 2) * μ (B r)) := by
        rw [← mul_assoc, hcoef, mul_assoc]
      _ ≤ _ := mul_le_mul' le_rfl hinner
  rw [htransform _ Subset.rfl, htransform _ hsub, mul_left_comm] at hraw
  have hbase := (ENNReal.mul_le_mul_iff_right hdet0 ENNReal.ofReal_ne_top).mp hraw
  simp only [slicingMeasure, Measure.smul_apply, smul_eq_mul]
  rw [mul_left_comm (ENNReal.ofReal (3 * D))]
  exact mul_le_mul' le_rfl hbase

end DifferentialGeometry
