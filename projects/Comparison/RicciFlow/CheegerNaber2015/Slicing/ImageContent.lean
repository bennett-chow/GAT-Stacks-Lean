/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.RadialImage
import RicciFlow.CheegerNaber2015.Slicing.RelativeVolume
import RicciFlow.CheegerNaber2015.Slicing.ReferenceBounds

/-! Lemma 4.10's image estimate for the original map after a splitting correction. -/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Integral.Measure Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

universe u

/-- With target dimension n-2, the two powers of the radius in the image
estimate fill the gap between target and domain dimensions. The determinant
from the image cancels exactly with the determinant from the wedge measure. -/
theorem exists_pos_slicing_image_content_of_corrected_splitting (hn : 2 ≤ Module.finrank ℝ E)
    (k : ℕ) (hk : 2 + k = Module.finrank ℝ E) :
    ∃ τ C : ℝ, 0 < τ ∧ τ ≤ 1 ∧ 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (p : M)
      (u : Fin k → M → ℝ) {δ : ℝ},
      ricciBoundedBelowOn g (riemannianBallOf g p 3) (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) →
      IsComponentSplittingOnBall g u p 2 δ → δ ≤ τ →
      ∀ (x : M), x ∈ riemannianBallOf g p 1 → ∀ {r : ℝ}, 0 < r → r ≤ 1 / 2 →
      ∀ (A : Matrix (Fin k) (Fin k) ℝ), A.det ≠ 0 →
        ∀ {ε : ℝ}, IsComponentSplittingOnBall g (fun i y => ∑ a, A i a * u a y) x r ε →
        ε ≤ τ →
        ENNReal.ofReal (r ^ 2) * volume (euclideanTuple u '' riemannianBallOf g x r) ≤
          ENNReal.ofReal C * slicingMeasure g u p (riemannianBallOf g x r) := by
  let n := Module.finrank ℝ E
  obtain ⟨V, hV, hrelative⟩ := exists_pos_slicing_relative_volume_bound (I := I) hn
  obtain ⟨τ, hτ, hτ1, hcompare⟩ := exists_pos_wedge_measure_comparable_on_half_balls (I := I) hn k
  let F := (4 : ℝ) ^ k
  have hF : 0 < F := by dsimp [F]; positivity
  let C := F * (3 / 2) * V * 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨τ, C, hτ, hτ1, hC, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p u δ hRic hu hδ x hx r hr hrhalf A hA ε hv hε
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure I M g
  let K := riemannianBallOf g p (3 / 2)
  let S := riemannianBallOf g x r
  let v := fun i y => ∑ j, A i j * u j y
  let D := differentialWedgeMeasure g u K
  let W := differentialWedgeMeasure g v S
  let J := volume (euclideanTuple v '' S)
  let R := fun m : ℕ => ENNReal.ofReal (r ^ m)
  have hRpow : R 2 * R k = R n := by
    dsimp only [R]
    rw [← ENNReal.ofReal_mul (sq_nonneg r), ← pow_add, hk]
  have hSsub : S ⊆ riemannianBallOf g p 2 := by
    intro y hy
    have ht := ENNReal.add_lt_add
      (show riemannianEDistOf g p x < ENNReal.ofReal 1 from hx)
      (show riemannianEDistOf g x y < ENNReal.ofReal r from hy)
    rw [← ENNReal.ofReal_add (by norm_num) hr.le] at ht
    exact (riemannianEDistOf_triangle g p x y).trans_lt (ht.trans_le
      (ENNReal.ofReal_le_ofReal (by linarith)))
  have hRic2 := ricciBoundedBelowOn_mono (riemannianBallOf_mono g p (by norm_num : (2 : ℝ) ≤ 3))
    hRic
  have hden := hcompare M g hg p u (r := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hRic2 hu hδ
  have hinner := hcompare M g hg x v (r := r) hr le_rfl (by linarith) (by linarith)
    (ricciBoundedBelowOn_mono hSsub hRic2) hv hε
  have hpos := riemannianBall_volume_ne_zero_ne_top g hg p (by norm_num : (0 : ℝ) < 3 / 2)
  have hD0 : D ≠ 0 := (lt_of_lt_of_le
    (ENNReal.mul_pos (by norm_num : ENNReal.ofReal (1 / 2) ≠ 0) hpos.1) hden.1).ne'
  have hDfin : D ≠ ⊤ := (hden.2.trans_lt
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpos.2).lt_top).ne
  have hball : μ S ≤ ENNReal.ofReal 2 * W := by
    have hm := mul_le_mul' (le_rfl (a := ENNReal.ofReal 2)) hinner.1
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.ofReal_one, one_mul] at hm
  have hJ : J ≤ ENNReal.ofReal F * R k := by
    apply (hv.volume_image_le hg hr le_rfl).trans
    rw [← ENNReal.ofReal_mul hF.le, ← mul_pow]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (by positivity [hv.tolerance_pos])
    nlinarith [mul_le_mul_of_nonneg_left (hε.trans hτ1) hr.le]
  have hre : R n * μ K ≤ ENNReal.ofReal V * μ S :=
    hrelative M g hg p hRic hx hr (by linarith)
  have hc : ENNReal.ofReal F * ENNReal.ofReal (3 / 2) * ENNReal.ofReal V * ENNReal.ofReal 2 =
      ENNReal.ofReal C := by
    simp only [C, ENNReal.ofReal_mul hF.le, ENNReal.ofReal_mul (by positivity : 0 ≤ F * (3 / 2)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ F * (3 / 2) * V)]
  have hmass : R 2 * J * D ≤ ENNReal.ofReal C * W := by
    calc
      _ ≤ (R 2 * (ENNReal.ofReal F * R k)) * (ENNReal.ofReal (3 / 2) * μ K) :=
        mul_le_mul' (mul_le_mul' le_rfl hJ) hden.2
      _ = (ENNReal.ofReal F * ENNReal.ofReal (3 / 2)) * (R n * μ K) := by rw [← hRpow]; ac_rfl
      _ ≤ (ENNReal.ofReal F * ENNReal.ofReal (3 / 2)) * (ENNReal.ofReal V * μ S) :=
        mul_le_mul' le_rfl hre
      _ ≤ (ENNReal.ofReal F * ENNReal.ofReal (3 / 2)) *
          (ENNReal.ofReal V * (ENNReal.ofReal 2 * W)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hball)
      _ = _ := by rw [← hc]; ac_rfl
  have hs : IsOpen S := isOpen_lt (continuous_riemannianEDist g x) continuous_const
  have hU : IsOpen (riemannianBallOf g p 2) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hscaleW : W = ENNReal.ofReal |A.det| * differentialWedgeMeasure g u S :=
    differentialWedgeMeasure_matrix_rows_apply g u A hs.measurableSet fun y hy j =>
      ((hu.smooth j).contMDiffAt (hU.mem_nhds (hSsub hy))).mdifferentiableAt (by simp)
  have hscaleJ : J = ENNReal.ofReal |A.det| * volume (euclideanTuple u '' S) :=
    volume_image_euclideanTuple_matrix_rows u A S
  have hdet := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hA)).ne'
  have hraw : R 2 * volume (euclideanTuple u '' S) * D ≤
      ENNReal.ofReal C * differentialWedgeMeasure g u S := by
    apply (ENNReal.mul_le_mul_iff_right hdet ENNReal.ofReal_ne_top).mp
    simpa only [hscaleJ, hscaleW, mul_left_comm (R 2) (ENNReal.ofReal |A.det|),
      mul_left_comm (ENNReal.ofReal C) (ENNReal.ofReal |A.det|), mul_assoc] using hmass
  change R 2 * volume (euclideanTuple u '' S) ≤ ENNReal.ofReal C * (D⁻¹ * _)
  have hfinal := (ENNReal.le_div_iff_mul_le (Or.inl hD0) (Or.inl hDfin)).mpr hraw
  apply hfinal.trans_eq
  rw [div_eq_mul_inv]
  ac_rfl

end DifferentialGeometry
