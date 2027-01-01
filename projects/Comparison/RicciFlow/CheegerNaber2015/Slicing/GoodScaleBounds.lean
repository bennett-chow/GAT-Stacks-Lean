/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.WedgeDoubling
import RicciFlow.CheegerNaber2015.Slicing.ImageContent
import RicciFlow.CheegerNaber2015.Transformation.DimensionUniform

/-!
# Slicing estimates above the actual singular scale

This combines the dimension-uniform transformation theorem with the geometric
arguments in Lemmas 4.1 and 4.10. Image control on B_r uses a correction on
B_r itself and hence extends throughout the introductory range in (1.38).
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Integral.Measure Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers

universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- Reference-ball, transformation, doubling and image estimates at all
points and good radii for an original codimension-two splitting tuple. -/
def SlicingEstimatesAboveSingularScale (n : ℕ) [NeZero (Module.finrank ℝ (Euc n))]
    (ε η C : ℝ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M]
  [T2Space M] [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  (g : SmoothRiemannianMetric (Eucl n) M) (hg : RiemannianMetricComplete g)
  (p : M) (u : Fin (n - 2) → M → ℝ) {δ : ℝ},
  RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * δ) →
  ∀ (hu : IsComponentSplittingOnBall g u p 2 δ) (hδη : δ ≤ η),
  let U := riemannianBallOf g p (3 / 2)
  let μ := riemannianVolumeMeasure (Eucl n) M g
  (ENNReal.ofReal (1 / 2) * μ U ≤ differentialWedgeMeasure g u U ∧
    differentialWedgeMeasure g u U ≤ ENNReal.ofReal (3 / 2) * μ U) ∧
  ∀ (x : M) (hx : x ∈ riemannianBallOf g p 1),
  let s := (hu.mono hδη).singularScale hg hx
  (∀ r : ℝ, 0 < r → s ≤ r → r ≤ 1 / 2 →
    ∃ A : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ, A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧
      IsComponentSplittingOnBall g (fun i y => ∑ a, A i a * u a y) x r ε) ∧
  (∀ r : ℝ, 0 < r → s ≤ r → r ≤ 1 / 4 →
    slicingMeasure g u p (riemannianBallOf g x (2 * r)) ≤
      ENNReal.ofReal C * slicingMeasure g u p (riemannianBallOf g x r)) ∧
  ∀ r : ℝ, 0 < r → s ≤ r → r ≤ 1 / 2 →
    ENNReal.ofReal (r ^ 2) * volume (euclideanTuple u '' riemannianBallOf g x r) ≤
      ENNReal.ofReal C * slicingMeasure g u p (riemannianBallOf g x r)

/-- Cheeger--Naber, Lemmas 4.1 and 4.10 and (1.37)–(1.38), with one
dimensional constant independent of the requested accuracy. -/
theorem exists_dimensional_slicing_estimates (n : ℕ) (hn : 2 ≤ n) :
    letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε →
      ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 ∧ SlicingEstimatesAboveSingularScale.{u} n ε η C := by
  have hdim : Module.finrank ℝ (Euc n) = n := by simp
  have hn' : 2 ≤ Module.finrank ℝ (Euc n) := by rwa [hdim]
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by omega⟩
  obtain ⟨d, D, hd, _, hD, hdouble⟩ :=
    exists_pos_slicingMeasure_doubling_of_corrected_splitting (I := Eucl n) hn' (n - 2)
  obtain ⟨i, J, hi, _, hJ, himage⟩ :=
    exists_pos_slicing_image_content_of_corrected_splitting (I := Eucl n) hn' (n - 2) (by omega)
  obtain ⟨b, hb, _, href⟩ :=
    exists_pos_wedge_measure_comparable_on_half_balls (I := Eucl n) hn' (n - 2)
  let C := max D J
  refine ⟨C, hD.trans_le (le_max_left _ _), ?_⟩
  intro ε hε
  let θ := min ε (min d (min i b))
  have hθ : 0 < θ := lt_min hε (lt_min hd (lt_min hi hb))
  have hθε : θ ≤ ε := min_le_left _ _
  have hθrest : θ ≤ min d (min i b) := min_le_right _ _
  have hθd := hθrest.trans (min_le_left _ _)
  have hθib := hθrest.trans (min_le_right _ _)
  have hθi := hθib.trans (min_le_left _ _)
  have hθb := hθib.trans (min_le_right _ _)
  obtain ⟨η, hη, hηθ, hη1, htransform⟩ := exists_componentSplitting_transformation.{u} n
    (by omega) hθ
  refine ⟨η, hη, hηθ.trans hθε, hη1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p u δ hRic hu hδη
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let a := ((n - 1 : ℕ) : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hRicη : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * η) := by
    intro y v
    apply le_trans _ (hRic y v)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hδη (neg_nonpos.mpr ha))
      (metric_inner_self_nonneg g y v)
  have hlocal (U : Set M) : ricciBoundedBelowOn g U (-((n - 1 : ℕ) : ℝ)) := by
    intro y _ v
    apply le_trans _ (hRic y v)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g y v)
    have hh := mul_le_mul_of_nonneg_left (hδη.trans hη1) ha
    dsimp [a] at hh
    linarith
  have hlocal' (U : Set M) :
      ricciBoundedBelowOn g U (-((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ)) := by
    rw [hdim]
    exact hlocal U
  refine ⟨href M g hg p u (r := 3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hlocal' _) hu (hδη.trans (hηθ.trans hθb)), ?_⟩
  intro x hx
  have ht := htransform M g hg hRicη p (n - 2) u (hu.mono hδη) x hx
  have hdet (A : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (hA : A.IsLowerTriangular)
      (hpos : ∀ j, 0 < A j j) : A.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ hA]
    exact (Finset.prod_pos fun j _ => hpos j).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hs hhalf
    obtain ⟨A, hA, hp, hv⟩ := ht r hr hhalf hs
    exact ⟨A, hA, hp, hv.mono hθε⟩
  · intro r hr hs hfourth
    obtain ⟨A, hA, hp, hv⟩ := ht (2 * r) (by linarith) (by linarith) (by linarith)
    have hsub : riemannianBallOf g x (2 * r) ⊆ riemannianBallOf g p 2 := by
      intro y hy
      have hh := ENNReal.add_lt_add
        (show riemannianEDistOf g p x < ENNReal.ofReal 1 from hx)
        (show riemannianEDistOf g x y < ENNReal.ofReal (2 * r) from hy)
      rw [← ENNReal.ofReal_add (by norm_num) (by positivity)] at hh
      exact (riemannianEDistOf_triangle g p x y).trans_lt (hh.trans_le
        (ENNReal.ofReal_le_ofReal (by linarith)))
    exact (hdouble M g hg p x u A hr (by linarith) (hdet A hA hp) (fun j => (hu.smooth j).mono hsub)
      (hlocal' _) hv hθd).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  · intro r hr hs hhalf
    obtain ⟨A, hA, hp, hv⟩ := ht r hr hhalf hs
    exact (himage M g hg p u (hlocal' _) hu (hδη.trans (hηθ.trans hθi)) x hx hr hhalf A
      (hdet A hA hp) hv hθi).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)

/-- Fixed-accuracy form used in the bad-ball covering argument. -/
theorem exists_slicing_estimates_above_singularScale (n : ℕ) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
    ∃ η C : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 ∧ 0 < C ∧
      SlicingEstimatesAboveSingularScale.{u} n ε η C := by
  obtain ⟨C, hC, h⟩ := exists_dimensional_slicing_estimates.{u} n hn
  obtain ⟨η, hη, hηε, hη1, hs⟩ := h hε
  exact ⟨η, C, hη, hηε, hη1, hC, hs⟩

end DifferentialGeometry
