import RicciFlow.VolumeDichotomy.SignedBandRadialBounds

/-! # The ambient soliton curvature reaction in a principal horizontal frame -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

/-- The quadratic contraction B in Chow–Kotschwar–Munteanu, MSM 293,
Chapter 1, equation `eq:LaplacefOfRiemann`, with the convention R(i,j,j,i)=sec(i,j). -/
def solitonCurvatureB {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (i j k l : Fin n) : ℝ := -∑ a, ∑ b, R i a j b * R k a l b

/-- The quadratic part of minus the drift Laplacian in an orthonormal frame. -/
def solitonCurvatureReaction {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (i j k l : Fin n) : ℝ := 2 * (solitonCurvatureB R i j k l - solitonCurvatureB R i j l k +
      solitonCurvatureB R i k j l - solitonCurvatureB R i l j k)

private def principalArea (t i j : Fin 3) : ℝ :=
  let p := horizontalHodgePair t
  (if (i,j) = p then 1 else 0) - (if (j,i) = p then 1 else 0)

private def principalCurvatureArray (μ : Fin 3 → ℝ) (i j k l : Fin 3) : ℝ :=
  ∑ t, μ t * principalArea t i j * principalArea t l k

private lemma area_skew (t i j : Fin 3) : principalArea t i j = -principalArea t j i := by
  unfold principalArea
  ring

private lemma pair_cases (i j : Fin 3) :
    i = j ∨ ∃ t, (i,j) = horizontalHodgePair t ∨ (j,i) = horizontalHodgePair t := by
  revert i j
  decide

private lemma principal_array_unique (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (μ : Fin 3 → ℝ)
    (hF : ∀ i j k l, R i j k l = -R j i k l)
    (hL : ∀ i j k l, R i j k l = -R i j l k)
    (hd : ∀ s t, R (horizontalHodgePair s).1 (horizontalHodgePair s).2
      (horizontalHodgePair t).2 (horizontalHodgePair t).1 = if s = t then μ s else 0) :
    R = principalCurvatureArray μ := by
  let A := principalCurvatureArray μ
  have hAF (i j k l : Fin 3) : A i j k l = -A j i k l := by
    dsimp only [A,principalCurvatureArray]
    simp_rw [area_skew _ i j]
    simp
  have hAL (i j k l : Fin 3) : A i j k l = -A i j l k := by
    dsimp only [A,principalCurvatureArray]
    simp_rw [area_skew _ l k]
    simp
  have hD (s t : Fin 3) :
      R (horizontalHodgePair s).1 (horizontalHodgePair s).2
        (horizontalHodgePair t).2 (horizontalHodgePair t).1 =
      A (horizontalHodgePair s).1 (horizontalHodgePair s).2
        (horizontalHodgePair t).2 (horizontalHodgePair t).1 := by
    rw [hd]
    fin_cases s <;> fin_cases t <;>
      norm_num [A,principalCurvatureArray,principalArea,horizontalHodgePair,Fin.sum_univ_three]
  have hp (i j : Fin 3) : i = j ∨ ∃ t,
      (i = (horizontalHodgePair t).1 ∧ j = (horizontalHodgePair t).2) ∨
      (j = (horizontalHodgePair t).1 ∧ i = (horizontalHodgePair t).2) := by
    simpa only [Prod.ext_iff] using pair_cases i j
  have hleft (s k l : Fin 3) : R (horizontalHodgePair s).1 (horizontalHodgePair s).2 k l =
      A (horizontalHodgePair s).1 (horizontalHodgePair s).2 k l := by
    rcases hp l k with rfl | ⟨t, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · linarith only [hL (horizontalHodgePair s).1 (horizontalHodgePair s).2 l l,
        hAL (horizontalHodgePair s).1 (horizontalHodgePair s).2 l l]
    · exact hD s t
    · linarith only [hD s t, hL (horizontalHodgePair s).1 (horizontalHodgePair s).2
        (horizontalHodgePair t).1 (horizontalHodgePair t).2,
        hAL (horizontalHodgePair s).1 (horizontalHodgePair s).2
        (horizontalHodgePair t).1 (horizontalHodgePair t).2]
  funext i j k l
  change R i j k l = A i j k l
  rcases hp i j with rfl | ⟨t, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · linarith only [hF i i k l, hAF i i k l]
  · exact hleft t k l
  · linarith only [hleft t k l, hF (horizontalHodgePair t).2 (horizontalHodgePair t).1 k l,
      hAF (horizontalHodgePair t).2 (horizontalHodgePair t).1 k l]

/-- The horizontal part of the four-dimensional quadratic reaction is exactly Hamilton's
sectionally normalized three-dimensional reaction in a principal frame. -/
theorem horizontal_principal_curvature_reaction (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (μ : Fin 3 → ℝ)
    (hF : ∀ i j k l, R i j k l = -R j i k l)
    (hL : ∀ i j k l, R i j k l = -R i j l k)
    (hd : ∀ s t, R (horizontalHodgePair s).1 (horizontalHodgePair s).2
      (horizontalHodgePair t).2 (horizontalHodgePair t).1 = if s = t then μ s else 0) (t : Fin 3) :
    let (i,j) := horizontalHodgePair t
    solitonCurvatureReaction R i j j i = 2 * (μ t ^ 2 + μ i * μ j) := by
  rw [principal_array_unique R μ hF hL hd]
  fin_cases t <;>
    norm_num [solitonCurvatureReaction,solitonCurvatureB,principalCurvatureArray,principalArea,
      horizontalHodgePair,Fin.sum_univ_three] <;> ring

end RicciFlow.VolumeDichotomy
