import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularMarks.Scaled
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Finite compactly supported real observations recording angular position and radial height. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

def angularObservationCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (8*(t-1)) * Real.smoothTransition (8*(15/8-t))

theorem contDiff_angularObservationCutoff : ContDiff ℝ ∞ angularObservationCutoff := by
  unfold angularObservationCutoff
  fun_prop (disch := exact Real.smoothTransition.contDiff)

theorem angularObservationCutoff_middle {t : ℝ} (h : t ∈ Icc (9 / 8 : ℝ) (7 / 4)) :
    angularObservationCutoff t = 1 := by
  rw [angularObservationCutoff,
    Real.smoothTransition.one_of_one_le (show 1 ≤ 8*(t-1) by linarith [h.1]),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 8*(15/8-t) by linarith [h.2]),mul_one]

theorem angularObservationCutoff_support :
    support angularObservationCutoff ⊆ Icc (1 : ℝ) (15 / 8) := by
  intro t ht
  constructor
  · by_contra! hn
    exact ht (by rw [angularObservationCutoff,Real.smoothTransition.zero_of_nonpos
      (show 8*(t-1) ≤ 0 by linarith),zero_mul])
  · by_contra! hn
    exact ht (by rw [angularObservationCutoff,Real.smoothTransition.zero_of_nonpos
      (show 8*(15/8-t) ≤ 0 by linarith),mul_zero])

/-- The scalar observations are the radial mark and the finitely many coordinates of
an actual smooth angular embedding, all cut off within the original quotient shell. -/
def angularObservationRow {n : ℕ} {Q : RoundSphereQuotient V 3} (W : Q.Q → Euc n)
    (i : Option (Fin n)) (z : positiveRadius × Q.Q) : ℝ :=
  angularObservationCutoff z.1.val * match i with
    | none => z.1.val
    | some j => W z.2 j

theorem angularObservationRow_smooth {n : ℕ} {Q : RoundSphereQuotient V 3} {W : Q.Q → Euc n}
    (hW : ContMDiff (𝓡 3) (𝓡 n) ∞ W) (i : Option (Fin n)) :
    ContMDiff J 𝓘(ℝ) ∞ (angularObservationRow W i) := by
  have hrad : ContMDiff J 𝓘(ℝ) ∞ (fun z : positiveRadius × Q.Q => z.1.val) :=
    contMDiff_subtype_val.comp contMDiff_fst
  have hχ := contDiff_angularObservationCutoff.contMDiff.comp hrad
  cases i with
  | none => exact hχ.mul hrad
  | some j =>
    exact hχ.mul ((EuclideanSpace.proj j : Euc n →L[ℝ] ℝ).contDiff.contMDiff.comp
      (hW.comp contMDiff_snd))

theorem angularObservationRow_support {n : ℕ} {Q : RoundSphereQuotient V 3} (W : Q.Q → Euc n)
    (i : Option (Fin n)) : support (angularObservationRow W i) ⊆ roundShell Q 1 (15 / 8) := by
  intro z hz
  apply angularObservationCutoff_support
  exact fun h => hz (by unfold angularObservationRow; rw [h,zero_mul])

/-- On the common middle annulus the real observations distinguish both the radius and
the true quotient angle. -/
theorem eq_of_angularObservationRows_eq {n : ℕ} {Q : RoundSphereQuotient V 3} {W : Q.Q → Euc n}
    (hi : Injective W) {x y : positiveRadius × Q.Q}
    (hx : x ∈ roundShell Q (9 / 8) (7 / 4)) (hy : y ∈ roundShell Q (9 / 8) (7 / 4))
    (h : ∀ i, angularObservationRow W i x = angularObservationRow W i y) : x = y := by
  have hr := h none
  simp only [angularObservationRow,angularObservationCutoff_middle hx,
    angularObservationCutoff_middle hy,one_mul] at hr
  refine Prod.ext (Subtype.ext hr) (hi ?_)
  ext j
  simpa only [angularObservationRow,angularObservationCutoff_middle hx,
    angularObservationCutoff_middle hy,one_mul] using h (some j)

end DifferentialGeometry.FourManifold
