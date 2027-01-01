import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.CoefficientDistances
import DifferentialGeometry.Geometry.Metric.Construction.OpenCoefficients

/-! The smooth native metric of a limit coefficient field on an open parameter ball. -/
noncomputable section
open Manifold Set Metric Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Tensor.Coordinates

variable {n : ℕ} {s r : ℝ}

/-- A smooth intrinsic metric realizes the prescribed limiting bilinear forms on the
parameter disk of radius s. -/
def IsCoefficientMetric (G : C(coordinateBall n r, MetricCoefficients n)) (hsr : s ≤ r)
    (g : SmoothRiemannianMetric (𝓡 n) (coordinateBall n s)) : Prop :=
  ∀ (z : coordinateBall n s) v w, g.inner z v w = G ⟨z, ball_subset_ball hsr z.property⟩ v w

private theorem contDiffOn_clm_of_components {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set V} {f : V → Coordinates n →L[ℝ] F}
    (h : ∀ i, ContDiffOn ℝ ∞ (fun x => f x (modelBasis n i)) U) : ContDiffOn ℝ ∞ f U := by
  let b := modelBasis n
  let e : (Coordinates n →L[ℝ] F) ≃L[ℝ] (ModelIndex n → F) :=
    (b.equivFunL.arrowCongr (ContinuousLinearEquiv.refl ℝ F)).trans (ContinuousLinearEquiv.piRing _)
  have he (A : Coordinates n →L[ℝ] F) (i : ModelIndex n) : e A i = A (b i) := by
    change A (b.equivFunL.symm (Pi.single i 1)) = A (b i)
    congr 1
    change b.equivFun.symm (Pi.single i 1) = b i
    simp
  have hh : ContDiffOn ℝ ∞ (fun x => e (f x)) U :=
    contDiffOn_pi.mpr fun i => by simpa only [he] using h i
  exact (e.symm.contDiff.comp_contDiffOn hh).congr fun _ _ => (e.symm_apply_apply _).symm

/-- Smooth scalar entries and positive definiteness give a genuine smooth Riemannian
metric, with no ambient manifold or extension across the boundary needed. -/
theorem exists_coefficientMetric (G : C(coordinateBall n r, MetricCoefficients n)) (hsr : s ≤ r)
    (hS : ∀ z v w, G z v w = G z w v)
    (hP : ∀ z v, v ≠ 0 → 0 < G z v v)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (limitEntry G i j) (ball 0 s)) :
    ∃ g, IsCoefficientMetric G hsr g := by
  classical
  let B (x : Coordinates n) : MetricCoefficients n :=
    if hx : x ∈ ball 0 r then G ⟨x, hx⟩ else 0
  have hB (x : Coordinates n) (hx : x ∈ ball 0 s) : B x = G ⟨x, ball_subset_ball hsr hx⟩ :=
    dite_eq_left _
  have hsm : ContDiffOn ℝ ∞ B (ball 0 s) := by
    apply contDiffOn_clm_of_components
    intro i
    apply contDiffOn_clm_of_components
    intro j
    apply (hQ i j).congr
    intro x hx
    rw [hB x hx]
    exact (parameterScalar_apply (fun z => G z (modelBasis n i) (modelBasis n j))
      ⟨x, ball_subset_ball hsr hx⟩).symm
  obtain ⟨g, hg⟩ := exists_smoothMetric_of_contDiffOn_bilinearField (coordinateBall n s) B
    (fun x hx v w => by rw [hB x hx]; exact hS _ _ _)
    (fun x hx v hv => by rw [hB x hx]; exact hP _ _ hv) hsm
  exact ⟨g, fun z v w => (hg z v w).trans (by rw [hB z z.property])⟩

theorem IsCoefficientMetric.riemannianEDistOf_eq {G : C(coordinateBall n r, MetricCoefficients n)}
    {hsr : s ≤ r} {g : SmoothRiemannianMetric (𝓡 n) (coordinateBall n s)}
    (hg : IsCoefficientMetric G hsr g) (z w : coordinateBall n s) :
    riemannianEDistOf g z w = coefficientEDist G hsr z w := by
  rw [← quadraticLengthEDist_inner]
  apply congrArg (fun Q => quadraticLengthEDist (𝓡 n) Q z w)
  funext x v
  exact hg x v v

end DifferentialGeometry.HarmonicRadius
