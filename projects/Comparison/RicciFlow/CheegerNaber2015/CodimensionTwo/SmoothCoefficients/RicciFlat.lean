import RicciFlow.CheegerNaber2015.CodimensionTwo.SmoothCoefficients.Connection
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Weak Ricci-flatness is the native pointwise Ricci equation for a smooth coefficient metric. -/
noncomputable section
open Manifold Set Metric Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Curvature Tensor.Coordinates

variable {n : ℕ} {s r : ℝ} {G : C(coordinateBall n r, MetricCoefficients n)}
  {hsr : s ≤ r} {g : SmoothRiemannianMetric (𝓡 n) (coordinateBall n s)}

private theorem contDiffOn_parameterRicci {Γ : ConnectionField n} {U : Set (Coordinates n)}
    (hU : IsOpen U) (hΓ : ∀ i j k, ContDiffOn ℝ ∞ (Γ i j k) U) (i k : ModelIndex n) :
    ContDiffOn ℝ ∞ (parameterRicci Γ i k) U := by
  apply ContDiffOn.sum
  intro j _
  exact ((contDiffOn_partialDeriv hU (hΓ i k j) j).sub
    (contDiffOn_partialDeriv hU (hΓ i j j) k)).add
    (ContDiffOn.sum fun l _ => ((hΓ j l j).mul (hΓ i k l)).sub ((hΓ k l j).mul (hΓ i j l)))

/-- Smooth limit coefficients turn the test-function Ricci identity into vanishing of
the full native Ricci tensor, including mixed components. -/
theorem IsCoefficientMetric.ricciTensor_eq_zero (hg : IsCoefficientMetric G hsr g)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (limitEntry G i j) (ball 0 s)) (hW : IsWeaklyRicciFlat G)
    (z : coordinateBall n s) : ricciTensor g z = 0 := by
  have hΓ (i j k) : ContDiffOn ℝ ∞ (limitConnection G i j k) (ball 0 s) :=
    contDiffOn_parameterChristoffel isOpen_ball hQ hg.contDiffOn_inverse i j k
  have hcomp (i k : ModelIndex n) : ricciTensor g z (modelBasis n i) (modelBasis n k) = 0 := by
    rw [← hg.parameterRicci_eq]
    let f := parameterRicci (limitConnection G) i k
    let R := (s - dist (z : Coordinates n) 0) / 2
    have hR : 0 < R := by
      have hz : dist (z : Coordinates n) 0 < s := z.property
      dsimp [R]; linarith
    let V := ball (z : Coordinates n) R
    let K := closedBall (z : Coordinates n) R
    have hV : IsOpen V := isOpen_ball
    have hK : IsCompact K := isCompact_closedBall _ _
    have hVK : V ⊆ K := ball_subset_closedBall
    have hKs : K ⊆ ball 0 s := by
      intro x hx
      change dist x 0 < s
      have hh : dist x (z : Coordinates n) ≤ R := hx
      have hz : dist (z : Coordinates n) 0 < s := z.property
      dsimp only [R] at hh
      linarith [dist_triangle x (z : Coordinates n) 0]
    have hF : ContinuousOn f V := (contDiffOn_parameterRicci isOpen_ball hΓ i k).continuousOn.mono
      (hVK.trans hKs)
    have hAE : ∀ᵐ x ∂volume, x ∈ V → f x = 0 := by
      apply hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hF.locallyIntegrableOn hV.measurableSet)
      intro ψ hψ hψc hψV
      have hh := hW V K hV hK hVK (hKs.trans (ball_subset_ball hsr)) i k ψ hψ hψc hψV
      rw [weakRicciPairing_eq_integral isOpen_ball hV hK hVK hKs hΓ hψ hψc hψV] at hh
      change (∫ x, ψ x * f x) = 0
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)]
      · exact hh
      · intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hψV hs)), zero_mul]
    have hpoint : EqOn f (fun _ => (0 : ℝ)) V :=
      Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hV.measurableSet).mpr hAE)
        hV hF continuousOn_const
    exact hpoint (mem_ball_self hR)
  let b := modelBasis n
  have hrow (i : ModelIndex n) : (ricciTensor g z) (b i) = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro j
    exact hcomp i j
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  exact hrow

/-- Native smooth Ricci-flat metric on a smaller parameter disk, with its intrinsic
distances exactly equal to the length distances of the limiting chart coefficients. -/
theorem exists_ricciFlat_coefficientMetric (hsr : s ≤ r)
    (hS : ∀ z v w, G z v w = G z w v) (hP : ∀ z v, v ≠ 0 → 0 < G z v v)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (limitEntry G i j) (ball 0 s)) (hW : IsWeaklyRicciFlat G) :
    ∃ g, IsCoefficientMetric G hsr g ∧ (∀ z, ricciTensor g z = 0) ∧
      ∀ z w, riemannianEDistOf g z w = coefficientEDist G hsr z w := by
  obtain ⟨g, hg⟩ := exists_coefficientMetric G hsr hS hP hQ
  exact ⟨g, hg, hg.ricciTensor_eq_zero hQ hW, hg.riemannianEDistOf_eq⟩

end DifferentialGeometry.HarmonicRadius
