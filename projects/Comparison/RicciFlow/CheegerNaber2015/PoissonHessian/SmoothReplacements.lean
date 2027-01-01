/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.HarmonicRemainder
import RicciFlow.CheegerNaber2015.PoissonHessian.RescaledHarmonic

/-! # Smooth representatives of the interior harmonic comparisons -/

noncomputable section
open Set Manifold Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Tensor0SBundle Integral.Measure Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def smoothReplacementFactor (n : ℕ) := 4 * barrierFactor n

def smoothReplacementEnergy (n : ℕ) :=
  (1 + 4 * smoothReplacementFactor n) ^ 2 * subquadraticFactor n

/-- The comparison on the double ball has a global smooth representative on the closed inner
ball. It retains harmonicity, quadratic height, and a scale-independent mean Hessian error. -/
theorem exists_smooth_harmonic_comparison (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (x y : M) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1 / 8) (hfar : 12 * r ≤ (riemannianEDistOf g x y).toReal)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (f : compactlySupportedSmoothFunctions I M) (hbound : ∀ z, |f.val z| ≤ 1)
    (hΔ : ∀ z ∈ riemannianBallOf g x (2 * r), |laplacian (LeviCivita g) g f.val z| ≤ 1) :
    ∃ b : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ b ∧
      (∀ z ∈ riemannianBallOf g x r, laplacian (LeviCivita g) g b z = 0) ∧
      (∀ z ∈ riemannianBallOf g x r, |b z| ≤ 1) ∧
      (∀ z ∈ riemannianBallOf g x r,
        |b z - f.val z| ≤ smoothReplacementFactor (Module.finrank ℝ E) * r ^ 2) ∧
      (⨍ z in riemannianBallOf g x (r / 2),
        normSq0S g z 2 (hessTensorAt g (fun w => f.val w - b w) z)
        ∂riemannianVolumeMeasure I M g) ≤ smoothReplacementEnergy (Module.finrank ℝ E) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let S := riemannianBallOf g x r
  let U := riemannianBallOf g x (2 * r)
  let K := riemannianClosedBallOf g x r
  let A := smoothReplacementFactor (Module.finrank ℝ E)
  have hA : 0 < A := mul_pos (by norm_num) (barrierFactor_pos _)
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g x) continuous_const
  have hKU : K ⊆ U := fun z hz =>
    (show riemannianEDistOf g x z ≤ ENNReal.ofReal r from hz).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mpr (by linarith))
  have hSK : S ⊆ K := fun z hz => (show riemannianEDistOf g x z < ENNReal.ofReal r from hz).le
  obtain ⟨a,ha,hh,hb,he⟩ := exists_harmonic_uniform_approximation g hg hn x y
    (by linarith : 0 < 2*r) (by linarith) (by linarith) (fun z _ => hRic z) f hbound hΔ
  obtain ⟨b,hbs,hba⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
    (hg.closedEBall_isCompact x r).isClosed hU hKU ha
  have hbh (z : M) (hz : z ∈ S) : laplacian (LeviCivita g) g b z = 0 := by
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hbs.contMDiffAt
      (ha.contMDiffAt (hU.mem_nhds (hKU (hSK hz)))) (hba z (hSK hz))]
    exact hh z (hKU (hSK hz))
  have hbe (z : M) (hz : z ∈ S) : |b z - f.val z| ≤ A * r ^ 2 := by
    rw [(hba z (hSK hz)).self_of_nhds]
    exact (he z (hKU (hSK hz))).trans_eq (by dsimp [A,smoothReplacementFactor]; ring)
  refine ⟨b,hbs,hbh,fun z hz => ?_,hbe,?_⟩
  · rw [(hba z (hSK hz)).self_of_nhds]; exact hb z (hKU (hSK hz))
  · apply mean_hessian_energy_le_of_quadratic_height g hg hn x (by linarith) (by linarith)
      (by positivity : 0 < 1+4*A) (fun z _ => hRic z)
      (f.val.contMDiff.sub hbs).contMDiffOn
    · rw [show 2*(r/2) = r by ring]
      intro z hz
      rw [abs_sub_comm]
      exact (hbe z hz).trans (by nlinarith [sq_nonneg r])
    · rw [show 2*(r/2) = r by ring]
      intro z hz
      rw [laplacian_sub_at_of_contMDiffAt _ _ f.val.contMDiff.contMDiffAt hbs.contMDiffAt,
        hbh z hz,sub_zero]
      exact (hΔ z (hKU (hSK hz))).trans (by linarith)

end DifferentialGeometry.PoissonHessian
