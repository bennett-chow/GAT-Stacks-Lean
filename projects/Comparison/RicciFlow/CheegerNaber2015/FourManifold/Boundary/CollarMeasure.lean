/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FlatAnnulus.EuclideanBalls
import RicciFlow.CheegerNaber2015.PoissonHessian.ChartMeasure

/-! # Uniform change of variables on a finite orthogonal quotient collar -/

noncomputable section
open Set Metric Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open HarmonicRadius Integral.Measure
variable {n : ℕ}
local notation "E" => Coordinates n

/-- Closed collar in the Euclidean covering space of a flat model annulus. -/
def coordinateCollar (n : ℕ) (a b : ℝ) : Set (Coordinates n) := {z | ‖z‖ ∈ Icc a b}

theorem isCompact_coordinateCollar (a b : ℝ) : IsCompact (coordinateCollar n a b) :=
  (isCompact_closedBall (0:E) b).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    (fun _ hz => mem_closedBall_zero_iff.mpr hz.2)

/-- A finite list of patches fixed before the group and the manifold are chosen. On each
patch the flat quotient projection is injective for every group of order at most N. -/
theorem exists_coordinateCollar_patches (a b : ℝ) (ha : 0 < a) (N : ℕ) (hN : 0 < N) :
    ∃ T : Finset E, (↑T : Set E) ⊆ coordinateCollar n a b ∧
      coordinateCollar n a b ⊆ ⋃ x ∈ T, ball x (a/(4*(N:ℝ))) := by
  have hr : 0 < a/(4*(N:ℝ)) := by positivity
  obtain ⟨S,hS,hfin,hcov⟩ := finite_cover_balls_of_compact (isCompact_coordinateCollar a b) hr
  exact ⟨hfin.toFinset,by simpa using hS,by simpa using hcov⟩

variable {M : Type*} [TopologicalSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An elliptic lift with quotient fibers pulls back nonnegative collar integrals with a
uniform multiplicity bound. The bound is independent of the group, ambient metric and map. -/
theorem exists_collar_lintegral_bound (n N : ℕ) (hN : 0 < N) (a b : ℝ) (ha : 0 < a) :
    ∃ P : ℕ, ∀ (Γ : Subgroup ((Coordinates n) ≃ₗᵢ[ℝ] (Coordinates n))) [Fintype Γ],
    (∀ A : Γ, A ≠ 1 → ∀ x : Coordinates n, A.val x = x → x = 0) → Fintype.card Γ ≤ N →
    ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (φ : Coordinates n → M) (U : Set (Coordinates n)) (m L : ℝ),
      IsOpen U → coordinateCollar n a b ⊆ U → ContMDiffOn (𝓡 n) (𝓡 n) 1 φ U →
      IsUniformlyEllipticOn g φ U m L →
      (∀ y ∈ U, ∀ z ∈ U, φ y = φ z → orbitProjection Γ y = orbitProjection Γ z) →
      ∀ F : M → ℝ≥0∞, Measurable F →
      ENNReal.ofReal (m^n) * (∫⁻ z in coordinateCollar n a b, F (φ z)) ≤
        (P : ℝ≥0∞) * ∫⁻ y in φ '' coordinateCollar n a b,
          F y ∂riemannianVolumeMeasure (𝓡 n) M g := by
  classical
  obtain ⟨T,hT,hcov⟩ := exists_coordinateCollar_patches (n := n) a b ha N hN
  refine ⟨T.card,?_⟩
  intro Γ _ hfree hcard M _ _ _ _ _ g φ U m L hU hKU hφ he hfib F hF
  let K := coordinateCollar n a b
  let ρ := a/(4*(N:ℝ))
  let A (x : Coordinates n) := K ∩ ball x ρ
  let ν := (volume : Measure (Coordinates n)).withDensity fun z => F (φ z)
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  have hK : MeasurableSet K := continuous_norm.measurable measurableSet_Icc
  have hA (x : Coordinates n) : MeasurableSet (A x) := hK.inter measurableSet_ball
  have hcover : K ⊆ ⋃ x ∈ T, A x := by
    intro z hz
    obtain ⟨x,hx,hz'⟩ := mem_iUnion₂.mp (hcov hz)
    exact mem_iUnion₂.mpr ⟨x,hx,hz,hz'⟩
  have hpatch (x : Coordinates n) (hx : x ∈ T) :
      ENNReal.ofReal (m^n) * ν (A x) ≤ ∫⁻ y in φ '' K, F y ∂μ := by
    have hr : 4*ρ*(Fintype.card Γ : ℝ) ≤ ‖x‖ := by
      have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
      have hc : (Fintype.card Γ : ℝ) ≤ N := by exact_mod_cast hcard
      calc
        _ ≤ 4*ρ*(N:ℝ) := by gcongr
        _ = a := by dsimp only [ρ]; field_simp
        _ ≤ ‖x‖ := (hT hx).1
    have inj : InjOn φ (A x) := by
      intro y hy z hz h
      have hp := hfib y (hKU hy.1) z (hKU hz.1) h
      have hd := dist_orbitProjection_eq_on_closedBall Γ hfree hr
        (ball_subset_closedBall hy.2) (ball_subset_closedBall hz.2)
      exact dist_eq_zero.mp (by rw [← hd,hp,dist_self])
    rw [show ν (A x) = ∫⁻ z in A x, F (φ z) from withDensity_apply _ (hA x)]
    exact (PoissonHessian.chart_lintegral_bounds he hU (hA x)
      (fun _ hz => hKU hz.1) hφ inj F hF.aemeasurable).1.trans
      (lintegral_mono_set (image_mono inter_subset_left))
  rw [show (∫⁻ z in coordinateCollar n a b, F (φ z)) = ν K from
    (withDensity_apply _ hK).symm]
  calc
    _ ≤ ENNReal.ofReal (m^n) * ∑ x ∈ T, ν (A x) :=
      mul_le_mul' le_rfl ((measure_mono hcover).trans (measure_biUnion_finset_le _ _))
    _ = ∑ x ∈ T, ENNReal.ofReal (m^n) * ν (A x) := Finset.mul_sum ..
    _ ≤ ∑ _x ∈ T, ∫⁻ y in φ '' K, F y ∂μ := Finset.sum_le_sum hpatch
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

end DifferentialGeometry.FourManifold
