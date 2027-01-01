/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.WedgeVolume
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalDoubling
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Uniform wedge/volume comparison on concentric balls, including B_{3/2}(p) inside B_2(p). -/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Integral.Measure Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

universe u

/-- The wedge density and ordinary volume are quantitatively comparable on
all concentric inner balls of at least half the splitting radius, up to
radius two. The underlying volume ratio follows from the local Ricci bound. -/
theorem exists_pos_wedge_measure_comparable_on_half_balls (hn : 2 ≤ Module.finrank ℝ E) (k : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
        (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g)
        (p : M) (u : Fin k → M → ℝ) {R r ε : ℝ},
        0 < r → r ≤ R → R ≤ 2 * r → R ≤ 2 →
        ricciBoundedBelowOn g (riemannianBallOf g p R) (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) →
        IsComponentSplittingOnBall g u p R ε → ε ≤ τ →
        let S := riemannianBallOf g p r
        let μ := riemannianVolumeMeasure I M g
        ENNReal.ofReal (1 / 2) * μ S ≤ differentialWedgeMeasure g u S ∧
          differentialWedgeMeasure g u S ≤ ENNReal.ofReal (3 / 2) * μ S := by
  let n := Module.finrank ℝ E
  let a := ((n - 1 : ℕ) : ℝ)
  let D := max 1 (doublingConstant n (4 * a))
  have hD : 1 ≤ D := le_max_left _ _
  obtain ⟨τ, hτ, hτ1, hcomp⟩ := exists_pos_splitting_wedge_mass_comparison (I := I) k hD
  refine ⟨τ, hτ, hτ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p u R r ε hr hrR hRr hR hRic h hε
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let S := riemannianBallOf g p r
  let T := riemannianBallOf g p R
  let μ := riemannianVolumeMeasure I M g
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hR2 := (sq_le_sq₀ (hr.trans_le hrR).le (by norm_num : (0 : ℝ) ≤ 2)).mpr hR
  have hconst : -(4 * a) / R ^ 2 ≤ -a := by
    apply (div_le_iff₀ (sq_pos_of_pos (hr.trans_le hrR))).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hR2 ha]
  have hR' : ricciBoundedBelowOn g T (-(4 * a) / R ^ 2) := fun y hy w =>
    (mul_le_mul_of_nonneg_right hconst (metric_inner_self_nonneg g y w)).trans (hRic y hy w)
  have hvol : μ T ≤ ENNReal.ofReal D * μ S :=
    (riemannianBallOf_volume_doubling g hg p hn (by positivity : 0 ≤ 4 * a) hr hrR hRr hR').trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)
  have hfin := (riemannianBall_volume_ne_zero_ne_top g hg p hr).2
  have hrho := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hvol
  have hratio : μ.real T ≤ D * μ.real S := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal_mul _ _ (zero_le_one.trans hD)] using hrho
  have hS : IsOpen S := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  exact hcomp M g u p h hε S hS.measurableSet (riemannianBallOf_mono g p hrR) hratio

end DifferentialGeometry
