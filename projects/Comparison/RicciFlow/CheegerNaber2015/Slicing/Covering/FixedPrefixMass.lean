/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.Covering.FixedBalls
import RicciFlow.CheegerNaber2015.Slicing.WedgeVolume

/-!
# Uniform lower mass for every prefix on a fixed-size recentered ball

Relative volume comparison gives the same volume ratio at every center.
A finite minimum of the wedge-comparison tolerances deals with all prefix
ranks at once.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

universe u

/-- For every positive prefix, the mass of its actual wedge on B_ρ(x) bounds
the original reference volume uniformly from below. -/
theorem exists_fixed_prefix_mass_lower_bound (hn : 0 < Module.finrank ℝ E) (k : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ τ c : ℝ, 0 < τ ∧ 0 < c ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (p : M),
      ricciBoundedBelowOn g (riemannianBallOf g p 3) (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) →
      ∀ (u : Fin k → M → ℝ) {δ : ℝ}, IsComponentSplittingOnBall g u p 2 δ → δ ≤ τ →
      ∀ x ∈ riemannianBallOf g p 1, ∀ j : Fin k,
        letI : MeasurableSpace M := borel M
        let μ := riemannianVolumeMeasure I M g
        ENNReal.ofReal c * μ (riemannianBallOf g p (3 / 2)) ≤
          μ.withDensity (fun y => ENNReal.ofReal (prefixDifferentialWedgeNorm g u j.succ y))
            (riemannianBallOf g x ρ) := by
  classical
  obtain ⟨D, hD, hratio⟩ := exists_slicing_fixed_ball_volume_ratio (I := I) hn hρ hρ1
  have hD0 := zero_lt_one.trans_le hD
  choose t ht _ hcomp using fun j : Fin (k + 1) =>
    exists_pos_splitting_wedge_mass_comparison.{u} (I := I) j.val hD
  let τ := Finset.univ.inf' Finset.univ_nonempty t
  have hτ : 0 < τ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => ht j
  let c := 1 / (2 * D)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcD : c * D = 1 / 2 := by dsimp [c]; field_simp
  refine ⟨τ, c, hτ, hc, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic u δ hu hδ x hx j
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure I M g
  let S := riemannianBallOf g x ρ
  let T := riemannianBallOf g p 2
  let U := riemannianBallOf g p (3 / 2)
  have hvol : μ T ≤ ENNReal.ofReal D * μ S := hratio M g hg p hRic x hx ρ le_rfl
  have hfin := (riemannianBall_volume_ne_zero_ne_top g hg x hρ).2
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hvol
  have hreal : μ.real T ≤ D * μ.real S := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal_mul _ _ hD0.le] using hr
  have hsub : S ⊆ T := by
    intro y hy
    have hsum := ENNReal.add_lt_add (show riemannianEDistOf g p x < ENNReal.ofReal 1 from hx)
      (show riemannianEDistOf g x y < ENNReal.ofReal ρ from hy)
    rw [← ENNReal.ofReal_add (by norm_num) hρ.le] at hsum
    exact (riemannianEDistOf_triangle g p x y).trans_lt (hsum.trans_le
      (ENNReal.ofReal_le_ofReal (by linarith : 1 + ρ ≤ 2)))
  let ℓ := j.succ
  let e : Fin ℓ.val ↪ Fin k := ⟨Fin.castLE (Nat.le_of_lt_succ ℓ.isLt),
    Fin.castLE_injective (Nat.le_of_lt_succ ℓ.isLt)⟩
  have he := hu.reindex e
  have hw := (hcomp ℓ M g (u ∘ e) p he (hδ.trans (Finset.inf'_le t (Finset.mem_univ ℓ)))
    S (isOpen_lt (continuous_riemannianEDist g x) continuous_const).measurableSet hsub hreal).1
  change ENNReal.ofReal c * μ U ≤ differentialWedgeMeasure g (u ∘ e) S
  calc
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal D * μ S) := mul_le_mul' le_rfl
      ((measure_mono (riemannianBallOf_mono g p (by norm_num : (3 / 2 : ℝ) ≤ 2))).trans hvol)
    _ = ENNReal.ofReal (1 / 2) * μ S := by rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, hcD]
    _ ≤ _ := hw

end DifferentialGeometry
