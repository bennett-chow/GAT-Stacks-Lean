/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.CoverageConstants.InnerImage
import RicciFlow.CheegerNaber2015.Slicing.CoverageConstants.Radii
import RicciFlow.CheegerNaber2015.Slicing.Covering.FixedBalls
import RicciFlow.CheegerNaber2015.Slicing.Covering.SlicingTheorem

/-! Choice of tolerance for the centered Euclidean image coverage in (1.34). -/

noncomputable section

open Bundle Manifold Set Metric MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Riemannian Integral.Measure Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers

universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- The outer quantified estimate in (1.34). The metric and map are chosen
after the uniform splitting tolerance. The directional error constant is chosen
after θ; in particular it may deteriorate as θ tends to zero. -/
theorem exists_image_coverage_tolerance_of_fixed_directions (n k : ℕ) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ ∀ C : ℝ, 0 < C →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (Eucl n) M) (_ : RiemannianMetricComplete g)
      (p : M) (u : Fin k → M → ℝ) {d : ℝ},
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * d) → IsComponentSplittingOnBall g u p 2 d →
      d ≤ δ → HasFixedDirectionImageBound g p u θ d C →
      volume (ball (euclideanTuple u p) 1 \ euclideanTuple u '' riemannianBallOf g p 1) <
        ENNReal.ofReal ε := by
  obtain ⟨ρ, hρ, hρ1, hann⟩ := exists_slicing_target_radius k (half_pos hε)
  obtain ⟨τ, θ, a, hτ, hτ1, hθ, hθh, _, ha1, hvis, hspeed⟩ :=
    exists_slicing_direction_radii hρ hρ1 (one_le_slicingMapOscillationConstant k)
  have hdim : Module.finrank ℝ (Euc n) = n := by simp
  have hn' : 0 < Module.finrank ℝ (Euc n) := by rwa [hdim]
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨hn'.ne'⟩
  obtain ⟨D, hD, hratio⟩ := exists_slicing_fixed_ball_volume_ratio (I := Eucl n) hn' hτ hτ1.le
  let V := volume.real (ball (0 : Euc k) 1)
  have hV : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : Euc k) zero_lt_one).ne' measure_ball_lt_top.ne
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  refine ⟨θ, hθ, hθh, fun C hC => ?_⟩
  let δ := min 1 ((ε / 2) / (V * C * D))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p u d hRic hu hd hfix
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (Eucl n) M g
  let A := riemannianBallOf g p τ
  let U := riemannianBallOf g p 2
  let f := euclideanTuple u
  let B := riemannianBallOf g p 1
  let S := ball (f p) ρ \ f '' B
  have hlocal : ricciBoundedBelowOn g (riemannianBallOf g p 3)
      (-((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ)) := by
    rw [hdim]
    intro y _ w
    apply le_trans _ (hRic y w)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g y w)
    have hh := mul_le_mul_of_nonneg_left (hd.trans hδ1)
      (Nat.cast_nonneg (n - 1) : 0 ≤ ((n - 1 : ℕ) : ℝ))
    linarith
  have hpp : p ∈ B := by
    change riemannianEDistOf g p p < ENNReal.ofReal 1
    rw [riemannianEDistOf_self]
    norm_num
  have hm : μ U ≤ ENNReal.ofReal D * μ A := hratio M g hg p hlocal p hpp τ le_rfl
  have hAf := riemannianBall_volume_ne_zero_ne_top g hg p hτ
  have hinner := hu.inner_image_deficit_of_fixed_directions hg (hd.trans hδ1) hfix
    hτ hτ1 hθ ha1 hvis hspeed
  have small : V * C * D * d ≤ ε / 2 := by
    have hh := (le_div_iff₀ (show 0 < V * C * D by positivity)).mp
      (hd.trans (min_le_right _ _ : δ ≤ (ε / 2) / (V * C * D)))
    linarith
  have hcoef : volume (ball (0 : Euc k) 1) * (ENNReal.ofReal (C * d) * ENNReal.ofReal D) ≤
      ENNReal.ofReal (ε / 2) := by
    rw [show volume (ball (0 : Euc k) 1) = ENNReal.ofReal V from
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm,
      ← ENNReal.ofReal_mul (mul_nonneg hC.le hu.tolerance_pos.le), ← ENNReal.ofReal_mul hV.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hS : volume S ≤ ENNReal.ofReal (ε / 2) := by
    apply (ENNReal.mul_le_mul_iff_left hAf.1 hAf.2).mp
    calc
      _ = μ A * volume S := mul_comm _ _
      _ ≤ _ := hinner
      _ ≤ volume (ball (0 : Euc k) 1) * (ENNReal.ofReal (C * d) * (ENNReal.ofReal D * μ A)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hm)
      _ = _ := by dsimp [A, μ]; simp only [mul_assoc]
      _ ≤ _ := mul_le_mul' hcoef le_rfl
  have hset : ball (f p) 1 \ f '' B ⊆ S ∪ (ball (f p) 1 \ ball (f p) ρ) := by
    intro y hy
    by_cases h : y ∈ ball (f p) ρ
    · exact Or.inl ⟨h, hy.2⟩
    · exact Or.inr ⟨hy.1, h⟩
  apply (measure_mono hset).trans_lt
  apply (measure_union_le _ _).trans_lt
  apply (add_le_add hS le_rfl).trans_lt
  have he := ENNReal.add_lt_add_left (a := ENNReal.ofReal (ε / 2)) ENNReal.ofReal_ne_top
    (hann (f p))
  rwa [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves] at he

/-- The full slicing conclusion from a fixed-direction mass estimate at one
matrix tolerance. The only flow-dependent input is the original local estimate;
the target deficit and exceptional-set estimates are derived inside. -/
theorem exists_slicing_good_fibers_of_fixed_directions (n : ℕ) (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ ∀ C : ℝ, 0 < C →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (Eucl n) M) (_ : RiemannianMetricComplete g)
      (p : M) (u : Fin (n - 2) → M → ℝ) {d : ℝ},
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * d) → IsComponentSplittingOnBall g u p 2 d →
      d ≤ δ → HasFixedDirectionImageBound g p u θ d C → ∃ G, IsSlicingGoodValueSet g p u ε G := by
  obtain ⟨θ, hθ, hθh, hcov⟩ := exists_image_coverage_tolerance_of_fixed_directions.{u}
    n (n - 2) (by omega) (half_pos hε)
  obtain ⟨d₀, hd₀, hd₀1, hgood⟩ := exists_slicing_good_fibers_of_image_coverage.{u} n hn hε
  refine ⟨θ, hθ, hθh, fun C hC => ?_⟩
  obtain ⟨d₁, hd₁, _, h₁⟩ := hcov C hC
  refine ⟨min d₀ d₁, lt_min hd₀ hd₁, (min_le_left _ _).trans hd₀1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p u d hRic hu hd hfix
  apply hgood M g hg p u hRic hu (hd.trans (min_le_left _ _))
  exact h₁ M g hg p u hRic hu (hd.trans (min_le_right _ _)) hfix

end DifferentialGeometry
