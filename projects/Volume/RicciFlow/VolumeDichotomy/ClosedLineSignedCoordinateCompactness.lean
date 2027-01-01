/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineSignedChartSquareMass
import RicciFlow.Geometry.Measure.ChartMass

/-! # Smooth local limits of signed splitting coordinates

A common lower bound for the kernel times the coordinate volume density
on compact cylinders and a bound for the intrinsic weighted square mass
supply the supremum hypothesis of parabolic compactness. The extraction
retains convergence of all derivatives in every smooth chart.
-/
noncomputable section
open Set Metric Filter Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.LocalFlowLimitAdapter.Parabolic RicciFlow.Geometry.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M]

/-- A single strict extraction on this manifold chart gives a smooth caloric
limit and all local spacetime derivatives. The source fields may have either sign. -/
theorem closedLine_exists_smooth_signed_heat_limit (W : Opens M) [Nonempty W] [SigmaCompactSpace W]
    (θ : ℝ ≃ₜ ℝ) (hθ : ContDiff ℝ ∞ θ) (hθs : ContDiff ℝ ∞ θ.symm) {T : ℝ} (hT : 0 < T)
    (m : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) W) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) W)
    (hcoef : ParabolicCoefficientConvergence W T m g (fun _ _ _ => 0) (fun _ _ => 0))
    (f : ℕ → ℝ × M → ℝ) (w : ℕ → ℝ → W → ℝ)
    (hf : ∀ n, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (f n) ((θ ⁻¹' Ioo 0 T) ×ˢ (W : Set M)))
    (hPDE : ∀ n, ∀ t ∈ Ioo 0 T, ∀ x : W, HasDerivAt (fun s => f n (θ.symm s, x.val))
      (laplacian (LeviCivita (m n t)) (m n t) (fun y : W => f n (θ.symm t, y.val)) x) t)
    (hmass : ∀ a b : ℝ, 0 < a → a < b → b < T → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc a b, letI : MeasurableSpace W := borel W
        Measurable (w n t) ∧
        (∫⁻ x : W, ENNReal.ofReal (f n (θ.symm t, x.val) ^ 2 * w n t x)
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) W (m n t)) ≤ ENNReal.ofReal B)
    (hfloor : ∀ (p : W) (a b : ℝ), 0 < a → a < b → b < T →
      ∀ C : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))), IsCompact C →
        C ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target →
      ∃ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ y ∈ C,
        δ ≤ w n t ((extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm y)) *
          chartDensityOnE (m n t) p ((toEuclidean (E := E)).symm y)) :
    let D := (θ ⁻¹' Ioo 0 T) ×ˢ (W : Set M)
    ∃ (σ : ℕ → ℕ) (v : ℝ × M → ℝ), StrictMono σ ∧ ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ v D ∧
      TendstoLocallyUniformlyOn (fun n => f (σ n)) v atTop D ∧
      (∀ c : OpenPartialHomeomorph (ℝ × M) (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓘(ℝ).prod 𝓘(ℝ, E))
          ∞ c.symm c.target → MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D)
            (fun n z => f (σ n) (c.symm z)) (fun z => v (c.symm z))) ∧
      ∀ t ∈ Ioo 0 T, ∀ x : W, HasDerivAt (fun s => v (θ.symm s, x.val))
        (laplacian (LeviCivita (g t)) (g t) (fun y : W => v (θ.symm t, y.val)) x) t := by
  intro D
  have H := exists_smooth_limit_of_parabolic_family W θ hθ hθs hT hcoef f hf
    (fun n t ht x => by simpa only [zero_mul, add_zero] using hPDE n t ht x)
  have hbound (p : W) {a₀ a b R r : ℝ} (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ha₀ : 0 < a₀) (ha₀a : a₀ < a) (hab : a < b) (hb : b < T) (hR : 0 < R) (hR1 : R ≤ 1)
      (hrR : r < R) (hball : closedBall x₀ R ⊆
        (toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) :
      ∃ A : ℝ≥0, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ y ∈ closedBall x₀ r,
        |f n ((timeSpacetimeChart 𝓘(ℝ, E) θ W p).symm (t, y))| ≤ A := by
    obtain ⟨B, hB, hB'⟩ := hmass a₀ b ha₀ (ha₀a.trans hab) hb
    obtain ⟨δ, hδ, hδ'⟩ := hfloor p a₀ b ha₀ (ha₀a.trans hab) hb _ (isCompact_closedBall x₀ R) hball
    let c := extChartAt 𝓘(ℝ, E) p
    let κ (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := (toEuclidean (E := E)).symm y
    have hKt : toEuclidean ⁻¹' closedBall x₀ R ⊆ c.target := by
      intro x hx
      have hy := hball hx
      change (toEuclidean (E := E)).symm (toEuclidean x) ∈ c.target at hy
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy
    apply closedLine_exists_eventual_bound_from_chart_square_mass hθs hcoef f hf hPDE p x₀
      ha₀ ha₀a hab hb hR hR1 hrR hball
      (fun n t y => w n t (c.symm (κ y)) * chartDensityOnE (m n t) p (κ y)) hδ hB
      (hδ'.mono fun n hn t ht y hy => hn t ht y (ball_subset_closedBall hy))
    filter_upwards [hB'] with n hn t ht
    let : MeasurableSpace W := borel W
    let : BorelSpace W := ⟨rfl⟩
    have htime : θ.symm t ∈ θ ⁻¹' Ioo 0 T := by
      change θ (θ.symm t) ∈ Ioo 0 T
      rw [θ.apply_symm_apply]
      exact ⟨ha₀.trans_le ht.1, ht.2.trans_lt hb⟩
    have hsm := (hf n).comp_contMDiff (contMDiff_const.prodMk contMDiff_subtype_val)
      (fun x : W => show (θ.symm t, x.val) ∈ D from ⟨htime, x.2⟩)
    have hchart := lintegral_euclidean_chartDensity_le (m n t) p (isCompact_closedBall x₀ R)
      hKt ball_subset_closedBall (fun x => f n (θ.symm t, x.val) ^ 2 * w n t x)
      ((hsm.continuous.measurable.pow_const 2).mul (hn t ht).1)
    simpa only [timeSpacetimeChart_symm_apply, c, κ, mul_assoc] using hchart.trans (hn t ht).2
  obtain ⟨σ, v, hσ, hv, hc, _, hjet, heq, _⟩ := H hbound
  exact ⟨σ, v, hσ, hv, hc, hjet, fun t ht x => by simpa only [zero_mul, add_zero] using heq t ht x⟩

end RicciFlow.VolumeDichotomy
