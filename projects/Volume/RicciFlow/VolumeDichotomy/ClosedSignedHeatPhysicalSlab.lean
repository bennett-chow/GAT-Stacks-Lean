/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineSignedCoordinateCompactness
import RicciFlow.VolumeDichotomy.ClosedForwardHeatLocalLimit
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.CoordinateDensity

/-! # Signed heat-coordinate compactness on a physical Ricci-flow time slab

Smooth spatial metric convergence and the Ricci flow equations give all
parabolic coefficient jets. The metric volume factors are uniformly positive
on compact coordinate cylinders. Only the lower bound for the original
kernel density, and the intrinsic weighted second moment, enter the estimate.
-/
noncomputable section
open Set Metric Filter Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.LocalFlowLimitAdapter.Parabolic RicciFlow.Geometry.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Geometry.Flow.Compactness
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M]

/-- Smooth signed caloric limits on each regular Ricci-flow comparison slab,
with all local spacetime derivatives on the same extracted subsequence. -/
theorem closedLine_smooth_signed_limit_on_ricci_slab
    (W : Opens M) [Nonempty W] [SigmaCompactSpace W]
    {l h : ℝ} (hl : l < h)
    (m : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) W) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) W)
    (hm : ∀ n, IsSolutionOn
      ({ base.metric := m n } : SolutionOn (RealTimeInterval.closed l h hl.le)))
    (hg : IsSolutionOn ({ base.metric := g } : SolutionOn (RealTimeInterval.closed l h hl.le)))
    (R : SmoothRiemannianMetric 𝓘(ℝ, E) W)
    (hconv : ∀ C : Set W, IsCompact C → ∀ d : ℕ, ∀ η : ℝ, 0 < η →
      ∃ A : ℕ, ∀ n ≥ A, ∀ t ∈ Icc l h, metricDerivNormSupOn C d (m n t) (g t) R < η)
    (f : ℕ → ℝ × M → ℝ) (w : ℕ → ℝ → W → ℝ)
    (hf : ∀ n, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (f n) (Ioo l h ×ˢ (W : Set M)))
    (hPDE : ∀ n, ∀ t ∈ Ioo l h, ∀ x : W, HasDerivAt (fun s => f n (s, x.val))
      (laplacian (LeviCivita (m n t)) (m n t) (fun y : W => f n (t, y.val)) x) t)
    (hmass : ∀ a b : ℝ, l < a → a < b → b < h → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc a b, letI : MeasurableSpace W := borel W
        Measurable (w n t) ∧ (∫⁻ x : W, ENNReal.ofReal (f n (t, x.val) ^ 2 * w n t x)
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) W (m n t)) ≤ ENNReal.ofReal B)
    (hfloor : ∀ a b : ℝ, l < a → a < b → b < h → ∀ C : Set W, IsCompact C →
      ∃ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ y ∈ C, δ ≤ w n t y) :
    let D := Ioo l h ×ˢ (W : Set M)
    ∃ (σ : ℕ → ℕ) (v : ℝ × M → ℝ), StrictMono σ ∧ ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ v D ∧
      TendstoLocallyUniformlyOn (fun n => f (σ n)) v atTop D ∧
      (∀ c : OpenPartialHomeomorph (ℝ × M) (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓘(ℝ).prod 𝓘(ℝ, E))
          ∞ c.symm c.target → MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D)
            (fun n z => f (σ n) (c.symm z)) (fun z => v (c.symm z))) ∧
      ∀ t ∈ Ioo l h, ∀ x : W, HasDerivAt (fun s => v (s, x.val))
        (laplacian (LeviCivita (g t)) (g t) (fun y : W => v (t, y.val)) x) t := by
  intro D
  let θ := closedForwardTime h (h - l)
  have hwindow : θ ⁻¹' Ioo 0 (h - l) = Ioo l h := by
    ext s
    change (0 < (h - l)-(h-s) ∧ (h - l)-(h-s) < h-l) ↔ (l < s ∧ s < h)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have htime {τ : ℝ} (hτ : τ ∈ Ioo 0 (h - l)) : θ.symm τ ∈ Ioo l h := by
    change l < h-((h - l)-τ) ∧ h-((h - l)-τ) < h
    constructor <;> linarith [hτ.1,hτ.2]
  have hf' (n : ℕ) : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (f n)
      ((θ ⁻¹' Ioo 0 (h - l)) ×ˢ (W : Set M)) := by rw [hwindow]; exact hf n
  have hEq (n : ℕ) (τ : ℝ) (hτ : τ ∈ Ioo 0 (h - l)) (x : W) :
      HasDerivAt (fun s => f n (θ.symm s, x.val))
        (laplacian (LeviCivita (m n (θ.symm τ))) (m n (θ.symm τ))
          (fun y : W => f n (θ.symm τ, y.val)) x) τ := by
    have hc := (hPDE n _ (htime hτ) x).comp τ
      (((hasDerivAt_id' τ).const_sub (h - l)).const_sub h)
    simpa only [θ, closedForwardTime_symm_apply, Function.comp_def, one_mul, mul_one, neg_neg]
      using hc
  let D₀ := RealTimeInterval.closed l h hl.le
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := W) D₀ := { base.metric := g }
  have hcoef := closedForward_coefficient_time_reversal W
    (parabolicCoefficientConvergence_of_ricci_flow_solutions hl W m g hm hg R hconv)
  let clk (τ : ℝ) := h - ((h - l) - τ)
  have mem (a b : ℝ) {τ : ℝ} (ht : τ ∈ Icc a b) : clk τ ∈ Icc (clk a) (clk b) :=
    ⟨by dsimp [clk]; linarith [ht.1], by dsimp [clk]; linarith [ht.2]⟩
  have ends {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < h - l) :
      l < clk a ∧ clk a < clk b ∧ clk b < h := by
    dsimp [clk]
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨σ, v, hσ, hv, hc, hj, hp⟩ := closedLine_exists_smooth_signed_heat_limit W θ
    (contDiff_closedForwardTime h _) (contDiff_closedForwardTime_symm h _) (sub_pos.mpr hl)
    (fun n t => m n (clk t)) (fun t => g (clk t)) hcoef f (fun n t => w n (clk t))
    hf' hEq (fun a b ha hab hb => by
      obtain ⟨h₁, h₂, h₃⟩ := ends ha hab hb
      obtain ⟨B, hB, hN⟩ := hmass _ _ h₁ h₂ h₃
      exact ⟨B, hB, hN.mono fun n hn t ht => hn _ (mem a b ht)⟩)
    (fun p a b ha hab hb C hC hCt => by
      obtain ⟨h₁, h₂, h₃⟩ := ends ha hab hb
      let e := (toEuclidean (E := E)).symm
      let K := e '' C
      have hK : IsCompact K := hC.image e.continuous
      have hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target := image_subset_iff.mpr hCt
      let c := extChartAt 𝓘(ℝ, E) p
      have hphys : IsCompact (c.symm '' K) :=
        hK.image_of_continuousOn ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) p).mono hKt)
      obtain ⟨α, hα, hα'⟩ := hfloor _ _ h₁ h₂ h₃ _ hphys
      obtain ⟨δ, hδ, _, hδ'⟩ := exists_eventual_chartDensity_lower_bound_closed_window S hg
        h₁ h₂ (Icc_subset_Icc_right h₃.le) (Ioo_subset_Ioo_right h₃.le) m R
        (fun K hK j ε hε => by
          obtain ⟨n, hn⟩ := hconv K hK j ε hε
          exact ⟨n, fun i hi t ht => hn i hi t ⟨h₁.le.trans ht.1, ht.2.trans h₃.le⟩⟩) p hK hKt
      refine ⟨α * δ, mul_pos hα hδ, ?_⟩
      filter_upwards [hα', hδ'] with n hn hd t ht y hy
      have hy' : e y ∈ K := mem_image_of_mem e hy
      have hweight := hn _ (mem a b ht) _ (mem_image_of_mem c.symm hy')
      exact mul_le_mul hweight (hd _ (mem a b ht) _ hy') hδ.le (hα.le.trans hweight))
  rw [hwindow] at hv hc hj
  refine ⟨σ, v, hσ, hv, hc, hj, ?_⟩
  intro t ht x
  have hτ : (h - l) - (h - t) ∈ Ioo 0 (h - l) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have H := (hp _ hτ x).comp t (((hasDerivAt_id' t).const_sub h).const_sub (h - l))
  simpa only [θ, clk, closedForwardTime_symm_apply, Function.comp_def, sub_sub_cancel, neg_neg,
    mul_one] using H

end RicciFlow.VolumeDichotomy
