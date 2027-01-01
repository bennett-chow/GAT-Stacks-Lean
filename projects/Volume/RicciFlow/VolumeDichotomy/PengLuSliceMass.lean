/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricConvergence
import DifferentialGeometry.Analysis.Integration.Measure.PullbackPartial

/-! # Mass bounds for pointwise limits on exhausting comparison domains -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open scoped Topology Manifold ContDiff ENNReal

namespace RicciFlow.VolumeDichotomy

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A pointwise limit in the prescribed partial diffeomorphisms inherits a uniform total
mass bound. Zeroth-order metric convergence suffices on this fixed time slice. -/
theorem lintegral_le_of_comparison_limit
    (g R : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (q : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞)
    (hcmp : ∀ C : Set M, IsCompact C → ∀ᶠ j in atTop, ∃ U : TopologicalSpace.Opens M,
      C ⊆ U ∧ (U : Set M) ⊆ (Φ j).source ∧ ∀ x ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
        (G j).inner x v w = (q j).inner (Φ j x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x w))
    (hzero : ∀ x, Tendsto (fun j => metricDerivNorm 0 (G j) g R x) atTop (𝓝 0))
    (u : ℕ → N → ℝ) (hu : ∀ j, Continuous (u j)) (k : M → ℝ)
    (hlim : ∀ x, Tendsto (fun j => u j (Φ j x)) atTop (𝓝 (k x)))
    {B : ℝ≥0∞} (hm : ∀ j, ∫⁻ y, ENNReal.ofReal (u j y) ∂riemannianVolumeMeasure _ N (q j) ≤ B) :
    ∫⁻ x, ENNReal.ofReal (k x) ∂riemannianVolumeMeasure _ M g ≤ B := by
  classical
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  suffices hcompact : ∀ C : Set M, IsCompact C → ∫⁻ x in C, ENNReal.ofReal (k x) ∂μ ≤ B by
    change ∫⁻ x, ENNReal.ofReal (k x) ∂μ ≤ B
    rw [← setLIntegral_univ, ← iUnion_compactCovering M, setLIntegral_iUnion_of_directed _
      (show Monotone (compactCovering M) from
        fun _ _ hab => compactCovering_subset M hab).directed_le]
    exact iSup_le fun n => hcompact _ (isCompact_compactCovering M n)
  intro C hC
  let J := fun j => riemannianVolumeDensity g (G j)
  let f := fun j (x : M) => if C ⊆ (Φ j).source then ENNReal.ofReal (J j x * u j (Φ j x)) else 0
  have hsrc : ∀ᶠ j in atTop, C ⊆ (Φ j).source :=
    (hcmp C hC).mono fun _ ⟨_, h₁, h₂, _⟩ => h₁.trans h₂
  have hf (j : ℕ) : AEMeasurable (f j) (μ.restrict C) := by
    by_cases hj : C ⊆ (Φ j).source
    · simp only [f, hj, ↓reduceIte]
      exact (ENNReal.continuous_ofReal.comp_continuousOn
        (((riemannianVolumeDensity_contMDiff g (G j)).continuous.continuousOn).mul
          ((hu j).comp_continuousOn ((Φ j).contMDiffOn_toFun.continuousOn.mono hj)))).aemeasurable
            hC.measurableSet
    · simp only [f, hj, ↓reduceIte]
      exact aemeasurable_const
  have hflim (x : M) : Tendsto (fun j => f j x) atTop (𝓝 (ENNReal.ofReal (k x))) := by
    have hd := tendsto_riemannianVolumeDensity_of_metricDerivNorm G g R x (hzero x)
    have hp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hd.mul (hlim x))
    simp only [Function.comp_def, one_mul] at hp
    exact hp.congr' (hsrc.mono fun j hj => by simp [f, hj, J])
  calc
    _ = ∫⁻ x in C, liminf (fun j => f j x) atTop ∂μ := by
      apply lintegral_congr
      intro x
      exact (hflim x).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ x in C, f j x ∂μ) atTop := lintegral_liminf_le' hf
    _ ≤ B := by
      apply liminf_le_of_frequently_le'
      apply Eventually.frequently
      filter_upwards [hcmp C hC] with j hj
      obtain ⟨U,hCU,hU,hG⟩ := hj
      have hJ : Measurable (fun x => ENNReal.ofReal (riemannianVolumeDensity g (G j) x)) :=
        ENNReal.measurable_ofReal.comp
          (riemannianVolumeDensity_contMDiff g (G j)).continuous.measurable
      have heq := setLIntegral_image_partialDiffeomorph (Φ j) (G j) (q j) U hU hG
        hC.measurableSet hCU (fun y => ENNReal.ofReal (u j y))
      rw [riemannianVolumeMeasure_eq_withDensity g (G j),
        setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hJ _ hC.measurableSet
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at heq
      calc
        _ = ∫⁻ y in Φ j '' C, ENNReal.ofReal (u j y) ∂riemannianVolumeMeasure _ N (q j) := by
          rw [heq]
          apply lintegral_congr
          intro x
          simp [f, hCU.trans hU, J, ENNReal.ofReal_mul (riemannianVolumeDensity_pos g (G j) x).le]
        _ ≤ _ := (setLIntegral_le_lintegral _ _).trans (hm j)

end RicciFlow.VolumeDichotomy
