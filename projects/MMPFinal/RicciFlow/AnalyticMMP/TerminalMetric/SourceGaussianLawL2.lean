/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.SourceGaussianLaw
import RicciFlow.Analysis.Integration.FiniteErrorEnergy

/-!
# Gaussian source law from total L2 calibration energy

Six actual coordinate and score errors with vanishing total squared
energy supply the five L1 errors in the two-field source theorem.
The source coordinate first moments and capacity assumptions remain
explicit. No uniform coordinate bound is imposed.
-/

noncomputable section
open Bundle MeasureTheory Filter WithLp
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Total actual L2 calibration error produces the explicit Gaussian coordinate law. -/
theorem tendsto_pair_gaussian_of_total_calibration_energy
    (g : ℕ → SmoothRiemannianMetric I M) (m : ℕ → M → ℝ)
    (hm : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (m i)) (hmpos : ∀ i x, 0 < m i x)
    (μ : ℕ → Measure M) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, μ i = (riemannianVolumeMeasure I M (g i)).withDensity
      (fun x => ENNReal.ofReal (m i x)))
    (X Y : ℕ → C^∞⟮I, M; ℝ⟯)
    (B K : ℕ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : ℕ → ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ i j, HasCompactSupport (χ i j : M → ℝ))
    (hχ0 : ∀ i j x, 0 ≤ χ i j x) (hχ1 : ∀ i j x, χ i j x ≤ 1)
    (hlim : ∀ i, ∀ᵐ x ∂μ i, Tendsto (fun j => χ i j x) atTop (𝓝 1))
    (he : ∀ i j, Integrable (fun x =>
      (g i).inner x (gradientFun (g i) (χ i j) x) (gradientFun (g i) (χ i j) x)) (μ i))
    (he0 : ∀ i, Tendsto (fun j => ∫ x,
      (g i).inner x (gradientFun (g i) (χ i j) x) (gradientFun (g i) (χ i j) x) ∂μ i)
      atTop (𝓝 0))
    (hBbound : ∀ i, ∃ C : ℝ, ∀ x, (g i).inner x (B i x) (B i x) ≤ C ^ 2)
    (hKbound : ∀ i, ∃ C : ℝ, ∀ x, (g i).inner x (K i x) (K i x) ≤ C ^ 2)
    (hX : ∀ i, Integrable (X i : M → ℝ) (μ i))
    (hY : ∀ i, Integrable (Y i : M → ℝ) (μ i))
    (hBX : ∀ i, MemLp (fun x => mvfderiv I (X i) x (B i x) - 1) 2 (μ i))
    (hBY : ∀ i, MemLp (fun x => mvfderiv I (Y i) x (B i x)) 2 (μ i))
    (hBs : ∀ i, MemLp (fun x => weightedDivergence (g i) (m i) (B i) x + X i x / 2) 2 (μ i))
    (hKX : ∀ i, MemLp (fun x => mvfderiv I (X i) x (K i x)) 2 (μ i))
    (hKY : ∀ i, MemLp (fun x => mvfderiv I (Y i) x (K i x) - 1) 2 (μ i))
    (hKs : ∀ i, MemLp (fun x => weightedDivergence (g i) (m i) (K i) x + Y i x / 2) 2 (μ i))
    (hE0 : Tendsto (fun i => (∫ x, (mvfderiv I (X i) x (B i x) - 1) ^ 2 ∂μ i) +
        (∫ x, (mvfderiv I (Y i) x (B i x)) ^ 2 ∂μ i) +
        (∫ x, (weightedDivergence (g i) (m i) (B i) x + X i x / 2) ^ 2 ∂μ i) +
      (∫ x, (mvfderiv I (X i) x (K i x)) ^ 2 ∂μ i) +
        (∫ x, (mvfderiv I (Y i) x (K i x) - 1) ^ 2 ∂μ i) +
        (∫ x, (weightedDivergence (g i) (m i) (K i) x + Y i x / 2) ^ 2 ∂μ i)) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure (ℝ × ℝ))
      (fun i => (⟨(μ i).map (fun x => (X i x, Y i x)), inferInstance⟩ :
        ProbabilityMeasure (ℝ × ℝ))) atTop
      (𝓝 (⟨volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z)),
        isProbabilityMeasure_gaussianPlaneDensity⟩ : ProbabilityMeasure (ℝ × ℝ))) := by
  let e : ℕ → Fin 6 → M → ℝ := fun i => ![
    (fun x => mvfderiv I (X i) x (B i x) - 1),
    (fun x => mvfderiv I (Y i) x (B i x)),
    (fun x => weightedDivergence (g i) (m i) (B i) x + X i x / 2),
    (fun x => mvfderiv I (X i) x (K i x)),
    (fun x => mvfderiv I (Y i) x (K i x) - 1),
    (fun x => weightedDivergence (g i) (m i) (K i) x + Y i x / 2)]
  have heL2 (i : ℕ) (j : Fin 6) : MemLp (e i j) 2 (μ i) := by
    fin_cases j
    · exact hBX i
    · exact hBY i
    · exact hBs i
    · exact hKX i
    · exact hKY i
    · exact hKs i
  have htotal : Tendsto (fun i => ∑ j : Fin 6, ∫ x, (e i j x) ^ 2 ∂μ i)
      atTop (𝓝 0) := by
    simpa [Fin.sum_univ_six, e] using hE0
  have hsum := tendsto_sum_integral_abs_of_total_energy_tendsto_zero Finset.univ e
    (fun i j _ => heL2 i j) htotal
  have hi (i : ℕ) (j : Fin 6) : Integrable (e i j) (μ i) :=
    (heL2 i j).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hsmall (j : Fin 6) : Tendsto (fun i => ∫ x, |e i j x| ∂μ i) atTop (𝓝 0) := by
    apply squeeze_zero (fun i => integral_nonneg fun x => abs_nonneg (e i j x))
      (fun i => Finset.single_le_sum (f := fun k : Fin 6 => ∫ x, |e i k x| ∂μ i)
        (fun k _ => integral_nonneg fun x => abs_nonneg (e i k x)) (Finset.mem_univ j))
    exact hsum
  have hcross : Tendsto (fun i => ∫ x, |e i 1 x + e i 3 x| ∂μ i) atTop (𝓝 0) := by
    apply squeeze_zero (fun i => integral_nonneg fun x => abs_nonneg (e i 1 x + e i 3 x))
      (fun i => (integral_mono ((hi i 1).add (hi i 3)).abs
        ((hi i 1).abs.add (hi i 3).abs) (fun x => abs_add_le _ _)).trans_eq
          (integral_add (hi i 1).abs (hi i 3).abs))
    simpa only [add_zero] using (hsmall 1).add (hsmall 3)
  exact tendsto_pair_gaussian_of_two_field_calibration g m hm hmpos μ hμ X Y B K χ
    hχc hχ0 hχ1 hlim he he0 hBbound hKbound hX hY
    (fun i => hi i 2) (fun i => hi i 5) (hsmall 2) (hsmall 5)
    (fun i => hi i 0) (fun i => (hi i 1).add (hi i 3)) (fun i => hi i 4)
    (hsmall 0) hcross (hsmall 4)
end AnalyticMMP.TerminalMetric
