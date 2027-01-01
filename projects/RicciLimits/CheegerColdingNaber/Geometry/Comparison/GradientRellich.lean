/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.RicciRellich
import CheegerColdingNaber.Geometry.Metric.GradientGramEnergy

/-! Actual gradient-pairing compactness from local gradient and Hessian bounds.
Application: CN15, published Section 3.2, Claim 6, (3.104).
This proves scalar compactness; identification of the weak limit remains separate. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Metric Filter
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers Geometry.Operator Tensor0SBundle
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual gradient Gram entries admit bounded scalar L2 compactness from Hessian energy. -/
theorem exists_measured_gradient_pairing_L2_subseq_of_hessian_energy
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {q R r₀ ρ L₀ ε : ℝ}
    (hq : 0 ≤ q) (hR : 0 < R) (hr₀ : 0 < r₀) (hρ : R + 6 * r₀ < ρ)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (f h : ∀ i, M i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) ρ))
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) ρ))
    (hL₀ : 0 ≤ L₀)
    (hLf : ∀ i x, x ∈ riemannianBallOf (g i) (o i) ρ →
      Real.sqrt ((g i).inner x (gradFun (g i) (f i) x) (gradFun (g i) (f i) x)) ≤ L₀)
    (hLh : ∀ i x, x ∈ riemannianBallOf (g i) (o i) ρ →
      Real.sqrt ((g i).inner x (gradFun (g i) (h i) x) (gradFun (g i) (h i) x)) ≤ L₀)
    : let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      (∀ i, (∫ y, normSq0S (g i) y 2 (Geometry.Connection.hessTensorAt (g i) (f i) y)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) (R + 6 * r₀)]) ≤
          ε ^ 2) →
      (∀ i, (∫ y, normSq0S (g i) y 2 (Geometry.Connection.hessTensorAt (g i) (h i) y)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) (R + 6 * r₀)]) ≤
          ε ^ 2) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z),
          let : MeasurableSpace Z := borel Z
          let : BorelSpace Z := ⟨rfl⟩
          ∃ (e : ∀ i, riemannianClosedBallOf (g (φ i)) (o (φ i)) R → Z),
            (∀ i x y, edist (e i x) (e i y) =
              riemannianEDistOf (g (φ i)) (x : M (φ i)) (y : M (φ i))) ∧
            ∃ (L : TopologicalSpace.NonemptyCompacts Z) (ν : ProbabilityMeasure Z),
              Tendsto (fun i => hausdorffDist (Set.range (e i)) (L : Set Z)) atTop (𝓝 0) ∧
              Tendsto (fun i => (riemannianBallProbability (g (φ i)) (hg (φ i))
                (o (φ i)) R hR).map (e i)) atTop (𝓝 ν) ∧
              (ν : Measure Z) (L : Set Z) = 1 ∧ (ν : Measure Z).support = (L : Set Z) ∧
              ∃ (G : ℕ → Z → ℝ) (F : Lp ℝ 2 (ν : Measure Z)),
                (∀ m, Continuous (G m)) ∧ (∀ m z, |G m z| ≤ L₀ ^ 2) ∧
                Tendsto (fun m => eLpNorm (fun z => G m z - F z) 2 (ν : Measure Z))
                  atTop (𝓝 0) ∧
                ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
                  (∫⁻ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) R,
                    ‖(g (φ i)).inner x (gradFun (g (φ i)) (f (φ i)) x)
                      (gradFun (g (φ i)) (h (φ i)) x) - G m (e i x)‖ₑ ^ 2
                    ∂(riemannianBallProbability (g (φ i)) (hg (φ i)) (o (φ i)) R hR :
                      Measure (riemannianClosedBallOf (g (φ i)) (o (φ i)) R))) ≤
                        ENNReal.ofReal ε := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hEf hEh
  let v := fun i x => (g i).inner x (gradFun (g i) (f i) x) (gradFun (g i) (h i) x)
  have hU (i : ℕ) : IsOpen (riemannianBallOf (g i) (o i) ρ) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hv (i : ℕ) : ContMDiffOn I 𝓘(ℝ, ℝ) 1 (v i) (riemannianBallOf (g i) (o i) ρ) :=
    (contMDiffOn_inner_gradFun (g i) (hU i) (hf i) (hh i)).of_le (by simp)
  have hvB (i : ℕ) (x : M i) (hx : x ∈ riemannianBallOf (g i) (o i) ρ) :
      |v i x| ≤ L₀ ^ 2 := by
    apply (SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic (g i) x _ _).trans
    simpa only [pow_two] using mul_le_mul (hLf i x hx) (hLh i x hx) (Real.sqrt_nonneg _) hL₀
  apply exists_measured_riemannian_function_L2_subseq_of_bounded_energy M g hg o hn
    hq hR hr₀ hρ hRic v hv (sq_nonneg L₀) hvB (by positivity : 0 ≤ 4 * L₀ ^ 2 * ε ^ 2)
  intro i
  let μ := riemannianVolumeMeasure I (M i) (g i)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g i)
  let K := riemannianClosedBallOf (g i) (o i) (R + 6 * r₀)
  let S := riemannianBallOf (g i) (o i) (R + 6 * r₀)
  have hK : IsCompact K := (hg i).closedEBall_isCompact (o i) (R + 6 * r₀)
  have hKU : K ⊆ riemannianBallOf (g i) (o i) ρ := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ρ) |>.mpr hρ)
  have hSK : S ⊆ K := by
    intro x hx
    change riemannianEDistOf (g i) (o i) x ≤ ENNReal.ofReal (R + 6 * r₀)
    exact (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal (R + 6 * r₀) from hx).le
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const).measurableSet
  have hi : Integrable (fun x => (g i).inner x (gradFun (g i) (v i) x)
      (gradFun (g i) (v i) x)) μ[|S] := by
    have ht := integrableOn_inner_gradFun_of_contMDiffOn (g i) (hU i) hK hKU hSK
      (hv i) (hv i) (μ := μ)
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using ht.to_average
  have hb := integral_cond_gradient_pairing_sq_le_of_hessian_energy (g i)
    (hU i) hK hKU hSK hS (hf i) (hh i)
    (fun x hx => hLf i x (hKU (hSK hx))) (fun x hx => hLh i x (hKU (hSK hx)))
    (hEf i) (hEh i)
  have hnneg : ∀ᵐ x ∂μ[|S], 0 ≤ (g i).inner x (gradFun (g i) (v i) x)
      (gradFun (g i) (v i) x) :=
    Eventually.of_forall fun x => metric_inner_self_nonneg (g i) x _
  change (∫⁻ x, ENNReal.ofReal ((g i).inner x (gradFun (g i) (v i) x)
    (gradFun (g i) (v i) x)) ∂μ[|S]) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnneg]
  exact ENNReal.ofReal_le_ofReal hb

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
