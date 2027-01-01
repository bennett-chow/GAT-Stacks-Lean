import IndexTheory.Analysis.GlobalGaussianParametrixDeg
import IndexTheory.Analysis.OneFormJointHeatCoefficients
import IndexTheory.Analysis.ZeroFormJointHeatCoefficients

/-!
# Global Minakshisundaram parametrices for `Δ₁` and `Δ₀`

The degree-`m` gluing `exists_global_gaussianParametrixDeg` applied to the actual jointly smooth
heat coefficients of the Bochner operator `Δ₁ = ∇*∇ + Ric` on one-forms and of `Δ₀ = ∇*∇` on
functions (as zero-forms). The heat equations are those of `∂ₛ − L` with
`L = rawBundleConnLap (LC.alternating 1) − Ric = −Δ₁` and `L = rawBundleConnLap (LC.alternating 0)
= −Δ₀`.
-/

noncomputable section

namespace IndexTheory


section GlobalParametrixOneZero
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
private abbrev globalOneZeroTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)
variable [globalOneZeroTangentContinuity (E := E) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
private local instance gozMeasM : MeasurableSpace M := borel M
private local instance gozBorelM : BorelSpace M := ⟨rfl⟩

/-- **Global Minakshisundaram parametrix for `Δ₁` on one-forms** (closed `M`, `dim M ≤ 4`, order
`N ≥ 6`): kernels `G, R : Λ¹_y → Λ¹_x` with the heat equation `∂ₛ G = R + (∇*∇-part − Ric) G`
in `x`, the Whitney-transferred column bound (P2), the residual bound `‖R̃‖ ≤ A s²` (P3), the weak
initial condition (P4') and joint continuity of `G̃`, `R̃` on `(0, ∞) × M × M` (P1). -/
theorem exists_global_gaussianParametrix_oneForm_rate
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O)
    (N rate : ℕ) (hN : rate + 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ G R : ℝ → M → M → (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ),
      (∀ s : ℝ, 0 < s → ∀ (y : M) (b : E [⋀^Fin 1]→L[ℝ] ℝ),
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
          (fun x => (⟨x, G s x y b⟩ : TotalSpace (E [⋀^Fin 1]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 1]→L[ℝ] ℝ))) ∧
        ∀ x : M, HasDerivAt (F := TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) (fun s' => G s' x y b)
          (@HAdd.hAdd (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) _
            (R s x y b)
            (rawBundleConnLap g ((LeviCivita g).alternating 1)
              (fun x' => G s x' y b) x - oneFormRicciPotential g x (G s x y b))) s) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        ∫ y, ‖W.transfer 1 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
        ‖W.transfer 1 (R s) x y‖ ≤ A * s ^ (rate + 2)) ∧
      (∀ (y : M) (b : E [⋀^Fin 1]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 1),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b))) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 1 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 1 (R q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
        ∫ x, ‖W.transfer 1 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ (y : M) (b : E [⋀^Fin 1]→L[ℝ] ℝ),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, G z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 1]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 1]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, R z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 1]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 1]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ)) ∧
      (∀ c₁ : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (y x : M)
        (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ),
        let Λ₀ := fun (σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) =>
          c₁ • σ x - (rawBundleConnLap g ((LeviCivita g).alternating 1) σ x - oneFormRicciPotential g x (σ x))
        Real.sqrt (metricExteriorInnerAt g x ((Λ₀^[2]) (fun x' => R s x' y (W.ρ 1 y β)) x)
          ((Λ₀^[2]) (fun x' => R s x' y (W.ρ 1 y β)) x)) ≤ A * s ^ rate * ‖β‖) :=
  exists_global_gaussianParametrixDeg_rate g hEnorm W (oneFormRicciPotential g)
    (fun c => exists_oneForm_joint_heat_coefficients g hEnorm c) O hO hOdiag N rate hN hd


/-- The order-zero specialization. -/
theorem exists_global_gaussianParametrix_oneForm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O)
    (N : ℕ) (hN : 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ G R : ℝ → M → M → (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ),
      (∀ s : ℝ, 0 < s → ∀ (y : M) (b : E [⋀^Fin 1]→L[ℝ] ℝ),
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
          (fun x => (⟨x, G s x y b⟩ : TotalSpace (E [⋀^Fin 1]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 1]→L[ℝ] ℝ))) ∧
        ∀ x : M, HasDerivAt (F := TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) (fun s' => G s' x y b)
          (@HAdd.hAdd (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) _
            (R s x y b)
            (rawBundleConnLap g ((LeviCivita g).alternating 1)
              (fun x' => G s x' y b) x - oneFormRicciPotential g x (G s x y b))) s) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        ∫ y, ‖W.transfer 1 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
        ‖W.transfer 1 (R s) x y‖ ≤ A * s ^ 2) ∧
      (∀ (y : M) (b : E [⋀^Fin 1]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 1),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b))) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 1 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 1 (R q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
        ∫ x, ‖W.transfer 1 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ (y : M) (b : E [⋀^Fin 1]→L[ℝ] ℝ),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, G z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 1]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 1]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, R z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 1]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 1]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ)) ∧
      (∀ c₁ : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (y x : M)
        (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ),
        let Λ₀ := fun (σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) =>
          c₁ • σ x - (rawBundleConnLap g ((LeviCivita g).alternating 1) σ x - oneFormRicciPotential g x (σ x))
        Real.sqrt (metricExteriorInnerAt g x ((Λ₀^[2]) (fun x' => R s x' y (W.ρ 1 y β)) x)
          ((Λ₀^[2]) (fun x' => R s x' y (W.ρ 1 y β)) x)) ≤ A * ‖β‖) := by
  simpa only [Nat.zero_add, pow_zero, mul_one] using
    exists_global_gaussianParametrix_oneForm_rate g hEnorm W O hO hOdiag N 0 hN hd

/-- **Global Minakshisundaram parametrix for `Δ₀` on functions** (as zero-forms; closed `M`,
`dim M ≤ 4`, order `N ≥ 6`): the same conclusions as for one-forms, with heat generator
`rawBundleConnLap (LC.alternating 0) = −Δ₀`. -/
theorem exists_global_gaussianParametrix_zeroForm_rate
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O)
    (N rate : ℕ) (hN : rate + 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ G R : ℝ → M → M → (E [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 0]→L[ℝ] ℝ),
      (∀ s : ℝ, 0 < s → ∀ (y : M) (b : E [⋀^Fin 0]→L[ℝ] ℝ),
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
          (fun x => (⟨x, G s x y b⟩ : TotalSpace (E [⋀^Fin 0]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 0]→L[ℝ] ℝ))) ∧
        ∀ x : M, HasDerivAt (F := TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) (fun s' => G s' x y b)
          (@HAdd.hAdd (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) _
            (R s x y b)
            (rawBundleConnLap g ((LeviCivita g).alternating 0)
              (fun x' => G s x' y b) x)) s) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        ∫ y, ‖W.transfer 0 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
        ‖W.transfer 0 (R s) x y‖ ≤ A * s ^ (rate + 2)) ∧
      (∀ (y : M) (b : E [⋀^Fin 0]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 0),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b))) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 0 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 0 (R q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
        ∫ x, ‖W.transfer 0 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ (y : M) (b : E [⋀^Fin 0]→L[ℝ] ℝ),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, G z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 0]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 0]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, R z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 0]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 0]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ))
:= by
  obtain ⟨G, R, hheat, h2, h3, h4, h1G, h1R, hS, h2x, hJ, -⟩ := exists_global_gaussianParametrixDeg_rate (m := 0) g hEnorm W
    (0 : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ))
    (fun c => by
      obtain ⟨D, hD, hcD, hDB, C, hC, hcent, hR⟩ := exists_zeroForm_joint_heat_coefficients g hEnorm c
      exact ⟨D, hD, hcD, hDB, C, hC, hcent, fun z hz a N s hs => by
        simpa only [ContMDiffSection.coe_zero, Pi.zero_apply, _root_.zero_apply, sub_zero] using
          hR z hz a N s hs⟩) O hO hOdiag N rate hN hd
  refine ⟨G, R, fun s hs y b => ⟨(hheat s hs y b).1, fun x => ?_⟩, h2, h3, h4, h1G, h1R, hS, h2x, hJ⟩
  convert (hheat s hs y b).2 x using 2
  exact (sub_eq_self.mpr rfl).symm

/-- The order-zero specialization. -/
theorem exists_global_gaussianParametrix_zeroForm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O)
    (N : ℕ) (hN : 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ G R : ℝ → M → M → (E [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 0]→L[ℝ] ℝ),
      (∀ s : ℝ, 0 < s → ∀ (y : M) (b : E [⋀^Fin 0]→L[ℝ] ℝ),
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
          (fun x => (⟨x, G s x y b⟩ : TotalSpace (E [⋀^Fin 0]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 0]→L[ℝ] ℝ))) ∧
        ∀ x : M, HasDerivAt (F := TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) (fun s' => G s' x y b)
          (@HAdd.hAdd (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) _
            (R s x y b)
            (rawBundleConnLap g ((LeviCivita g).alternating 0)
              (fun x' => G s x' y b) x)) s) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        ∫ y, ‖W.transfer 0 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
        ‖W.transfer 0 (R s) x y‖ ≤ A * s ^ 2) ∧
      (∀ (y : M) (b : E [⋀^Fin 0]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 0),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b))) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 0 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 0 (R q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
        ∫ x, ‖W.transfer 0 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ (y : M) (b : E [⋀^Fin 0]→L[ℝ] ℝ),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, G z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 0]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 0]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, R z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 0]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 0]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ)) := by
  simpa only [Nat.zero_add, pow_zero, mul_one] using
    exists_global_gaussianParametrix_zeroForm_rate g hEnorm W O hO hOdiag N 0 hN hd


end GlobalParametrixOneZero

end IndexTheory
