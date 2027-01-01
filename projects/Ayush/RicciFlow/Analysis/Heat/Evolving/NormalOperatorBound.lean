/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCoordinateChart
import RicciFlow.Analysis.Heat.ManifoldGaussianBounds

/-!
# A uniform finite-input bound for the actual normal parametrix operator

The conclusion concerns the actual manifold integral against the earlier metric.
Its exact normal-coordinate identity, true integrability and actual spatial jets
are derived from the retained geometric data. Constants precede every input.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual finite parametrix applied to an input against the earlier metric
volume. Genuine integrability is proved in the positive-gap operator theorem. -/
def normalParametrixOperator (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M)))
    (ρ : ℝ) (N : ℕ) (s t : ℝ) (φ : M → ℝ) (x : M) : ℝ :=
  ∫ y, normalParametrix g ψ D ρ N s (t, y, x) * φ y
    ∂riemannianVolumeMeasure (I := I) (M := M) (g s)

/-- Retained actual normal geometry gives one constant for the actual manifold
parametrix operator on a compact output-chart core and compact pair of times.
Only input derivatives through m on the chosen finite cores are used. -/
theorem normalParametrix_operator_chart_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (ψ : ℕ → ℝ × (M × M) → ℝ)
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (V₀ : Set (ℝ × M))
    {ρ : ℝ} (hρ : 0 < ρ) (N m : ℕ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hψ : ∀ j ≤ N, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V₀ → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    (hfinite : ∀ q ∈ D, riemannianEDistOf (g q.1) q.2.1 q.2.2 ≠ ⊤)
    {J : Set ℝ} (hJ : IsOpen J) (hbase : ∀ t ∈ J, ∀ y : M, (t, y) ∈ V₀)
    (α : M) {U : Set E} (hU : IsOpen U) (hUc : U ⊆ (extChartAt I α).target)
    {V : Set (ℝ × M)} (hUV : ∀ t ∈ J, ∀ x ∈ U, (t, (extChartAt I α).symm x) ∈ V)
    {r R : ℝ} (hRr : R < r) (hρR : 2 * ρ ≤ R)
    (hY : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) I ∞
      (fun q : (ℝ × M) × E => expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 q.2))
      (V ×ˢ Metric.ball (0 : E) r))
    (hAmp : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × ((ℝ × M) × E) =>
        normalCoordinateParametrixAmplitude b e g ψ D ρ N z.1 z.2.1 z.2.2)
      (J ×ˢ (V ×ˢ Metric.ball (0 : E) r)))
    (hImage : ∀ p ∈ V, ∀ v ∈ Metric.ball (0 : E) r,
      expMap (g p.1) p.2 (orthonormalFrameVector b e p v) ∈ (extChartAt I α).source)
    (hslice : ∀ p ∈ V, ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Ψ.source = Metric.ball 0 r ∧ Ψ.target = riemannianBallOf (g p.1) p.2 r ∧
      Ψ.toFun = (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)))
    (hd : ∀ p ∈ V, ∀ v ∈ Metric.ball (0 : E) r, riemannianEDistOf (g p.1) p.2
      (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) = ENNReal.ofReal ‖v‖)
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hCJ : C ⊆ J ×ˢ J)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    {ι : Type*} [Finite ι] (centers : ι → M) (cores : ι → Set E)
    (hcores : ∀ i, IsCompact (cores i))
    (hcoreTargets : ∀ i, cores i ⊆ (extChartAt I (centers i)).target)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (centers i)).symm '' cores i) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) m φ →
      (∀ p ∈ C, p.1 < p.2 →
        (∀ x ∈ U, Integrable
          (fun y => normalParametrix g ψ D ρ N p.1 (p.2, y, (extChartAt I α).symm x) * φ y)
          (riemannianVolumeMeasure (I := I) (M := M) (g p.1))) ∧
        ContDiffOn ℝ m (normalParametrixOperator g ψ D ρ N p.1 p.2 φ ∘
          (extChartAt I α).symm) U) ∧
      ∀ B : ℝ, 0 ≤ B →
        (∀ i, ∀ y ∈ cores i, ∀ q : ℕ, q ≤ m →
          ‖iteratedFDeriv ℝ q (φ ∘ (extChartAt I (centers i)).symm) y‖ ≤ B) →
        ∀ p ∈ C, p.1 < p.2 → ∀ x ∈ K, ∀ q : ℕ, q ≤ m →
          ‖iteratedFDeriv ℝ q (normalParametrixOperator g ψ D ρ N p.1 p.2 φ ∘
            (extChartAt I α).symm) x‖ ≤ D₀ * B := by
  let A (z : (ℝ × ℝ) × (E × E)) := normalCoordinateParametrixAmplitude b e g ψ D ρ N z.1.1
    (z.1.2, (extChartAt I α).symm z.2.1) z.2.2
  let Y (z : (ℝ × ℝ) × (E × E)) := expMap (g z.1.2) ((extChartAt I α).symm z.2.1)
    (orthonormalFrameVector b e (z.1.2, (extChartAt I α).symm z.2.1) z.2.2)
  have hA := contDiffOn_normalCoordinateParametrixAmplitude_chart b e g ψ D ρ N α r hUc hUV hAmp
  have hY' := contMDiffOn_normalMap_chart b e g α r hUc hUV hY
  obtain ⟨D₀, hD₀, hbound⟩ := exists_uniform_gaussian_manifold_input_jet_bound
    m (hJ.prod hJ) hU Metric.isOpen_ball hC hCJ hK hKU
    (isCompact_closedBall (0 : E) R) (Metric.closedBall_subset_ball hRr) A Y
    (hA.of_le (by simp)) (hY'.of_le (by simp)) α
    (fun z hz => hImage _ (hUV z.1.2 hz.1.2 z.2.1 hz.2.1) z.2.2 hz.2.2)
    centers cores hcores hcoreTargets (fun _ _ _ _ _ _ => hcover _)
  refine ⟨D₀, hD₀, ?_⟩
  intro φ hφ
  obtain ⟨hreg, hnorm⟩ := hbound φ hφ
  have hi (p : ℝ × ℝ) (hp : p ∈ C) (hs : p.1 < p.2) (x : E) (hx : x ∈ U) :
      Integrable
        (fun y => normalParametrix g ψ D ρ N p.1 (p.2, y, (extChartAt I α).symm x) * φ y)
        (riemannianVolumeMeasure (I := I) (M := M) (g p.1)) ∧
      normalParametrixOperator g ψ D ρ N p.1 p.2 φ ((extChartAt I α).symm x) =
        gaussianSpatialAverage (p.2 - p.1) ((Metric.closedBall (0 : E) R).indicator
          (fun v => A (p, x, v) * φ (Y (p, x, v)))) := by
    obtain ⟨Ψ, hsrc, htgt, hmap⟩ := hslice (p.2, (extChartAt I α).symm x)
      (hUV p.2 (hCJ hp).2 x hx)
    have h := normalParametrix_integrable_and_gaussian_representation b e g ψ hD V₀ hρ N hS hψ
      hzero hfinite p.1 (p.2, (extChartAt I α).symm x) hs (hbase p.2 (hCJ hp).2)
      hRr hρR Ψ hsrc htgt hmap (hd _ (hUV p.2 (hCJ hp).2 x hx)) φ hφ.continuous
    exact ⟨h.1, h.2.2⟩
  have heq (p : ℝ × ℝ) (hp : p ∈ C) (hs : p.1 < p.2) : EqOn
      (normalParametrixOperator g ψ D ρ N p.1 p.2 φ ∘ (extChartAt I α).symm)
      (fun x => gaussianSpatialAverage (p.2 - p.1) ((Metric.closedBall (0 : E) R).indicator
        (fun v => A (p, x, v) * φ (Y (p, x, v))))) U :=
    fun x hx => (hi p hp hs x hx).2
  constructor
  · intro p hp hs
    exact ⟨fun x hx => (hi p hp hs x hx).1,
      (hreg (p.2 - p.1) (sub_pos.mpr hs) p hp).congr (heq p hp hs)⟩
  · intro B hB hinput p hp hs x hx q hq
    rw [((heq p hp hs).eventuallyEq_of_mem (hU.mem_nhds (hKU hx))).iteratedFDeriv ℝ q
      |>.eq_of_nhds]
    exact hnorm B hB hinput (p.2 - p.1) (sub_pos.mpr hs) p hp x hx q hq

end HeatParametrix
