/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMarkedLimit
import OriginalTerminalBallsSources

/-! # The dual heat limit under a prescribed marking -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (W : TopologicalSpace.Opens M) : MeasurableSpace W := borel W
private local instance (W : TopologicalSpace.Opens M) : BorelSpace W := ⟨rfl⟩
open UniformSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- Preserve the analytic inputs, and make the additional geometric
marking requirements explicit. The marked dual gaps use the original
proper unit tests on the same completed rows. -/
def nativeMarkedHeatContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (α a T B q C : ℝ) (W : TopologicalSpace.Opens M)
      (h : SmoothRiemannianMetric II W) (φ v : ℝ → C^∞⟮II, M; ℝ⟯) (ψ : M → ℝ),
    let μ := fun r => riemannianVolumeMeasure II M (S.family.metric r)
    α < a → a < T → 0 ≤ B → nativeAffinePotentialPath S α T φ v →
    (∀ t ∈ Ioo α T, ∀ x, -B ≤ S.scalar t x) →
    (∀ s b : ℝ, α < s → s < b → b < T →
      slabLogLaplacian S s (b - s) ∧
      (∃ L : C^∞⟮II, M; ℝ⟯, exceptionalSlabBounds S s (b - s) L) ∧
      ∃ (W : TopologicalSpace.Opens M) (L : M → ℝ) (A V : ℝ),
        nativeProperLog (E := E) W L ∧ 0 ≤ A ∧
        (∀ t ∈ Icc s b, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V ∧
          ∀ x ∈ (W : Set M),
            laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) L x ≤ A) ∧
        (∀ᵐ r ∂volume.restrict (Ioo 0 (b - s)),
          (∀ x ∈ (W : Set M), ∀ Y, 0 ≤ hermitianHessian (S.family.metric (s + r)) L x Y Y) ∧
          (∀ᵐ x ∂μ (s + r), x ∈ (W : Set M)))) →
    1 < q → 0 < C → (∀ᵐ y ∂μ a, y ∈ (W : Set M)) →
    (∀ t ∈ Ioo a T, nativeSupportAll (S.family.metric t) (1 - 1 / q) C) →
    nativeUniformOpenLog S a T W → CanonicalKahler.Hermitian h → nativeTerminalMetricLimit S T W h →
    (∀ x ∈ (W : Set M), Tendsto (fun b => φ b x) (𝓝[<] T) (𝓝 (ψ x))) →
    ∀ [PreconnectedSpace W],
    let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional II
    let : PseudoMetricSpace W := h.toPseudoMetricSpace
    let X := Completion W
    let ι : W → X := fun x => x
    let G := Set.range ι
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
    let vol := riemannianVolumeMeasure II W h
    let Q := ⌈2 * q / (q - 1)⌉₊
    ∀ {R Y : Type*} [TopologicalSpace R] [MeasurableSpace R] [BorelSpace R]
        [MetricSpace Y] [CompleteSpace Y] (i : W → R) (f : R → Y) (L : ℝ≥0),
      LipschitzWith L (f ∘ i) → DenseRange (f ∘ i) →
      (∀ mark : X → Y, LipschitzWith L mark → (∀ x : W, mark (ι x) = f (i x)) →
        ∀ c : ℝ, 0 < c → Metric.ScalarMarking.Sampling i f vol mark L c Q) →
      ∃ hc : CompactSpace X, let : CompactSpace X := hc
      ∃ j : G → M, (∀ x : W, j ⟨ι x, x, rfl⟩ = x.val) ∧
      ∃ K₀ : ℝ, 0 < K₀ ∧
      let K := fun r => K₀ / (T - r) ^ (q / (q - 1))
      ∃ (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (F : ℝ → G → (M →ᵇ ℝ) → ℝ)
          (k : ∀ r, X → Lp ℝ 2 (μ r)),
        (∀ s ∈ Ico a T, nativeRegularClock S G j s T (k s) ∧
          CanonicalKahlerPotential.IsKahler (S.family.metric s) ∧
          nativeHeatRowFamily (μ s) (Subtype.val : G → X) (K s) (T - s) (F s) (k s) ∧
          (∀ y f, Tendsto (fun t => P s t f (j y)) (𝓝[<] T) (𝓝 (F s y f))) ∧
          ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) ∧
        (∀ z, let ν := fun r => nativeRowMeasure (μ r) (k r z)
          nativeFixedPoleHeat a T ν P ∧
            ∀ r ∈ Ico a T, ν r ≪ μ r ∧ ν r ≤ ENNReal.ofReal (K r) • μ r ∧
              ∀ f : M → ℝ, Integrable f (μ r) →
                Integrable f (ν r) ∧ (∫ x, f x ∂ν r) = nativeRowEval (μ r) (k r) f z) ∧
        let V := fun s => {g : X → ℝ | ∃ u : M →ᵇ ℝ,
          (∀ x y, edist (u x) (u y) ≤ riemannianEDistOf (S.family.metric s) x y) ∧
          (fun z => ∫ x, u x ∂nativeRowMeasure (μ s) (k s z)) = g}
        TendstoUniformly (fun t (w : X × X) => nativeHeatGap (V t) w.1 w.2)
          (fun w => dist w.1 w.2) (𝓝[<] T) ∧
        ∃ e : X ≃ₜ Y, LipschitzWith L e ∧ (∀ x : W, e (ι x) = f (i x)) ∧
          (∀ mark : X → Y, Continuous mark → (∀ x : W, mark (ι x) = f (i x)) → mark = e) ∧
          let U := fun t => (fun g : X → ℝ => g ∘ e.symm) '' V t
          let D₀ := fun y z => dist (e.symm y) (e.symm z)
          (∀ t y z, nativeHeatGap (U t) y z = nativeHeatGap (V t) (e.symm y) (e.symm z)) ∧
          TendstoUniformly (fun t (w : Y × Y) => nativeHeatGap (U t) w.1 w.2)
            (fun w => D₀ w.1 w.2) (𝓝[<] T) ∧
          ∀ δ : Y → Y → ℝ,
            (∀ y z, Tendsto (fun t => nativeHeatGap (U t) y z) (𝓝[<] T) (𝓝 (δ y z))) →
            D₀ = δ

/-- The intrinsic estimate uses no marking. Apply the scalar sampling
implication afterwards with the ball mass of the actual open locus. -/
theorem native_marked_heat {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeMarkedHeatContract S := by
  intro hS α a T B q C W h φ v ψ μ hα ha hB hφ hR hlog hq hC hw hs ho hh hm hψ hp
    lc pm X ι G σ vol Q R Y _ _ _ _ _ i f L hl hd hsample
  obtain ⟨hc, j, hj, K₀, h₀, P, F, k, hk, hν, ρ, _, hrest⟩ :=
    native_sharp_geometry S hS α a T B q C W h φ v ψ hα ha hB hφ hR hlog hq hC hw
      hs ho hh hm hψ
  let : CompactSpace X := hc
  obtain ⟨J, _, _, _, _, _, _, _, _, _, _, _, _, _, hlim, _⟩ := hrest
  refine ⟨hc, j, hj, K₀, h₀, P, F, k, hk, hν, ?_⟩
  intro V
  refine ⟨hlim, ?_⟩
  have hf : IsFiniteMeasure (μ a) := (hk a ⟨le_rfl, ha⟩).1.2.2.2.2.1
  have hs' : ∀ᶠ t in 𝓝[<] T, nativeSupportAll (S.family.metric t) (1 - 1 / q) C :=
    by filter_upwards [Ioo_mem_nhdsLT ha] with t ht using hs t ht
  obtain ⟨hvol, _, c, hc', hball⟩ := native_regular_ball_mass S hS a T B q C W h ha hB hq hC
    (fun _ hr => hφ.1 ⟨hα.trans_le hr.1, hr.2⟩)
    (fun t ht => hR t ⟨hα.trans ht.1, ht.2⟩) hf hs' ho hm
  exact native_marked_limit i f vol L c Q T V hl hd (hball Q (Nat.le_ceil _))
    (fun mark hm' ht => hsample mark hm' ht c hc') hlim

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_marked_heat))

end DifferentialGeometry.PDE.RicciFlow
end
