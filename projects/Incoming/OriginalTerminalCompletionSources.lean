/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalCompletion
import OriginalCommonNetsSources

/-! # The heat quotient on the intrinsic terminal completion -/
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

open UniformSpace
local notation "II" => 𝓘(ℝ, E)

/-- Use the intrinsic completion itself and its canonical inclusion.
No choice of a target extension is made here. -/
def nativeCompletedQuotientContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (α a T B q C : ℝ) (W : TopologicalSpace.Opens M)
      (h : SmoothRiemannianMetric 𝓘(ℝ, E) W)
      (φ v : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M → ℝ) (A : ℝ → ℝ → ℝ) (K : ℝ → ℝ),
    let n : ℝ := Module.finrank ℂ E
    let μ := fun r => riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric r)
    α < a → a < T → 0 ≤ B → nativeVarianceGeometry S α T →
    nativeScalarSmoothing S a T A K → nativeAffinePotentialPath S a T φ v →
    (∀ r ∈ Ioo a T, ∀ x, -B ≤ metricScalarAt (S.family.metric r) x) →
    1 < q → 0 < C → (∀ᵐ y ∂μ a, y ∈ (W : Set M)) →
    (∀ᶠ t in 𝓝[<] T, nativeSupportAll (S.family.metric t) (1 - 1 / q) C) →
    nativeUniformOpenLog S a T W → CanonicalKahler.Hermitian h → nativeTerminalMetricLimit S T W h →
    (∀ x ∈ (W : Set M), Tendsto (fun b => φ b x) (𝓝[<] T) (𝓝 (ψ x))) →
    ∀ [PreconnectedSpace W],
    let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional II
    let : PseudoMetricSpace W := h.toPseudoMetricSpace
    let X := Completion W
    let ι : W → X := fun x => x
    let G := Set.range ι
    ∃ hc : CompactSpace X, let : CompactSpace X := hc
    ∃ j : G → M, (∀ x : W, j ⟨ι x, x, rfl⟩ = x.val) ∧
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
      let e := fun s => riemannianEDistOf (S.family.metric s)
      let unit := fun s (f : M →ᵇ ℝ) => ∀ u v, edist (f u) (f v) ≤ e s u v
      let H := fun s (f : M →ᵇ ℝ) z => ∫ x, f x ∂nativeRowMeasure (μ s) (k s z)
      let Y := fun s => {g : X → ℝ | ∃ f, unit s f ∧ H s f = g}
      ∃ J : X → C(X, ℝ), let p := Set.rangeFactorization J
        Function.Surjective p ∧ LipschitzWith 1 p ∧ CompactSpace (Set.range J) ∧
        (∀ x y : Set.range J, ∃ γ : ℝ → Set.range J,
          LipschitzWith 1 γ ∧ γ 0 = x ∧ γ (dist x y) = y ∧
          ∀ s ∈ Icc (0 : ℝ) (dist x y), ∀ t ∈ Icc (0 : ℝ) (dist x y),
            dist (γ s) (γ t) = |s - t|) ∧
        (∀ x y, J x y = dist (p x) (p y)) ∧
        (∀ x y : G, Tendsto (fun t => e t (j x) (j y)) (𝓝[<] T) (𝓝 (edist (p x) (p y)))) ∧
        (∀ᶠ s in 𝓝[<] T, ∀ f, unit s f → ∀ x y,
          dist (H s f x) (H s f y) ≤ dist (p x) (p y)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ x, ∃ (z : G) (f : M →ᵇ ℝ), unit t f ∧
          (∀ u, f u = (e t (j z) u).toReal) ∧ ∀ y, |H t f y - dist (p x) (p y)| ≤ ε) ∧
        TendstoUniformly (fun t (p : X × X) => nativeHeatGap (Y t) p.1 p.2)
          (fun w => dist (p w.1) (p w.2)) (𝓝[<] T) ∧
        (Function.Injective p ∧ ∀ x y, dist (p x) (p y) ≤ dist x y ∧
          dist x y ≤ Real.sqrt n * dist (p x) (p y)) ∧
        (Module.finrank ℂ E = 1 → Isometry p) ∧
        ∃ τ : ℝ → M → ℝ,
          (∀ r, ∀ x : W, τ r x = nativeMixedTrace ((S.family.metric r).restrictOpen W) h x) ∧
          ∀ z, let ν := fun r => nativeRowMeasure (μ r) (k r z)
            ∀ s ∈ Ico a T, nativeJointTraceBound s T n B ν
              (fun x => (T - s) * v s x + φ s x - ψ x + B * (T - s) ^ 2) τ

open private proper_clock from OriginalScalarPathsSources

/-- The dense set is exactly the range of the canonical map. Its inverse
on that range is single valued since the manifold topology is separated. -/
theorem native_completed_quotient {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeCompletedQuotientContract S := by
  classical
  intro hS α a T B q C W h φ v ψ A K n μ hα ha hB hg hsm hφ hR hq hC hw hs ho hh hm hψ hp
    lc pm X ι G
  have hc := proper_clock S hg hα ha
  obtain ⟨hop, _, hX⟩ := native_terminal_completion S hS a T B q C W h ha hB hq hC
    (fun _ hr => hg.1 ⟨hα.trans_le hr.1, hr.2⟩) hR hc.2.2.2.1 hs ho hm
  have hin : Function.Injective ι := Completion.coe_injective W
  let l : G → W := fun z => z.property.choose
  have he (z : G) : ι (l z) = z := z.property.choose_spec
  let j : G → M := fun z => (l z).val
  have hj (x : W) : j ⟨ι x, x, rfl⟩ = x.val :=
    congrArg Subtype.val (hin (he ⟨ι x, x, rfl⟩))
  have hd : Dense G := (Completion.denseRange_coe : DenseRange ι)
  refine ⟨hX, j, hj, ?_⟩
  exact native_finite_quotient S G j hS hd α a T B q C W h ι φ v ψ A K
    hα ha hB hg hsm hφ hR hq hC hw hs hop (fun z => ⟨l z, rfl, he z⟩)
    (fun x => ⟨⟨ι x, x, rfl⟩, hj x⟩) (fun x y => Completion.edist_eq x y) hh hm hψ

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_quotient))

end DifferentialGeometry.PDE.RicciFlow
end
