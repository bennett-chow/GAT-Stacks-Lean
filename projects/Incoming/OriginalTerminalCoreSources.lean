/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalCore
import OriginalCoreSobolevSources

/-! # Terminal noncollapse from physical comparison -/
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
variable [T2Space M] [CompactSpace M] [Nonempty M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open FCapacityCanonicalApproximation
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯
variable {U : Type*} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
variable [T2Space U] [SigmaCompactSpace U]
private local instance : IsManifold 𝓘(ℝ, E) ∞ U := ComplexManifold.realIsManifold
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

private local instance (W : TopologicalSpace.Opens U) : MeasurableSpace W := borel W
private local instance (W : TopologicalSpace.Opens U) : BorelSpace W := ⟨rfl⟩

/-- Uniform proper inputs near T, then almost-everywhere capacity on
the actual terminal regular locus. The completion uses its own intrinsic distance. -/
def nativeTerminalNoncollapseContract {D : RealTimeInterval}
    (F : SolutionOn (I := II) (M := U) D) (μ : Measure M) (h : DifferentialForm II M 2)
    (j : U → M) : Prop :=
  let n : ℝ := Module.finrank ℂ E
  ∀ (m : ℕ) (K C B δ : ℝ),
    0 < n → 2 * Module.finrank ℂ E ≤ m → 0 ≤ K → 0 ≤ C → 0 ≤ B → 0 < δ →
    ∀ Q : ℝ, 1 < Q → 1 - 1 / Q ≤ 1 / n - 1 / (m : ℝ) →
    ∃ A : ℝ, 0 < A ∧
    ∀ (T : ℝ) (W : TopologicalSpace.Opens U) (k : SmoothRiemannianMetric II W),
    nativeTerminalMetricLimit F T W k → IsProbabilityMeasure μ → μ.IsOpenPosMeasure →
    ∀ hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j,
    Function.Injective j → IsOpenMap j → (∀ x, Function.Injective (mfderiv II II j x)) →
    (∀ᶠ t in 𝓝[<] T, let g := F.family.metric t
      ∃ θ₀ : DifferentialForm II M 2,
      let θ := fun ε : ℝ => θ₀ + ε • h
      let P := fun a : DifferentialForm II M 2 =>
        DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj) a
      let η := P h
      let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
      let J' := ComplexManifold.canonicalRealTangentJ (E := E) (M := U)
      let α := ComplexManifold.canonicalFundamentalForm g
      let Ω := fun ε (v : Sc) => θ ε + manifoldDdc J v v.contMDiff
      let normalized := fun v : Sc => (∀ x, v x ≤ 0) ∧ ∃ x, v x = 0
      let good := fun ε (v : Sc) => normalized v ∧ ∀ x, PosAt (Ω ε v) x
      let ν := riemannianVolumeMeasure II U g
      ∃ (p q H ρ : ℝ) (L : ℝ → ℝ) (f : M → ℝ) (φ : C^∞⟮II, U; ℝ⟯),
        p.HolderConjugate q ∧ (∀ x, |φ x| ≤ B) ∧
        CanonicalKahlerPotential.IsKahler g ∧ α = P θ₀ + manifoldDdc J' φ φ.contMDiff ∧
        IsReal11 h ∧ (∀ x, PosAt h x) ∧
        (∀ v : Sc, normalized v → (∀ x, SemiposAt (H • h + manifoldDdc J v v.contMDiff) x) →
          (∫ x, (-v x) ^ ((m : ℝ) * q) ∂μ) ^ (1 / q) ≤ C) ∧
        0 < ρ ∧ (∀ x, 0 ≤ f x) ∧ MemLp f (ENNReal.ofReal p) μ ∧
        lpNorm f (ENNReal.ofReal p) μ ≤ K ∧ ContMDiffOn II 𝓘(ℝ, ℝ) ∞ f (range j) ∧
        Measure.map j ν = μ.withDensity (fun x => ENNReal.ofReal (f x)) ∧
        (∀ x, f (j x) = ρ * volumeRatio α η x) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L ε ∧ IsReal11 (θ ε) ∧ (∀ x, PosAt (θ ε) x) ∧
          (∀ x, SemiposAt (H • h - θ ε) x) ∧
          (∀ G : Sc, (∀ x, 0 < G x) → (∫ x, G x ∂μ) = 1 →
            ∃ v, good ε v ∧ ∀ x, volumeRatio (Ω ε v) h x = L ε * G x) ∧
          2 * δ ≤ L ε * ρ)) →
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
    let ω₀ := riemannianVolumeMeasure II W k
    ∀ [PreconnectedSpace W] [IsFiniteMeasure ω₀] (χ : ℕ → W → ℝ),
      (∀ i, ContMDiff II 𝓘(ℝ, ℝ) ∞ (χ i) ∧ HasCompactSupport (χ i)) →
      (∀ i x, χ i x ∈ Icc (0 : ℝ) 1) →
      (∀ᵐ x ∂ω₀, Tendsto (fun i => χ i x) atTop (𝓝 1)) →
      Tendsto (fun i => ∫ x, normGradSqFun k (χ i) x ∂ω₀) atTop (𝓝 0) →
      let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace W := k.toPseudoMetricSpace
      let : MeasurableSpace (UniformSpace.Completion W) := borel _
      let ν := Measure.map (fun x : W => (x : UniformSpace.Completion W)) ω₀
      CompactSpace (UniformSpace.Completion W) ∧ ν univ = ω₀ univ ∧
        ∀ (y : UniformSpace.Completion W) (r : ℝ), 0 < r → r ≤ 1 →
          ENNReal.ofReal (((5 * A) ^ (-(Q / (Q - 1))) *
            (2 : ℝ) ^ (-(2 * Q / (Q - 1) ^ 2))) * r ^ (2 * Q / (Q - 1))) ≤
            ν (Metric.eball y (ENNReal.ofReal r))

/-- Keep the same Sobolev constant throughout the proper and terminal estimates. -/
theorem native_terminal_noncollapse {D : RealTimeInterval}
    (F : SolutionOn (I := II) (M := U) D) (μ : Measure M) (h : DifferentialForm II M 2)
    (j : U → M) : nativeTerminalNoncollapseContract F μ h j := by
  unfold nativeTerminalNoncollapseContract
  intro n m K C B δ hn hmn hK hC hB hδ Q hQ hpow
  obtain ⟨A, hA, hclass⟩ := native_uniform_core_sobolev μ h j m K C B δ hn hmn hK hC hB hδ Q hQ
    hpow
  refine ⟨A, hA, ?_⟩
  intro T W k hmet hμ hopen hj hinj hjopen hi hprop σ ω₀ hp hf χ hχ hb hlim he
  apply DifferentialGeometry.Geometry.Measure.compact_intrinsic_completion_of_ae_core_sobolev
    k hA hQ χ hχ hb hlim he
  apply native_terminal_core F T A Q W k hQ hmet
  filter_upwards [hprop] with t ht
  obtain ⟨θ₀, p, q, H, ρ, L, f, φ, hpq, hφ, hg, hα, hh, hhp, hmom, hρ, hpos, hmem, hKf, hs,
    hmap, hratio, hthick⟩ := ht
  exact hclass θ₀ (F.family.metric t) hμ hopen hj hinj hjopen hi p q H ρ L f φ hpq hφ hg hα
    hh hhp hmom hρ hpos hmem hKf hs hmap hratio hthick

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_terminal_noncollapse))

end DifferentialGeometry.PDE.RicciFlow
end
