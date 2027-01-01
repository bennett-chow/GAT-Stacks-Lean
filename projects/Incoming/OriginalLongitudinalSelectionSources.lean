/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLongitudinalSelection
import OriginalLongitudinalHeatSources

/-! # Selected longitudinal witnesses on completed rows -/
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
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- The regular centers, tests, paths and separated scales all precede
the exceptional set. No uniformity in the base parameter is required. -/
def nativeLongitudinalWitnesses {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X : Type*} (G : Set X) (j : G → M) (a T l : ℝ) (γ : ℝ → X)
    (ν : X → ℝ → Measure M) : Prop :=
  let g := S.family.metric
  ∃ (r lam : ℕ → ℝ) (v : ℕ → G) (f : ℕ → M →ᵇ ℝ) (u : ℕ → ℝ → C^∞⟮II, M; ℝ⟯),
    let w := fun i t => ∫ x, f i x ∂ν (γ t) (r i)
    StrictMono r ∧ Tendsto r atTop (𝓝 T) ∧ Tendsto lam atTop (𝓝 0) ∧
    (∀ i, r i ∈ Ioo a T ∧
      (∀ x y, edist (f i x) (f i y) ≤ riemannianEDistOf (g (r i)) x y) ∧
      (∀ x, f i x = (riemannianEDistOf (g (r i)) (j (v i)) x).toReal) ∧
      0 < lam i ∧ lam i < (T - r i) / 4 ∧ lam (i + 1) < lam i / 4) ∧
    (∀ i, LipschitzOnWith 1 (w i) (Icc 0 l) ∧
      l - ((1 : ℝ) / 4) ^ (i + 1) ≤ w i l - w i 0) ∧
    (∀ i, nativeInteriorHeat S (r i) T (u i) ∧
      (∀ t ∈ Ioo (r i) T, ∀ x, |u i t x| ≤ ‖f i‖ ∧ normGradSqFun (g t) (u i t) x ≤ 1) ∧
      (∀ s ∈ Ioo (r i) T, ∀ z, (∫ x, u i s x ∂ν z s) = ∫ x, f i x ∂ν z (r i)) ∧
      ∀ z, ∀ s b, r i < s → s < b → b < T → nativeHeatHessianBound S (ν z) (u i) s b) ∧
    ∀ᵐ y ∂volume.restrict (Ioo 0 l), y ∈ Ioo 0 l ∧
      let E₀ := fun i s => ∫ x, normGradSqFun (g s) (u i s) x ∂ν (γ y) s
      let J := fun i b c => ∫ t in Ioc b c,
        ∫ x, frobeniusSqGradVector (g t) (fun z => gradFun (g t) (u i t) z) x ∂ν (γ y) t
      ∃ (C : ℝ) (d : ℕ → ℝ), 1 ≤ C ∧ (∀ i, d i ∈ Icc (0 : ℝ) 1) ∧ Tendsto d atTop (𝓝 1) ∧
        (∀ i, (∀ t ∈ Ioo (r i) T, d i ^ 2 ≤ E₀ i t ∧ E₀ i t ≤ 1) ∧
          ∀ b c, r i < b → b < c → c < T → 2 * J i b c ≤ 1 - d i ^ 2) ∧
        ∀ L : ℝ, 0 ≤ L → ∀ᶠ i in atTop, ∀ q ∈ Icc (lam i / 32) (lam i / 16), ∀ z ∈ Icc 0 L,
          y + z * √q ≤ l ∧
          |(w i (y + z * √q) - w i y) / √q - z| ≤ C * ((1 : ℝ) / 2) ^ (i + 1) * L

/-- Apply the distance tests and completed heat to any lifted segment. -/
def nativeLongitudinalWitnessesContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X Q : Type*} [MetricSpace X] [MetricSpace Q] (G : Set X) (j : G → M) (p : X → Q) : Prop :=
  IsSolutionOn S → Dense G → Continuous p →
    ∀ (a T l : ℝ) (W : TopologicalSpace.Opens M) (γ : ℝ → X),
    let μ := fun t => riemannianVolumeMeasure II M (S.family.metric t)
    ∀ (k : ∀ t, X → Lp ℝ 2 (μ t)) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    let ν := fun z t => nativeRowMeasure (μ t) (k t z)
    let e := fun t => riemannianEDistOf (S.family.metric t)
    let unit := fun t (f : M →ᵇ ℝ) => ∀ x y, edist (f x) (f y) ≤ e t x y
    let H := fun t (f : M →ᵇ ℝ) z => ∫ x, f x ∂ν z t
    a < T → 0 < l →
    (∀ x ∈ Icc 0 l, ∀ y ∈ Icc 0 l, dist (p (γ x)) (p (γ y)) = |x - y|) →
    nativeLongitudinalInputs S G j p W a T k P →
    (∀ᶠ s in 𝓝[<] T, ∀ f, unit s f → ∀ x y, dist (H s f x) (H s f y) ≤ dist (p x) (p y)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ x, ∃ (z : G) (f : M →ᵇ ℝ), unit t f ∧
      (∀ u, f u = (e t (j z) u).toReal) ∧ ∀ y, |H t f y - dist (p x) (p y)| ≤ ε) →
    nativeLongitudinalWitnesses S G j a T l γ ν

/-- The energy bound and alignment use the very same row evaluations
of the chosen sources, with no re-selection of the heat paths. -/
theorem native_longitudinal_witnesses {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X Q : Type*} [MetricSpace X] [MetricSpace Q] (G : Set X) (j : G → M) (p : X → Q) :
    nativeLongitudinalWitnessesContract S G j p := by
  intro hS hG hp a T l W γ μ k P ν e unit H ha hl hγ hdata hunit htest
  let base := fun t (z : G) (f : M →ᵇ ℝ) => ∀ x, f x = (e t (j z) x).toReal
  obtain ⟨r, lam, v, f, hr, hT, ht, hf, hw, hc⟩ :=
    native_longitudinal_selection p G (M →ᵇ ℝ) a T l γ H unit base ha hl hγ hunit htest
  obtain ⟨u, hu, hb⟩ := native_longitudinal_paths S G j p hS hG hp a T l W γ k P hγ hdata
    r f (fun i => ⟨(hf i).1, (hf i).2.1⟩)
  refine ⟨r, lam, v, f, u, hr, hT, ht, hf, hw, hu, ?_⟩
  unfold nativeLongitudinalControl at hc
  filter_upwards [hc] with y hy
  obtain ⟨hyl, C, d, hC, hd, hdt, hmass, halign⟩ := hy
  exact ⟨hyl, C, d, hC, hd, hdt, hmass (hb y hyl), halign⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_longitudinal_witnesses))

end DifferentialGeometry.PDE.RicciFlow
end
