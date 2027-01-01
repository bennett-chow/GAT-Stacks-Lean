/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePotentialClocks
import OriginalScalarPathsSources

/-! # Finite comparison from proper heat and the potential path -/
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

/-- There are no row, trace-action or terminal heat hypotheses.
The same physical rows satisfy the joint bound at every pole. -/
def nativeFiniteFromPathsContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {X Q : Type*} [MetricSpace X] [MetricSpace Q] (G : Set X) (j : G → M) (p : X → Q) : Prop :=
  IsSolutionOn S → Dense G → Function.Surjective p → LipschitzWith 1 p →
  (∀ x y : Q, ∃ γ : ℝ → Q, LipschitzWith 1 γ ∧ γ 0 = x ∧ γ (dist x y) = y) →
  ∀ (α a T B : ℝ) (W : TopologicalSpace.Opens M)
      (h : SmoothRiemannianMetric 𝓘(ℝ, E) W) (ι : W → X)
      (φ v : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M → ℝ) (A : ℝ → ℝ → ℝ) (K : ℝ → ℝ),
    let n : ℝ := Module.finrank ℂ E
    let μ := fun r => riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric r)
    α < a → a < T → 0 ≤ B → nativeVarianceGeometry S α T →
    nativeScalarSmoothing S a T A K → nativeAffinePotentialPath S a T φ v →
    (∀ r ∈ Ioo a T, ∀ x, -B ≤ metricScalarAt (S.family.metric r) x) →
    (∀ s ∈ Ico a T, ∀ᵐ y ∂μ s, y ∈ (W : Set M)) →
    (∀ s ∈ Ioo a T, ∃ b ∈ Ioo s T, nativeOpenLogSlab S W b (b - s)) →
    (∀ z : G, ∃ y : W, y.val = j z ∧ ι y = z) →
    (∀ x y : W, edist (ι x) (ι y) ≤ riemannianEDistOf h x y) →
    CanonicalKahler.Hermitian h → nativeTerminalMetricLimit S T W h →
    (∀ x ∈ (W : Set M), Tendsto (fun b => φ b x) (𝓝[<] T) (𝓝 (ψ x))) →
    (∀ x y : G, Tendsto (fun r => riemannianEDistOf (S.family.metric r) (j x) (j y))
      (𝓝[<] T) (𝓝 (edist (p x) (p y)))) →
    (Function.Injective p ∧ ∀ x y, dist (p x) (p y) ≤ dist x y ∧
      dist x y ≤ Real.sqrt n * dist (p x) (p y)) ∧
    (Module.finrank ℂ E = 1 → Isometry p) ∧
    ∃ (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (k : ∀ r, X → Lp ℝ 2 (μ r)) (τ : ℝ → M → ℝ),
      (∀ r, ∀ x : W, τ r x = nativeMixedTrace ((S.family.metric r).restrictOpen W) h x) ∧
      (∀ s ∈ Ico a T, nativeRegularClock S G j s T (k s)) ∧
      ∀ z, let ν := fun r => nativeRowMeasure (μ r) (k r z)
        nativeFixedPoleHeat a T ν P ∧
        ∀ s ∈ Ico a T, nativeJointTraceBound s T n B ν
          (fun x => (T - s) * v s x + φ s x - ψ x + B * (T - s) ^ 2) τ

/-- The earlier endpoint a gives physical integrability at each later
source. All bounds use the same trace, independently of z and s. -/
theorem native_finite_from_paths {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {X Q : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Q]
    (G : Set X) (j : G → M) (p : X → Q) :
    nativeFiniteFromPathsContract S G j p := by
  intro hS hG hp hl hgeo α a T B W h ι φ v ψ A K n μ hα hat hB hg hsm hφ hsc hW ho
    hj hi hh hm hψ hd
  have hj' (z : G) : j z ∈ (W : Set M) := by
    obtain ⟨y, hy, _⟩ := hj z
    exact hy ▸ y.property
  obtain ⟨P, F, k, hk, hν⟩ := native_coherent_heat S G j p hS hG hl α a T W h A K
    hα hat hg hsm hj' hm hd
  obtain ⟨τ, he, _, hpath⟩ := native_potential_clocks S a T W h φ v hφ
  let ν := fun z r => nativeRowMeasure (μ r) (k r z)
  let E₀ := fun s x => (T - s) * v s x + φ s x - ψ x + B * (T - s) ^ 2
  have htrace (z : X) (s : ℝ) (hs : s ∈ Ico a T) :
      (∀ r ∈ Ioo s T, Integrable (τ r) (μ r)) ∧ nativeJointTraceBound s T n B (ν z) (E₀ s) τ := by
    refine native_potential_trace_action S a T (ν z) P hS (hν z).1 s B W h φ v ψ τ
      hs.1 hs.2 hB (hpath s hs) (hk s hs).2.2.2.2 ?_ hh hm (fun r _ => he r)
      (((hν z).2 s hs).1.ae_le (hW s hs)) hψ
    intro r hr
    have h' : r ∈ Ico a T := ⟨hs.1.trans hr.1.le, hr.2⟩
    exact ⟨hsc r ⟨hs.1.trans_lt hr.1, hr.2⟩, (hk r h').1.2.2.2.2.1, hW r h',
      K r, ((hν z).2 r h').2.1⟩
  have hfin : Function.Injective p ∧ ∀ x y, dist (p x) (p y) ≤ dist x y ∧
      dist x y ≤ Real.sqrt n * dist (p x) (p y) := by
    rcases isEmpty_or_nonempty X with hX | hX
    · exact ⟨fun {x} => isEmptyElim x, fun x => isEmptyElim x⟩
    obtain ⟨z⟩ := hX
    let R := min (T - a) 1
    have hR : 0 < R := lt_min (sub_pos.mpr hat) zero_lt_one
    have hq (q : ℝ) (hq' : q ∈ Ioo 0 R) : T - q ∈ Ioo a T :=
      ⟨lt_sub_comm.mp (hq'.2.trans_le (min_le_left _ _)), sub_lt_self T hq'.1⟩
    refine native_finite_geometry S G j p hS hG hp hl hgeo T R B W h ι hR
      (min_le_right _ _) hj hi hh hm hd k τ ?_ ?_
    · intro q hq'
      have hs := hq q hq'
      have hs' : T - q ∈ Ico a T := ⟨hs.1.le, hs.2⟩
      exact ⟨(hk _ hs').1, (hk _ hs').2.1, ho _ hs, hW _ hs',
        (htrace z a ⟨le_rfl, hat⟩).1 _ hs, he _⟩
    · intro y _ q hq'
      have hs := hq q hq'
      exact ⟨E₀ (T - q), (htrace y _ ⟨hs.1.le, hs.2⟩).2⟩
  refine ⟨hfin, ?_, P, k, τ, he, fun s hs => (hk s hs).1,
    fun z => ⟨(hν z).1, fun s hs => (htrace z s hs).2⟩⟩
  intro hn
  apply Isometry.of_dist_eq
  intro x y
  exact le_antisymm (hfin.2 x y).1 (by simpa [n, hn] using (hfin.2 x y).2)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_finite_from_paths))

end DifferentialGeometry.PDE.RicciFlow
end
