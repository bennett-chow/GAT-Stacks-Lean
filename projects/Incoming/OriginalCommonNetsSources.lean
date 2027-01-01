/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets
import OriginalNetDiameterSources

/-! # Finite comparison on the physical heat quotient -/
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

/-- The same projection and physical rows carry all conclusions.
The estimate with factor one is obtained here in complex dimension one. -/
def nativeFiniteQuotientContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {X : Type*} [MetricSpace X] [CompactSpace X] (G : Set X) (j : G → M) : Prop :=
  IsSolutionOn S → Dense G →
  ∀ (α a T B q C : ℝ) (W : TopologicalSpace.Opens M)
      (h : SmoothRiemannianMetric 𝓘(ℝ, E) W) (ι : W → X)
      (φ v : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M → ℝ) (A : ℝ → ℝ → ℝ) (K : ℝ → ℝ),
    let n : ℝ := Module.finrank ℂ E
    let μ := fun r => riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric r)
    α < a → a < T → 0 ≤ B → nativeVarianceGeometry S α T →
    nativeScalarSmoothing S a T A K → nativeAffinePotentialPath S a T φ v →
    (∀ r ∈ Ioo a T, ∀ x, -B ≤ metricScalarAt (S.family.metric r) x) →
    1 < q → 0 < C → (∀ᵐ y ∂μ a, y ∈ (W : Set M)) →
    (∀ᶠ t in 𝓝[<] T, nativeSupportAll (S.family.metric t) (1 - 1 / q) C) →
    (∀ s ∈ Ioo a T, ∃ b ∈ Ioo s T, nativeOpenLogSlab S W b (b - s)) →
    (∀ z : G, ∃ y : W, y.val = j z ∧ ι y = z) →
    (∀ x : W, ∃ z : G, j z = x.val) →
    (∀ x y : W, edist (ι x) (ι y) = riemannianEDistOf h x y) →
    CanonicalKahler.Hermitian h → nativeTerminalMetricLimit S T W h →
    (∀ x ∈ (W : Set M), Tendsto (fun b => φ b x) (𝓝[<] T) (𝓝 (ψ x))) →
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

/-- The common nets are derived on the original open set before the
quotient is chosen. Use its own heat rows for every trace comparison. -/
theorem native_finite_quotient {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {X : Type*} [MetricSpace X] [CompactSpace X] (G : Set X) (j : G → M) :
    nativeFiniteQuotientContract S G j := by
  intro hS hG α a T B q C W h ι φ v ψ A K n μ hα hat hB hg hsm hφ hsc hq hC hw hs ho
    hj hsur hi hh hm hψ
  have hc := proper_clock S hg hα hat
  obtain ⟨hdom, hn⟩ := native_common_nets S G j hS hG a T B q C W h hat hB hq hC
    (fun _ hr => hg.1 ⟨hα.trans_le hr.1, hr.2⟩) hsc hc.2.2.2.1 hw hs ho hsur hm
  have hW (r : ℝ) (hr : r ∈ Ico a T) : ∀ᵐ y ∂μ r, y ∈ (W : Set M) := by
    rcases hr.1.eq_or_lt with hr' | hr'
    · exact hr' ▸ hw
    exact (hdom r ⟨hr', hr.2⟩).2
  choose l hval heq using hj
  have hi' (x y : G) : riemannianEDistOf h (l x) (l y) ≤ edist (x : X) (y : X) := by
    rw [← hi, heq, heq]
  obtain ⟨P, F, k, hk, hν, J, hp, hl, hcp, hgeo, hJ, hd, hunit, htest, hlim⟩ :=
    native_row_quotient S G j hS hG α a T W h l A K hα hat hg hsm hval hm hi' hn
      (fun s h' => hW s ⟨h'.1.le, h'.2⟩) ho
  refine ⟨P, F, k, hk, hν, J, hp, hl, hcp, hgeo, hJ, hd, hunit, htest, hlim, ?_⟩
  let p := Set.rangeFactorization J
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
    have hseg (x y : Set.range J) : ∃ γ : ℝ → Set.range J,
        LipschitzWith 1 γ ∧ γ 0 = x ∧ γ (dist x y) = y := by
      obtain ⟨γ, hγ, h0, h1, _⟩ := hgeo x y
      exact ⟨γ, hγ, h0, h1⟩
    refine native_finite_geometry S G j p hS hG hp hl hseg T R B W h ι hR
      (min_le_right _ _) (fun z => ⟨l z, hval z, heq z⟩) (fun x y => (hi x y).le)
      hh hm hd k τ ?_ ?_
    · intro q hq'
      have hs := hq q hq'
      have hs' : T - q ∈ Ico a T := ⟨hs.1.le, hs.2⟩
      exact ⟨(hk _ hs').1, (hk _ hs').2.1, ho _ hs, hW _ hs',
        (htrace z a ⟨le_rfl, hat⟩).1 _ hs, he _⟩
    · intro y _ q hq'
      have hs := hq q hq'
      exact ⟨E₀ (T - q), (htrace y _ ⟨hs.1.le, hs.2⟩).2⟩
  refine ⟨hfin, ?_, τ, he, fun z s hs => (htrace z s hs).2⟩
  intro hn
  apply Isometry.of_dist_eq
  intro x y
  exact le_antisymm (hfin.2 x y).1 (by simpa [n, hn] using (hfin.2 x y).2)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_finite_quotient))

end DifferentialGeometry.PDE.RicciFlow
end
