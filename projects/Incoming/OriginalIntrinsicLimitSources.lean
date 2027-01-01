/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeIntrinsicLimit
import OriginalSegmentBudgetSources

/-! # The intrinsic terminal distance is the uniform heat limit -/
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
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- Same geometric inputs as the scored geometry. The projection
is now isometric without a dimension restriction. Identify the
heat-selected distance directly on the terminal completion. -/
def nativeSharpGeometryContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (α a T B q C : ℝ) (W : TopologicalSpace.Opens M)
      (h : SmoothRiemannianMetric II W) (φ v : ℝ → C^∞⟮II, M; ℝ⟯) (ψ : M → ℝ),
    let n : ℝ := Module.finrank ℂ E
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
      ∃ densities : X → ℝ → Sc,
      (∀ z, let ν := fun r => nativeRowMeasure (μ r) (k r z)
        let ρ := densities z
        nativeFisherFamily S a T B K₀ (q / (q - 1)) ρ ∧
          (∀ r ∈ Ioo a T, ⇑(ρ r) =ᵐ[μ r] k r z ∧
            ∀ w : M → ℝ, Continuous w → w =ᵐ[μ r] k r z → w = ⇑(ρ r)) ∧
          (∀ s c : ℝ, a < s → s < c → c < T → nativeFisherWindow S ρ ν s c B (K c)) ∧
          let m := Module.finrank ℝ E
          let H := fun t => ∫ x, Real.log (ρ t x) ∂ν t
          let N := nativeNormalizedEntropy T (m : ℝ) H
          let A := fun t => ∫ x, nativeSolitonSquare (S.family.metric t) (ρ t) (T - t) x ∂ν t
          (∀ t ∈ Ioo a T, N t ≤ nativeGramCeiling m * Real.pi ^ ((m : ℝ) / 2) + 14 * (m : ℝ)) ∧
          (∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T,
            (∀ᵐ t ∂volume.restrict (Ioc s b),
              Integrable (nativeSolitonSquare (S.family.metric t) (ρ t) (T - t)) (ν t)) ∧
            IntegrableOn A (Ioc s b)) ∧
          ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ →
            Tendsto (fun r => r * ∫ t in Ioc (T - c₂ * r) (T - c₁ * r), A t)
              (𝓝[>] 0) (𝓝 0)) ∧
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
        Isometry p ∧
        (∀ x y, J x y = dist x y) ∧
        (∀ x y : G, Tendsto (fun t => e t (j x) (j y)) (𝓝[<] T) (𝓝 (edist (x : X) (y : X)))) ∧
        TendstoUniformly (fun t (w : X × X) => nativeHeatGap (Y t) w.1 w.2)
          (fun w => dist w.1 w.2) (𝓝[<] T) ∧
        (∀ δ : X → X → ℝ,
          (∀ x y, Tendsto (fun t => nativeHeatGap (Y t) x y) (𝓝[<] T) (𝓝 (δ x y))) →
          δ = dist) ∧
        nativeLongitudinalInputs S G j p W a T k P ∧
        (∀ x y : X, let l := dist (p x) (p y)
          ∃ γ : ℝ → X, LipschitzWith (Real.sqrt n).toNNReal γ ∧ γ 0 = x ∧ γ l = y ∧
            (∀ s ∈ Icc 0 l, ∀ t ∈ Icc 0 l, dist (p (γ s)) (p (γ t)) = |s - t|) ∧
            (0 < l → nativeScoredWitnesses S G j a T B l γ
              (fun z r => nativeRowMeasure (μ r) (k r z)) P densities)) ∧
        (∀ z, let ν := fun r => nativeRowMeasure (μ r) (k r z)
          let g := S.family.metric
          let A := fun r => ∫ x, tensorSq (g r) (ricciBilinear (g r)) x ∂ν r
          let m : ℝ := Module.finrank ℝ E
          ∀ c₁ c₂ l : ℝ, 0 < c₁ → c₁ < c₂ → 0 < l → a ≤ T - c₂ * l →
            l * (∫ t in Ioc (T - c₂ * l) (T - c₁ * l), A t) ≤ m / (4 * c₁) + B * l / 2) ∧
        (∃ τ : ℝ → M → ℝ,
          (∀ r, ∀ x : W, τ r x = nativeMixedTrace ((S.family.metric r).restrictOpen W) h x) ∧
          ∀ z, let ν := fun r => nativeRowMeasure (μ r) (k r z)
            ∀ s ∈ Ico a T, nativeJointTraceBound s T n B ν
              (fun x => (T - s) * v s x + φ s x - ψ x + B * (T - s) ^ 2) τ) ∧
        let ν := fun z t => nativeRowMeasure (μ t) (k t z)
        let d : ℝ := Module.finrank ℝ E
        let C₀ := 4 * (16 * (n + B * (T - a) / 2) + (d + 2 * B * (T - a)))
        ∃ (f : X → M → ℝ) (C : ℝ), 0 ≤ C ∧
          (∀ x, Measurable (f x) ∧ (∀ y, f x y ∈ Icc 0 C) ∧
            ∀ y : W, f x y = dist x (ι y)) ∧
          ∀ t ∈ Ioo a T, ∀ x z : X,
            let q' := T - t
            let A := dist x z / Real.sqrt q'
            let F' := fun y => min (f x y / Real.sqrt q') A
            Integrable (f x) (ν z t) ∧
            |(∫ y, f x y ∂ν z t) - dist x z| ≤ C₀ * Real.sqrt q' ∧
            (∫ y, f z y ∂ν z t) ≤ C₀ * Real.sqrt q' ∧
            Measurable F' ∧ (∀ y, F' y ∈ Icc 0 A) ∧
            (∀ᵐ y ∂ν z t, A - F' y ≤ f z y / Real.sqrt q') ∧
            Integrable F' (ν x t) ∧ Integrable (fun y => A - F' y) (ν z t) ∧
            (∫ y, F' y ∂ν x t) ≤ C₀ ∧ (∫ y, A - F' y ∂ν z t) ≤ C₀

/-- Apply sharp recovery to the very lifts, densities and distance
functions supplied by the scored geometry. The algebraic target
does not enter this intrinsic identification. -/
theorem native_sharp_geometry {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeSharpGeometryContract S := by
  intro hS α a T B q C W h φ v ψ n μ hα ha hB hφ hR hlog hq hC hw hs ho hh hm hψ hp
    lc pm X ι G
  obtain ⟨hc, j, hj, K₀, h₀, P, F, k, hk, hν, ρ, hρ, hrest⟩ :=
    native_score_geometry S hS α a T B q C W h φ v ψ hα ha hB hφ hR hlog hq hC hw
      hs ho hh hm hψ
  let : CompactSpace X := hc
  refine ⟨hc, j, hj, K₀, h₀, P, F, k, hk, hν, ρ, hρ, ?_⟩
  obtain ⟨J, hj₁, hj₂, hj₃, hj₄, hj₅, hj₆, hj₇, hj₈, hj₉, hj₁₀, _, hj₁₂,
    hseg, hric, htrace, hclip⟩ := hrest
  let p := Set.rangeFactorization J
  have hi : Isometry p := by
    obtain ⟨τ, _, hjoint⟩ := htrace
    obtain ⟨f, A, _, hf, hcost⟩ := hclip
    let d : ℝ := Module.finrank ℝ E
    let C₀ := 4 * (16 * (n + B * (T - a) / 2) + (d + 2 * B * (T - a)))
    refine native_segment_isometry S hS α a T B φ v W h ψ hα ha hB hφ hR ho hm hψ ?_
      ι (fun x y => (Completion.edist_eq x y).le) p G j P k ρ f C₀
      (fun x y => (hj₁₀.2 x y).1) (fun x => (hf x).2.2) ?_ ?_ hseg
    · intro t ht
      obtain ⟨b, htb, hb⟩ := exists_between ht.2
      have hclock := (hk t ⟨ht.1.le, ht.2⟩).1
      exact ⟨hclock.2.2.2.2.1, b - t, sub_pos.mpr htb, (hclock.2.2.2.1 b ⟨htb, hb⟩).1⟩
    · intro z s hst
      have hs' : s ∈ Ico a T := ⟨hst.1.le, hst.2⟩
      obtain ⟨hp', hc', _⟩ := native_score_window S a T B K₀ (q / (q - 1)) (ρ z)
        (hρ z).1 s hst
      obtain ⟨hac, hle, _⟩ := (hν z).2 s hs'
      exact ⟨((hρ z).2.1 s hst).1, hp', hc', ⟨_, hle⟩, (hν z).1.1 s hs',
        hac.ae_le (hj₁₂.2.1 s hst).2.1, τ, hjoint z s hs'⟩
    · intro s hst x z
      obtain ⟨_, _, _, hmeas, hrange, _, hpair⟩ := hcost s hst x z
      exact ⟨hmeas, hrange, hpair⟩
  obtain ⟨hlim, huniq⟩ := native_intrinsic_limit p T _ hi hj₉
  refine ⟨J, hj₁, hj₂, hj₃, hj₄, hj₅, hj₆, hj₇, hj₈, hj₉, hj₁₀, hi, ?_, ?_, hlim,
    huniq, hj₁₂, hseg, hric, htrace, hclip⟩
  · exact fun x y => (hj₅ x y).trans (hi.dist_eq x y)
  · intro x y
    rw [← hi.edist_eq (x : X) (y : X)]
    exact hj₆ x y

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_sharp_geometry))

end DifferentialGeometry.PDE.RicciFlow
end
