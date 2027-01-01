/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeBoxMass
import OriginalWeightedVarianceSources

/-! # Central mass and shifted bounds on the common physical sources -/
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

/-- One physical observation sequence with both centered scalar tests.
All square integrals use the physical metric before constant rescaling. -/
def nativeProfilePair {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (a T B l y C : ℝ)
    (ν : ℝ → ℝ → Measure M) (ρ : ℝ → Sc)
    (r lam : ℕ → ℝ) (w : ℕ → ℝ → ℝ) (u : ℕ → ℝ → Sc) : Prop :=
  let g := S.family.metric
  let m : ℝ := Module.finrank ℝ E
  let F := fun t => normGradSqFun (g t) (fun x => Real.log (ρ t x))
  let R := fun t x => tensorSq (g t) (ricciBilinear (g t)) x
  let A := fun t => nativeSolitonSquare (g t) (ρ t) (T - t)
  let H := fun i t => frobeniusSqGradVector (g t) (fun x => gradFun (g t) (u i t) x)
  ∃ (q : ℕ → ℝ) (v : ℕ → Sc),
    let t := fun i => T - q i
    let X := fun i x => (u i (t i) x - w i y) / Real.sqrt (q i)
    let Y := fun i x => v i x / Real.sqrt (q i)
    let Z := fun i x => gradFun (g (t i)) (v i) x -
      ComplexManifold.canonicalRealTangentJ x (gradFun (g (t i)) (u i (t i)) x)
    let err := fun i x => (g (t i)).inner x (Z i x) (Z i x)
    StrictAnti q ∧ Tendsto q atTop (𝓝[>] 0) ∧
    (∀ i, q i ∈ Icc (lam i / 32) (lam i / 16) ∧
      t i ∈ Ioo (r i) T ∩ Ico (T - lam i / 4) T ∧
      let N := ν y (t i)
      Integrable (F (t i)) N ∧ Integrable (R (t i)) N ∧
      Integrable (H i (t i)) N ∧ Integrable (A (t i)) N ∧
      q i * (∫ x, F (t i) x ∂N) ≤ m / 2 + B * q i ∧
      q i ^ 2 * (∫ x, R (t i) x ∂N) ≤ 32 * (8 * m + B * (T - a) / 2 + 1) ∧
      Integrable (err i) N ∧ Integrable (X i) N ∧ Integrable (Y i) N ∧
      (∫ x, X i x ∂N) = 0 ∧ (∫ x, Y i x ∂N) = 0 ∧
      (∃ K : ℝ, ∀ x, |X i x| ≤ K ∧ |Y i x| ≤ K) ∧
      ∀ b, Integrable (X i) (ν b (t i)) ∧
        (∫ x, X i x ∂ν b (t i)) = (w i b - w i y) / Real.sqrt (q i)) ∧
    Tendsto (fun i => ∫ x, normGradSqFun (g (t i)) (u i (t i)) x ∂ν y (t i)) atTop (𝓝 1) ∧
    Tendsto (fun i => ∫ x, err i x ∂ν y (t i)) atTop (𝓝 0) ∧
    Tendsto (fun i => q i * (∫ x, H i (t i) x ∂ν y (t i)) +
      q i ^ 2 * ∫ x, A (t i) x ∂ν y (t i)) atTop (𝓝 0) ∧
    nativeProfileControl (fun i b => ν b (t i)) X l y C q ∧
    (∀ i, let N := ν y (t i)
      let D₁ := normGradSqFun (g (t i)) (u i (t i))
      let D₂ := normGradSqFun (g (t i)) (v i)
      Integrable D₁ N ∧ Integrable D₂ N ∧
      Integrable (fun x => X i x ^ 2) N ∧ Integrable (fun x => Y i x ^ 2) N ∧
      (∫ x, X i x ^ 2 ∂N) ≤ 2 * (∫ x, D₁ x ∂N) ∧ (∫ x, D₁ x ∂N) ≤ 1 ∧
      (∫ x, Y i x ^ 2 ∂N) ≤ 2 * (∫ x, D₂ x ∂N) ∧
      (∫ x, D₂ x ∂N) ≤ 2 * ((∫ x, err i x ∂N) + 1)) ∧
    (∀ᶠ i in atTop, let N := ν y (t i)
      (∫ x, X i x ^ 2 ∂N) + (∫ x, Y i x ^ 2 ∂N) ≤ 8 ∧
      1 / 2 ≤ N.real {x | |X i x| ≤ 4 ∧ |Y i x| ≤ 4}) ∧
    ∀ L : ℝ, 0 ≤ L → ∀ᶠ i in atTop, ∀ z ∈ Icc 0 L,
      y + z * √(q i) ≤ l ∧
      |(∫ x, X i x ∂ν (y + z * √(q i)) (t i)) - z| ≤ C * ((1 : ℝ) / 2) ^ (i + 1) * L

/-- Keep the longitudinal data on the whole segment. The transverse
path at each index is available before choosing any observation lags. -/
def nativeProfileWitnesses {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X : Type*} (G : Set X) (j : G → M) (a T B l : ℝ) (γ : ℝ → X)
    (ν : X → ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ)
    (ρ : X → ℝ → Sc) : Prop :=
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
        (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ i, nativeTransversePath S (ν (γ y)) P T (lam i) (ε i) (u i)) ∧
        (∀ q : ℕ → ℝ, (∀ i, q i ∈ Icc (lam i / 32) (lam i / 16)) →
          StrictAnti q ∧ Tendsto q atTop (𝓝[>] 0) ∧
          (∀ i, T - q i ∈ Ioo (r i) T ∩ Ico (T - lam i / 4) T) ∧
          Tendsto (fun i => E₀ i (T - q i)) atTop (𝓝 1)) ∧
        nativeProfilePair S a T B l y C (fun b => ν (γ b)) (ρ (γ y)) r lam w u ∧
        ∀ L : ℝ, 0 ≤ L → ∀ᶠ i in atTop, ∀ q ∈ Icc (lam i / 32) (lam i / 16), ∀ z ∈ Icc 0 L,
          y + z * √q ≤ l ∧
          |(w i (y + z * √q) - w i y) / √q - z| ≤ C * ((1 : ℝ) / 2) ^ (i + 1) * L

/-- No heat, trace, curvature action, or comparison metric is supplied
on the completion. All estimates below use one and the same k. -/
def nativeProfileGeometryContract {D : RealTimeInterval}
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
        (Module.finrank ℂ E = 1 → Isometry p) ∧
        nativeLongitudinalInputs S G j p W a T k P ∧
        (∀ x y : X, let l := dist (p x) (p y)
          ∃ γ : ℝ → X, LipschitzWith (Real.sqrt n).toNNReal γ ∧ γ 0 = x ∧ γ l = y ∧
            (∀ s ∈ Icc 0 l, ∀ t ∈ Icc 0 l, dist (p (γ s)) (p (γ t)) = |s - t|) ∧
            (0 < l → nativeProfileWitnesses S G j a T B l γ
              (fun z r => nativeRowMeasure (μ r) (k r z)) P densities)) ∧
        (∀ z, let ν := fun r => nativeRowMeasure (μ r) (k r z)
          let g := S.family.metric
          let A := fun r => ∫ x, tensorSq (g r) (ricciBilinear (g r)) x ∂ν r
          let m : ℝ := Module.finrank ℝ E
          ∀ c₁ c₂ l : ℝ, 0 < c₁ → c₁ < c₂ → 0 < l → a ≤ T - c₂ * l →
            l * (∫ t in Ioc (T - c₂ * l) (T - c₁ * l), A t) ≤ m / (4 * c₁) + B * l / 2) ∧
        ∃ τ : ℝ → M → ℝ,
          (∀ r, ∀ x : W, τ r x = nativeMixedTrace ((S.family.metric r).restrictOpen W) h x) ∧
          ∀ z, let ν := fun r => nativeRowMeasure (μ r) (k r z)
            ∀ s ∈ Ico a T, nativeJointTraceBound s T n B ν
              (fun x => (T - s) * v s x + φ s x - ψ x + B * (T - s) ^ 2) τ

/-- The aligned offset comparisons and central mass use one pair of
coordinates at the previously selected physical clocks. -/
theorem native_profile_geometry {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeProfileGeometryContract S := by
  intro hS α a T B q C W h φ v ψ n μ hα ha hB hφ hR hlog hq hC hw hs ho hh hm hψ hp
    lc pm X ι G
  obtain ⟨hc, j, hj, K₀, h₀, P, F, k, hk, hν, ρ, hρ, hrest⟩ :=
    native_sampled_geometry S hS α a T B q C W h φ v ψ hα ha hB hφ hR hlog hq hC hw
      hs ho hh hm hψ
  let : CompactSpace X := hc
  have hG : Dense G := (Completion.denseRange_coe : DenseRange ι)
  refine ⟨hc, j, hj, K₀, h₀, P, F, k, hk, hν, ρ, hρ, ?_⟩
  obtain ⟨J, hj₁, hj₂, hj₃, hj₄, hj₅, hj₆, hj₇, hj₈, hj₉, hj₁₀, hj₁₁, hj₁₂,
    hseg, hother⟩ := hrest
  refine ⟨J, hj₁, hj₂, hj₃, hj₄, hj₅, hj₆, hj₇, hj₈, hj₉, hj₁₀, hj₁₁, hj₁₂, ?_, hother⟩
  intro x y l
  obtain ⟨γ, hγ, hx, hy, hiso, hwit⟩ := hseg x y
  refine ⟨γ, hγ, hx, hy, hiso, ?_⟩
  intro hl
  obtain ⟨r, lam, base, f, u, hmono, hr, hlim, hsrc, hend, hu, hae⟩ := hwit hl
  refine ⟨r, lam, base, f, u, hmono, hr, hlim, hsrc, hend, hu, ?_⟩
  filter_upwards [hae] with t ht
  obtain ⟨ht', C', d, hC', hd, hdlim, hen, htrans, hsamp, hpair, halign⟩ := ht
  refine ⟨ht', C', d, hC', hd, hdlim, hen, htrans, hsamp, ?_, halign⟩
  let ν := fun b s => nativeRowMeasure (μ s) (k s (γ b))
  let w := fun i b => ∫ x, f i x ∂ν b (r i)
  obtain ⟨q', V, hmono', hq', htime, henergy, herr, hsmall, hal⟩ := hpair
  let τ := fun i => T - q' i
  let U := fun i => u i (τ i)
  let X₀ := fun i x => (U i x - w i t) / Real.sqrt (q' i)
  let Y₀ := fun i x => V i x / Real.sqrt (q' i)
  let g := S.family.metric
  let Z := fun i x => gradFun (g (τ i)) (V i) x -
    ComplexManifold.canonicalRealTangentJ x (gradFun (g (τ i)) (U i) x)
  let err := fun i x => (g (τ i)).inner x (Z i x) (Z i x)
  have hτ (i) : τ i ∈ Ioo (r i) T := (htime i).2.1.1
  have hta (i) : τ i ∈ Ioo a T := ⟨(hsrc i).1.1.trans (hτ i).1, (hτ i).2⟩
  have hprob (i b) : IsProbabilityMeasure (ν b (τ i)) :=
    (hν (γ b)).1.1 _ ⟨(hta i).1.le, (hta i).2⟩
  have hmean (i b) : (∫ x, U i x ∂ν b (τ i)) = w i b :=
    (hu i).2.2.1 _ (hτ i) (γ b)
  have hmeasX (i) : Measurable (X₀ i) :=
    ((U i).contMDiff.continuous.measurable.sub_const _).div_const _
  have hmeasY (i) : Measurable (Y₀ i) := (V i).contMDiff.continuous.measurable.div_const _
  have hboth (i) :
      let N := ν t (τ i)
      let D₁ := normGradSqFun (g (τ i)) (u i (τ i))
      let D₂ := normGradSqFun (g (τ i)) (V i)
      Integrable D₁ N ∧ Integrable D₂ N ∧
      Integrable (fun x => X₀ i x ^ 2) N ∧ Integrable (fun x => Y₀ i x ^ 2) N ∧
      (∫ x, X₀ i x ^ 2 ∂N) ≤ 2 * (∫ x, D₁ x ∂N) ∧ (∫ x, D₁ x ∂N) ≤ 1 ∧
      (∫ x, Y₀ i x ^ 2 ∂N) ≤ 2 * (∫ x, D₂ x ∂N) ∧
      (∫ x, D₂ x ∂N) ≤ 2 * ((∫ x, err i x ∂N) + 1) := by
    obtain ⟨hq₁, _, _, _, _, _, _, _, hie, _, _, _, hY, ⟨K,hK⟩, _⟩ := htime i
    have hq0 : 0 < q' i := by linarith only [hq₁.1, (hsrc i).2.2.2.1]
    have hsqrt := Real.sqrt_pos.mpr hq0
    have hzero : (∫ x, V i x ∂ν t (τ i)) = 0 := by
      change (∫ x, V i x / Real.sqrt (q' i) ∂ν t (τ i)) = 0 at hY
      rw [integral_div] at hY
      exact (div_eq_zero_iff.mp hY).resolve_right hsqrt.ne'
    have hsup (x) : |V i x| ≤ |K| * Real.sqrt (q' i) := by
      have h := (hK x).2
      change |V i x / Real.sqrt (q' i)| ≤ K at h
      rw [abs_div, abs_of_pos hsqrt] at h
      exact (div_le_iff₀ hsqrt).mp (h.trans (le_abs_self K))
    have hreg := hk (τ i) ⟨(hta i).1.le, (hta i).2⟩
    have hv := native_pair_moments S G j hS hG (τ i) T (k (τ i)) hreg.1 hreg.2.1
      (γ t) (U i) (V i) ‖f i‖ (norm_nonneg _) ((hu i).2.1 _ (hτ i))
      ⟨_, mul_nonneg (abs_nonneg _) hsqrt.le, hsup⟩ hzero hie
    have hmu := hmean i t
    unfold ν at hmu
    dsimp only at hv
    rw [show T - τ i = q' i from sub_sub_cancel T (q' i), hmu] at hv
    exact hv
  refine ⟨q', V, hmono', hq', htime, henergy, herr, hsmall, ?_, hboth, ?_, hal⟩
  · exact native_shifted_family S G j (Set.rangeFactorization J) hS hG hj₂.continuous a T k
      (fun s h => (hk s ⟨h.1.le, h.2⟩).1) hj₆ γ l t C' q' U w ht'.1.le
      (zero_le_one.trans hC') hta hprob hiso (fun i =>
        ⟨‖f i‖, norm_nonneg _, (hu i).2.1 _ (hτ i)⟩) (fun i => (hend i).1) hmean hal
  · filter_upwards [herr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi
    obtain ⟨_, _, ix, iy, hx, hx', hy, hy'⟩ := hboth i
    change (∫ x, err i x ∂ν t (τ i)) < 1 / 2 at hi
    have hsum : (∫ x, X₀ i x ^ 2 ∂ν t (τ i)) + (∫ x, Y₀ i x ^ 2 ∂ν t (τ i)) ≤ 8 := by
      linarith only [hx, hx', hy, hy', hi]
    exact ⟨hsum, native_box_mass (ν t (τ i)) (hprob i t) (X₀ i) (Y₀ i)
      (hmeasX i) (hmeasY i) ix iy hsum⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_profile_geometry))

end DifferentialGeometry.PDE.RicciFlow
end
