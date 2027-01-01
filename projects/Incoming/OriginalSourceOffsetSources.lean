/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSourceOffset
import OriginalWeightedTimeSources

/-! # Choose and center the common physical sources -/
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
def nativeClockPair {D : RealTimeInterval}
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
    ∀ L : ℝ, 0 ≤ L → ∀ᶠ i in atTop, ∀ z ∈ Icc 0 L,
      y + z * √(q i) ≤ l ∧
      |(∫ x, X i x ∂ν (y + z * √(q i)) (t i)) - z| ≤ C * ((1 : ℝ) / 2) ^ (i + 1) * L

/-- Keep the longitudinal data on the whole segment. The transverse
path at each index is available before choosing any observation lags. -/
def nativeSampledWitnesses {D : RealTimeInterval}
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
        nativeClockPair S a T B l y C (fun b => ν (γ b)) (ρ (γ y)) r lam w u ∧
        ∀ L : ℝ, 0 ≤ L → ∀ᶠ i in atTop, ∀ q ∈ Icc (lam i / 32) (lam i / 16), ∀ z ∈ Icc 0 L,
          y + z * √q ≤ l ∧
          |(w i (y + z * √q) - w i y) / √q - z| ≤ C * ((1 : ℝ) / 2) ^ (i + 1) * L

/-- No heat, trace, curvature action, or comparison metric is supplied
on the completion. All estimates below use one and the same k. -/
def nativeSampledGeometryContract {D : RealTimeInterval}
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
            (0 < l → nativeSampledWitnesses S G j a T B l γ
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

omit [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma normalized_pair (N : ℝ → Measure M) (y q : ℝ) (w : ℝ → ℝ)
    (u v : Sc) (K L : ℝ) (hn : ∀ b, IsProbabilityMeasure (N b))
    (hq : 0 < q) (hu : ∀ x, |u x| ≤ K) (hv : ∀ x, |v x| ≤ L)
    (hmean : ∀ b, (∫ x, u x ∂N b) = w b) (hz : (∫ x, v x ∂N y) = 0) :
    let X := fun x => (u x - w y) / Real.sqrt q
    let Y := fun x => v x / Real.sqrt q
    Integrable X (N y) ∧ Integrable Y (N y) ∧
    (∫ x, X x ∂N y) = 0 ∧ (∫ x, Y x ∂N y) = 0 ∧
    (∃ D : ℝ, ∀ x, |X x| ≤ D ∧ |Y x| ≤ D) ∧
    ∀ b, Integrable X (N b) ∧ (∫ x, X x ∂N b) = (w b - w y) / Real.sqrt q := by
  intro X Y
  have hx (b) := native_source_offset (N y) (N b) (hn y) (hn b) u K (w y) q
    u.contMDiff.continuous.measurable hu (hmean y) hq
  have hy := native_source_offset (N y) (N y) (hn y) (hn y) v L 0 q
    v.contMDiff.continuous.measurable hv hz hq
  simp only [sub_zero, abs_zero, add_zero] at hy
  refine ⟨(hx y).1, hy.1, (hx y).2.2.2.1, hy.2.2.2.1,
    ⟨max ((K + |w y|) / Real.sqrt q) (L / Real.sqrt q), fun x =>
      ⟨((hx y).2.2.1 x).trans (le_max_left _ _), (hy.2.2.1 x).trans (le_max_right _ _)⟩⟩,
      fun b => ⟨(hx b).2.1, ?_⟩⟩
  rw [← hmean b]
  exact (hx b).2.2.2.2

omit [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M] in
private lemma transverse_slice {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (ν : ℝ → Measure M)
    (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (T l ε : ℝ) (u : ℝ → Sc)
    (h : nativeTransversePath S ν P T l ε u) (t : ℝ) (hl : 0 < l)
    (ht : t ∈ Ico (T - l / 4) T) :
    ∃ v : Sc, (∫ x, v x ∂ν t) = 0 ∧ (∃ L : ℝ, ∀ x, |v x| ≤ L) ∧
      let g := S.family.metric t
      let Z := fun x => gradFun g v x -
        ComplexManifold.canonicalRealTangentJ x (gradFun g (u t) x)
      let err := fun x => g.inner x (Z x) (Z x)
      Integrable err (ν t) ∧ (∫ x, err x ∂ν t) ≤ ε := by
  obtain ⟨s, _, hs, _, f, V, _, _, _, hV, _, herr⟩ := h
  have hst : t ∈ Ioo s T := ⟨by linarith only [hs, ht.1, hl], ht.2⟩
  exact ⟨V t, (hV t hst).1, ⟨2 * ‖f‖, fun x => ((hV t hst).2 x).2⟩, herr t ht⟩

/-- A single representative family gives the selected physical sources,
their normalized means and alignment at every fixed offset scale. -/
theorem native_sampled_geometry {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeSampledGeometryContract S := by
  intro hS α a T B q C W h φ v ψ n μ hα ha hB hφ hR hlog hq hC hw hs ho hh hm hψ hp
    lc pm X ι G
  obtain ⟨hc, j, hj, K₀, h₀, P, F, k, hk, hν, hρ, hrest⟩ :=
    native_paired_geometry S hS α a T B q C W h φ v ψ hα ha hB hφ hR hlog hq hC hw
      hs ho hh hm hψ
  let : CompactSpace X := hc
  choose ρ hf he hi htail using hρ
  have hsc (t : ℝ) (ht : t ∈ Ico a T) : ∀ x, -B ≤ S.scalar t x :=
    hR t ⟨hα.trans_le ht.1, ht.2⟩
  have hka := (hk a ⟨le_rfl, ha⟩).1
  have hb (s : ℝ) (h₁ : s ∈ Ioo a T) (b : ℝ) (h₂ : b ∈ Ioo s T) :
      nativeSublevelGeometry S s b :=
    native_log_sublevels S s b (hka.2.2.1.2 s b h₁.1 h₂.1 h₂.2).1
  have hselect := native_tensor_sampling S hS a T B hB hsc G j P k ρ
    (fun t ht => ⟨(hk t ht).1, (hk t ht).2.1, (hk t ht).2.2.2.2⟩) hb
    (fun z => (hν z).1) (fun z r hr => (he z r hr).1) K₀ (q / (q - 1)) hf
  refine ⟨hc, j, hj, K₀, h₀, P, F, k, hk, hν, ρ, fun z =>
    ⟨hf z, he z, hi z, htail z⟩, ?_⟩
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
  obtain ⟨ht', C', d, hC', hd, hdlim, hen, htrans, hsamp, halign⟩ := ht
  refine ⟨ht', C', d, hC', hd, hdlim, hen, htrans, hsamp, ?_, halign⟩
  let z := γ t
  let ν := fun b s => nativeRowMeasure (μ s) (k s (γ b))
  let w := fun i b => ∫ x, f i x ∂ν b (r i)
  obtain ⟨ε, hε, hpaths⟩ := htrans
  obtain ⟨q', hm', hq, htime, henergy, hsmall⟩ := hselect z
    ((htail z).2.2 (1 / 32) (1 / 16) (by norm_num) (by norm_num))
    r lam d u (fun _ => univ) hlim hdlim (fun i => ⟨(hsrc i).1, (hsrc i).2.2.2⟩)
    (fun i => (hen i).1) (fun i => (hu i).2.2.2 z) (fun _ => ae_of_all _ (fun _ => mem_univ _))
  let τ := fun i => T - q' i
  have hq' (i) : 0 < q' i := by
    linarith only [(htime i).1.1, (hsrc i).2.2.2.1]
  have hτ (i) : τ i ∈ Ioo (r i) T ∩ Ico (T - lam i / 4) T := (htime i).2.2.1
  choose V hzero hbound herr using fun i =>
    transverse_slice S (ν t) P T (lam i) (ε i) (u i) (hpaths i) (τ i)
      (hsrc i).2.2.2.1 (hτ i).2
  choose L hL using hbound
  have hprob (i b) : IsProbabilityMeasure (ν b (τ i)) :=
    (hν (γ b)).1.1 _ ⟨((hsrc i).1.1.trans (hτ i).1.1).le, (hτ i).1.2⟩
  have hmeans (i) := normalized_pair (fun b => ν b (τ i)) t (q' i) (w i)
    (u i (τ i)) (V i) ‖f i‖ (L i) (hprob i) (hq' i)
    (fun x => ((hu i).2.1 _ (hτ i).1 x).1) (hL i)
    (fun b => (hu i).2.2.1 _ (hτ i).1 (γ b)) (hzero i)
  refine ⟨q', V, hm', hq, ?_, henergy, ?_, hsmall, ?_⟩
  · intro i
    obtain ⟨hi', _, hτ', hf', hr', hh', ha', hfi, hri⟩ := htime i
    exact ⟨hi', hτ', hf', hr', hh', ha', hfi, hri, (herr i).1, hmeans i⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
      (fun i => integral_nonneg fun x => metric_inner_self_nonneg (S.family.metric (τ i)) x _)
      (fun i => (herr i).2)
  · intro b hb'
    filter_upwards [halign b hb'] with i hi'
    intro a' ha'
    have hv := hi' (q' i) (htime i).1 a' ha'
    refine ⟨hv.1, ?_⟩
    have heq := ((hmeans i).2.2.2.2.2 (t + a' * Real.sqrt (q' i))).2
    exact (congrArg (fun v => |v - a'|) heq).le.trans hv.2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_sampled_geometry))

end DifferentialGeometry.PDE.RicciFlow
end
