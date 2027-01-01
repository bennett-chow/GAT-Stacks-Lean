import IndexTheory.SpinCIndex.ComplexParallelTransport
import IndexTheory.SpinCIndex.ConnectionCurveReparam
import Mathlib.Analysis.Convex.Star
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Smooth complex unitary transport on actual radial curves

The pinned metric transport is reused with its original real maps, bundle
atlas, norm, forward/inverse joint smoothness and parallel equation. Uniqueness
proves complex linearity; the original real metric identity then proves the
complex Hermitian identity. Radial specialization needs smoothness only on an
open star-shaped parameter domain. Its central ray is the identity when the
origin belongs to that domain.

The smooth-connection witness is an explicit geometric input. Constructing an
endpoint coframe in a chosen normal chart, proving its radial section identity
and tying its curvature to the original spin-c frame remain separate work.
-/

noncomputable section
open Bundle Set DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private local instance : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (V x)

variable [IsContMDiffRiemannianBundle I 1 F V]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [FiniteDimensional ℝ EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] [BoundarylessManifold IP P]

/-- The original real metric transport is complex linear and Hermitian,
with the same joint forward and inverse smoothness. -/
theorem exists_complex_unitary_parallel_transport_on_Icc
    (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hmetric : cov.IsMetricCompatible)
    (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y → cov (c • σ) y = c • cov σ y)
    {γ : ℝ → P → M} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun q : ℝ × P => γ q.1 q.2) (Icc a b ×ˢ univ)) :
    ∃ T : ∀ t : ℝ, ∀ p : P, V (γ t₀ p) ≃L[ℝ] V (γ t p),
      (∀ p : P, ∀ v : V (γ t₀ p), T t₀ p v = v) ∧
      (∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
          (fun q : (ℝ × P) × F =>
            (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2 (e.symmL ℝ (γ t₀ q.1.2) q.2)⟩ : TotalSpace F V))
          {q | q.1.1 ∈ Icc a b ∧ γ t₀ q.1.2 ∈ e.baseSet}) ∧
      (∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
          (fun q : (ℝ × P) × F =>
            (⟨γ t₀ q.1.2, (T q.1.1 q.1.2).symm
              (e.symmL ℝ (γ q.1.1 q.1.2) q.2)⟩ : TotalSpace F V))
          {q | q.1.1 ∈ Icc a b ∧ γ q.1.1 q.1.2 ∈ e.baseSet}) ∧
      (∀ p : P, ∀ v : V (γ t₀ p), ∀ t ∈ Icc a b,
        cov.derivAlongWithin (fun t => γ t p) (fun t => T t p v) (Icc a b) t = 0) ∧
      (∀ p : P, ∀ v : V (γ t₀ p), cov.IsPiecewiseParallelOn
        (fun t => γ t p) (fun t => T t p v) a b) ∧
      (∀ t ∈ Icc a b, ∀ p : P, ∀ c : ℂ, ∀ v : V (γ t₀ p),
        T t p (c • v) = c • T t p v) ∧
      (∀ t ∈ Icc a b, ∀ p : P, ∀ v w : V (γ t₀ p),
        inner ℂ (T t p v) (T t p w) = inner ℂ v w) := by
  obtain ⟨T, hT₀, hTf, hTi, hTpar, hTinner⟩ :=
    hmetric.exists_parallel_transport_on_Icc hcov ht₀ hγ
  have hslice (p : P) : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun t => γ t p) (Icc a b) :=
    hγ.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ ht => ⟨ht, mem_univ p⟩)
  have hparallel (p : P) (v : V (γ t₀ p)) :
      cov.IsPiecewiseParallelOn (fun t => γ t p) (fun t => T t p v) a b := by
    apply CovariantDerivative.IsPiecewiseParallelOn.of_parallel (hslice p) _ (hTpar p v)
    let e := trivializationAt F V (γ t₀ p)
    have he : γ t₀ p ∈ e.baseSet := mem_baseSet_trivializationAt F V (γ t₀ p)
    let v₀ := e.continuousLinearMapAt ℝ (γ t₀ p) v
    have harg : ContMDiff 𝓘(ℝ, ℝ)
        ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) ∞ (fun s : ℝ => ((s, p), v₀)) :=
      (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
    have h := (hTf e).comp (harg.contMDiffOn (s := Icc a b)) (fun _ hs => ⟨hs, he⟩)
    simpa only [Function.comp_def, v₀, e.symmL_continuousLinearMapAt he] using
      h.mdifferentiableOn (by simp)
  refine ⟨T, hT₀, hTf, hTi, hTpar, hparallel, ?_, ?_⟩
  · intro t ht p c v
    exact parallelTransport_complex_smul (γ := fun t => γ t p) cov hcov hcomplex ht₀ (fun t => T t p)
      (hT₀ p) (hparallel p) ht c v
  · intro t ht p v w
    have hn (z : V (γ t₀ p)) : ‖T t p z‖ = ‖z‖ := by
      have h := hTinner t ht p z z
      simp only [real_inner_self_eq_norm_sq] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
    exact (complexParallelTransportIsometry (γ := fun t => γ t p) cov hcov hcomplex ht₀ (fun t => T t p)
      (hT₀ p) (hparallel p) ht hn).inner_map_map v w

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ D] in
/-- Joint smoothness of the actual radial curves on the whole time interval
and the open parameter domain. No smoothness outside that domain is required. -/
theorem contMDiffOn_radial_parameter_family
    (U : TopologicalSpace.Opens D) (hU : StarConvex ℝ 0 (U : Set D))
    {Φ : D → M} (hΦ : ContMDiffOn 𝓘(ℝ, D) I ∞ Φ U) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, D)) I ∞
      (fun q : ℝ × U => Φ (q.1 • (q.2 : D))) (Icc 0 1 ×ˢ univ) := by
  apply hΦ.comp
    ((contMDiff_fst.smul (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffOn)
  intro q hq
  exact hU.smul_mem q.2.property hq.1.1 hq.1.2

/-- A smooth Hermitian radial transport family is constructed from the
original metric-compatible complex connection and the actual radial curves.
The same real equivalences supply all forward/inverse values and equations. -/
theorem exists_radial_complex_unitary_transport
    (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hmetric : cov.IsMetricCompatible)
    (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y → cov (c • σ) y = c • cov σ y)
    (U : TopologicalSpace.Opens D) (hU : StarConvex ℝ 0 (U : Set D))
    {Φ : D → M} (hΦ : ContMDiffOn 𝓘(ℝ, D) I ∞ Φ U) :
    let γ : ℝ → U → M := fun t p => Φ (t • (p : D))
    ∃ T : ∀ t : ℝ, ∀ p : U, V (γ 0 p) ≃L[ℝ] V (γ t p),
      (∀ p : U, γ 0 p = Φ 0) ∧
      (∀ p : U, γ 1 p = Φ (p : D)) ∧
      (∀ p : U, ∀ v : V (γ 0 p), T 0 p v = v) ∧
      (∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, D)).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
          (fun q : (ℝ × U) × F =>
            (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2 (e.symmL ℝ (γ 0 q.1.2) q.2)⟩ : TotalSpace F V))
          {q | q.1.1 ∈ Icc 0 1 ∧ γ 0 q.1.2 ∈ e.baseSet}) ∧
      (∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, D)).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
          (fun q : (ℝ × U) × F =>
            (⟨γ 0 q.1.2, (T q.1.1 q.1.2).symm
              (e.symmL ℝ (γ q.1.1 q.1.2) q.2)⟩ : TotalSpace F V))
          {q | q.1.1 ∈ Icc 0 1 ∧ γ q.1.1 q.1.2 ∈ e.baseSet}) ∧
      (∀ p : U, ∀ v : V (γ 0 p), ∀ t ∈ Icc 0 1,
        cov.derivAlongWithin (fun t => γ t p) (fun t => T t p v) (Icc 0 1) t = 0) ∧
      (∀ p : U, ∀ v : V (γ 0 p), cov.IsPiecewiseParallelOn
        (fun t => γ t p) (fun t => T t p v) 0 1) ∧
      (∀ t ∈ Icc 0 1, ∀ p : U, ∀ c : ℂ, ∀ v : V (γ 0 p),
        T t p (c • v) = c • T t p v) ∧
      (∀ t ∈ Icc 0 1, ∀ p : U, ∀ v w : V (γ 0 p),
        inner ℂ (T t p v) (T t p w) = inner ℂ v w) ∧
      (∀ h₀ : (0 : D) ∈ U, ∀ t ∈ Icc 0 1, ∀ v : V (γ 0 ⟨0, h₀⟩),
        HEq (T t ⟨0, h₀⟩ v) v) := by
  dsimp only
  obtain ⟨T, hT⟩ := exists_complex_unitary_parallel_transport_on_Icc (P := U) (IP := 𝓘(ℝ, D))
    (γ := fun t p => Φ (t • (p : D))) cov hcov hmetric hcomplex
    (by constructor <;> norm_num : (0 : ℝ) ∈ Icc 0 1)
    (contMDiffOn_radial_parameter_family U hU hΦ)
  rcases hT with ⟨hT₀, hTf, hTi, hTpar, hTpiece, hTc, hTh⟩
  refine ⟨T, (by intro p; rw [zero_smul]), (by intro p; rw [one_smul]),
    hT₀, hTf, hTi, hTpar, hTpiece, hTc, hTh, ?_⟩
  intro h₀ t ht v
  exact parallelTransport_constant_curve_heq (γ := fun s => Φ (s • (0 : D)))
    (x := Φ 0) (a := 0) (b := 1) (t₀ := 0) cov hcov
    (fun s => by simp) (by constructor <;> norm_num)
    (fun s => T s ⟨0, h₀⟩) (hT₀ ⟨0, h₀⟩) (hTpiece ⟨0, h₀⟩) ht v

end IndexTheory.SpinCIndex
