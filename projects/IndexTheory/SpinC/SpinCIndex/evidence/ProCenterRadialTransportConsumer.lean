import IndexTheory.SpinCIndex.RadialParallelTransport

/-! Joint radial transport with the geometric center held fixed. The parameter
is the genuine OPEN center chart times the open vector domain. This constructs
one transport family; it does not select independent fixed-center witnesses. -/

noncomputable section
open Bundle Set DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProCenterRadialTransportConsumer

variable {E H M D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The actual center is unchanged under radial scaling; only the vector scales.
Smoothness is required on the given open product domain, not globally. -/
theorem contMDiffOn_center_radial_family
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens D)
    (hU : StarConvex ℝ 0 (U : Set D)) (Φ : M → D → M)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, D)) I ∞ (Function.uncurry Φ)
      ((S : Set M) ×ˢ (U : Set D))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, D))) I ∞
      (fun z : ℝ × (S × U) => Φ z.2.1 (z.1 • (z.2.2 : D)))
      (Icc 0 1 ×ˢ univ) := by
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, D))) I ∞
      (fun z : ℝ × (S × U) => (z.2.1 : M)) :=
    contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_snd)
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, D))) 𝓘(ℝ, D) ∞
      (fun z : ℝ × (S × U) => z.1 • (z.2.2 : D)) :=
    contMDiff_fst.smul (contMDiff_subtype_val.comp (contMDiff_snd.comp contMDiff_snd))
  apply hΦ.comp (hp.prodMk hv).contMDiffOn
  intro z hz
  exact ⟨z.2.1.property, hU.smul_mem z.2.2.property hz.1.1 hz.1.2⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private local instance : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (V x)

variable [IsContMDiffRiemannianBundle I 1 F V]

/-- Construct ONE joint complex unitary transport over an open center family.
The original connection, both smooth atlas evaluations and actual parallel
laws are retained. Center fibers vary with p and are tied by gamma(0,p,v)=p. -/
theorem exists_center_radial_complex_unitary_transport
    (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hmetric : cov.IsMetricCompatible)
    (hcomplex : ∀ (a : ℂ) (σ : ∀ y, V y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y → cov (a • σ) y = a • cov σ y)
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens D)
    (hU : StarConvex ℝ 0 (U : Set D)) (Φ : M → D → M)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, D)) I ∞ (Function.uncurry Φ)
      ((S : Set M) ×ˢ (U : Set D)))
    (hzero : ∀ p ∈ S, Φ p 0 = p) :
    let γ : ℝ → (S × U) → M := fun t z => Φ z.1 (t • (z.2 : D))
    ∃ T : ∀ t : ℝ, ∀ z : S × U, V (γ 0 z) ≃L[ℝ] V (γ t z),
      (∀ z : S × U, γ 0 z = (z.1 : M)) ∧
      (∀ z : S × U, γ 1 z = Φ z.1 z.2) ∧
      (∀ z : S × U, ∀ v : V (γ 0 z), T 0 z v = v) ∧
      (∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, D))).prod 𝓘(ℝ, F))
          (I.prod 𝓘(ℝ, F)) ∞
          (fun z : (ℝ × (S × U)) × F =>
            (⟨γ z.1.1 z.1.2, T z.1.1 z.1.2 (e.symmL ℝ (γ 0 z.1.2) z.2)⟩ : TotalSpace F V))
          {z | z.1.1 ∈ Icc 0 1 ∧ γ 0 z.1.2 ∈ e.baseSet}) ∧
      (∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, D))).prod 𝓘(ℝ, F))
          (I.prod 𝓘(ℝ, F)) ∞
          (fun z : (ℝ × (S × U)) × F =>
            (⟨γ 0 z.1.2, (T z.1.1 z.1.2).symm
              (e.symmL ℝ (γ z.1.1 z.1.2) z.2)⟩ : TotalSpace F V))
          {z | z.1.1 ∈ Icc 0 1 ∧ γ z.1.1 z.1.2 ∈ e.baseSet}) ∧
      (∀ z : S × U, ∀ v : V (γ 0 z), ∀ t ∈ Icc 0 1,
        cov.derivAlongWithin (fun t => γ t z) (fun t => T t z v) (Icc 0 1) t = 0) ∧
      (∀ z : S × U, ∀ v : V (γ 0 z), cov.IsPiecewiseParallelOn
        (fun t => γ t z) (fun t => T t z v) 0 1) ∧
      (∀ t ∈ Icc 0 1, ∀ z : S × U, ∀ a : ℂ, ∀ v : V (γ 0 z),
        T t z (a • v) = a • T t z v) ∧
      (∀ t ∈ Icc 0 1, ∀ z : S × U, ∀ v w : V (γ 0 z),
        inner ℂ (T t z v) (T t z w) = inner ℂ v w) ∧
      (∀ h₀ : (0 : D) ∈ U, ∀ p : S, ∀ t ∈ Icc 0 1,
        ∀ v : V (γ 0 (p, ⟨0, h₀⟩)), HEq (T t (p, ⟨0, h₀⟩) v) v) := by
  dsimp only
  obtain ⟨T, hT₀, hTf, hTi, hTpar, hTpiece, hTc, hTh⟩ :=
    exists_complex_unitary_parallel_transport_on_Icc (P := S × U) (IP := I.prod 𝓘(ℝ, D))
      (γ := fun t z => Φ z.1 (t • (z.2 : D))) cov hcov hmetric hcomplex
      (by constructor <;> norm_num : (0 : ℝ) ∈ Icc 0 1)
      (contMDiffOn_center_radial_family S U hU Φ hΦ)
  refine ⟨T, ?_, (by intro z; rw [one_smul]), hT₀, hTf, hTi,
    hTpar, hTpiece, hTc, hTh, ?_⟩
  · intro z
    rw [zero_smul]
    exact hzero z.1 z.1.property
  · intro h₀ p t ht v
    exact parallelTransport_constant_curve_heq (γ := fun s => Φ p (s • (0 : D)))
      (x := (p : M)) (a := 0) (b := 1) (t₀ := 0) cov hcov
      (fun s => by rw [smul_zero]; exact hzero p p.property)
      (by constructor <;> norm_num)
      (fun s => T s (p, ⟨0, h₀⟩)) (hT₀ (p, ⟨0, h₀⟩))
      (hTpiece (p, ⟨0, h₀⟩)) ht v

#check @contMDiffOn_center_radial_family
#print axioms contMDiffOn_center_radial_family
#check @exists_center_radial_complex_unitary_transport
#print axioms exists_center_radial_complex_unitary_transport
end IndexTheory.SpinCIndex.ProCenterRadialTransportConsumer
