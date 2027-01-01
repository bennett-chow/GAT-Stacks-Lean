import Continuation.SignatureJointGeometry.All
/-! Consumers for joint inverse coordinates, domain margins and actual endpoint transport. -/
noncomputable section
open Bundle Manifold Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

-- The actual local logarithm contracts linearly along the full radial unit segment.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] {c : M} (hc : c ∈ e.baseSet) :
    ∃ S : Set M, c ∈ S ∧ ∃ r > 0,
      ∃ χ : OpenPartialHomeomorph (M × E) (M × M),
        χ.source = S ×ˢ Metric.ball 0 (2 * r) ∧
        ∀ x ∈ S, ∀ v : E, ‖v‖ < 2 * r → ∀ t ∈ Icc (0 : ℝ) 1,
          χ.symm (x, expMap g x (e.symmL ℝ x (t • v))) = (x, t • v) := by
  obtain ⟨S, -, hcS, -, r, hr, χ, hs, -, hf, -⟩ :=
    exists_expMap_trivialization_chart g e hc isOpen_univ (mem_univ _)
  refine ⟨S, hcS, r, hr, χ, hs, ?_⟩
  intro x hx v hv t ht
  have hm : (x, t • v) ∈ χ.source := by
    rw [hs]
    refine ⟨hx, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
  rw [← hf _ hm]
  exact χ.left_inv hm

-- The jointly smooth logarithm gives the original exponential right inverse with its true center.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] {c : M} (hc : c ∈ e.baseSet) :
    ∃ U : Set (M × M), IsOpen U ∧ (c, c) ∈ U ∧ ∃ L : M × M → E,
      ContMDiffOn (I.prod I) 𝓘(ℝ, E) ∞ L U ∧ L (c, c) = 0 ∧
      ∀ q ∈ U, expMap g q.1 (e.symmL ℝ q.1 (L q)) = q.2 := by
  obtain ⟨S, -, hcS, -, r, -, χ, -, -, hf, -, hi, -, -, hb, hz⟩ :=
    exists_expMap_trivialization_chart g e hc isOpen_univ (mem_univ _)
  refine ⟨χ.target, χ.open_target, (hz c hcS).1, fun q => (χ.symm q).2,
    contMDiff_snd.comp_contMDiffOn hi, congrArg Prod.snd (hz c hcS).2, ?_⟩
  intro q hq
  have h := χ.right_inv hq
  rw [hf _ (χ.map_target hq)] at h
  have h' := congrArg Prod.snd h
  rwa [hb q hq] at h'

-- The produced domain controls both extended time endpoints, not only the open unit segment.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] {c : M} (hc : c ∈ e.baseSet)
    {B : Set M} (hB : IsOpen B) (hcB : c ∈ B) :
    let κ := extChartAt I c
    ∃ Ω : Set (E × E), IsOpen Ω ∧ (κ c, 0) ∈ Ω ∧
      ∀ p ∈ Ω, ∀ t ∈ ({-1, 2} : Set ℝ),
        expMap g (κ.symm p.1) (e.symmL ℝ (κ.symm p.1) (t • p.2)) ∈ B := by
  dsimp only
  obtain ⟨Ω, hΩ, hcΩ, -, -, -, hcover⟩ := exists_expMap_radial_chart_domain g e hc hB hcB
  refine ⟨Ω, hΩ, hcΩ, fun p hp t ht => (hcover p hp t ?_).1⟩
  rcases ht with ht | ht
  · subst t
    constructor <;> norm_num
  · simp only [mem_singleton_iff] at ht
    subst t
    constructor <;> norm_num

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

-- Both genuine inverse laws hold for the time-one family over one open parameter neighborhood.
example (cov : CovariantDerivative I F V) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (f : Trivialization F (π F V)) [MemTrivializationAtlas f]
    {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    ∃ Ω : Set (E × E), IsOpen Ω ∧ ((extChartAt I c) c, 0) ∈ Ω ∧
      ∃ Φ : (E × E) → ℝ → F →L[ℝ] F,
        ContDiffOn ℝ ∞ (fun p => Φ p 1) Ω ∧
        ContDiffOn ℝ ∞ (fun p => (Φ p 1).inverse) Ω ∧
        (∀ p ∈ Ω, Φ p 0 = ContinuousLinearMap.id ℝ F) ∧
        ∀ p ∈ Ω, ∀ v : F, (Φ p 1).inverse (Φ p 1 v) = v ∧
          Φ p 1 ((Φ p 1).inverse v) = v := by
  obtain ⟨Ω, hΩ, hcΩ, -, -, -, -, Φ, hΦ, hinit, hinv, hinvs, -⟩ :=
    cov.exists_expMap_radial_parallel_fundamental hcov g e f hc hcf
  have ht : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  refine ⟨Ω, hΩ, hcΩ, Φ,
    hΦ.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hp => ⟨hp, ht⟩),
    hinvs.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hp => ⟨hp, ht⟩),
    hinit, ?_⟩
  intro p hp v
  exact ⟨(hinv p hp 1 ht).inverse_apply_self v, (hinv p hp 1 ht).self_apply_inverse v⟩

-- The actual covariant derivative vanishes on the closed unit segment, including both ends.
example (cov : CovariantDerivative I F V) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (f : Trivialization F (π F V)) [MemTrivializationAtlas f]
    {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    let κ := extChartAt I c
    let γ : (E × E) → ℝ → M := fun p t =>
      expMap g (κ.symm p.1) (e.symmL ℝ (κ.symm p.1) (t • p.2))
    ∃ Ω : Set (E × E), IsOpen Ω ∧ (κ c, 0) ∈ Ω ∧
      ∃ Φ : (E × E) → ℝ → F →L[ℝ] F,
        (∀ p ∈ Ω, Φ p 0 = ContinuousLinearMap.id ℝ F) ∧
        ∀ p ∈ Ω, ∀ v : F, ∀ t ∈ Icc (0 : ℝ) 1,
          cov.derivAlongWithin (γ p)
            (fun s => f.symmL ℝ (γ p s) (Φ p s v)) (Icc (0 : ℝ) 1) t = 0 := by
  dsimp only
  obtain ⟨Ω, hΩ, hcΩ, -, -, -, -, Φ, -, hinit, -, -, hlift, hpar⟩ :=
    cov.exists_expMap_radial_parallel_fundamental hcov g e f hc hcf
  refine ⟨Ω, hΩ, hcΩ, Φ, hinit, ?_⟩
  intro p hp v t ht
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hpath : ContDiff ℝ ∞ (fun s : ℝ => ((p, s), v)) :=
    (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have hZ := (hlift.comp hpath.contMDiff.contMDiffOn
    (fun _ hs => ⟨⟨hp, hs⟩, mem_univ v⟩)).mdifferentiableOn (by simp)
  exact cov.derivAlongWithin_eq_zero_mono (hZ t (hsub ht)) hsub
    (hpar p hp v t (hsub ht))
