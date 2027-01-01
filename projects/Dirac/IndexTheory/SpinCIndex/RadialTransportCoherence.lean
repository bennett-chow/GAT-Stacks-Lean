import IndexTheory.SpinCIndex.ConnectionCurveReparam
import IndexTheory.SpinCIndex.RadialParallelTransport
import IndexTheory.SpinCIndex.RadialConnectionGauge

/-!
# Radial transport coherence and endpoint coframe gauge

For the same original smooth connection, parallel uniqueness proves the
radial scaling law for the actual transport family along `Phi(t • v)`.
A fixed center vector is represented in the actual bundle atlas, retaining
all source-fiber identifications. Endpoint section values then imply the
original parallel equation and radial gauge of the defined column form.

This module does not construct the endpoint coframe or prove its local
smoothness. Those inputs and the geometric connection smoothness producer
remain explicit obligations of the four-dimensional spin-c application.
-/

noncomputable section
open Bundle Set DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex

section Real

variable {E H M F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- Reparameterization uniqueness with the actual equality of base curves.
The heterogeneous equality only identifies the proved equal base fibers. -/
theorem parallel_section_reparam_heq
    (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {γ δ : ℝ → M} {Z : ∀ s : ℝ, V (γ s)} {f : ℝ → ℝ}
    {W : ∀ t : ℝ, V (δ t)} {S : Set ℝ} {a b t₀ : ℝ}
    (hδ : ∀ t, δ t = γ (f t)) (hab : a < b) (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ S)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) S)
    (hZpar : ∀ s ∈ S, cov.derivAlongWithin γ Z S s = 0)
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) (hmap : MapsTo f (Icc a b) S)
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨δ t, W t⟩ : TotalSpace F V)) (Icc a b))
    (hWpar : ∀ t ∈ Icc a b, cov.derivAlongWithin δ W (Icc a b) t = 0)
    (hinit : HEq (W t₀) (Z (f t₀))) : ∀ t ∈ Icc a b, HEq (W t) (Z (f t)) := by
  have hδ' : δ = fun t => γ (f t) := funext hδ
  subst δ
  intro t ht
  exact heq_of_eq (parallel_section_reparam_unique cov hcov hab ht₀ hγ hZ hZpar hf hmap
    hW hWpar (eq_of_heq hinit) t ht)

variable [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Parallel sections on the two actual radial curves agree after scaling.
No radial transport composition or endpoint-frame equality is assumed. -/
theorem parallel_section_radial_scaling_heq
    (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {Φ : D → M} (v : D) (r : ℝ) (hr : r ∈ Icc 0 1)
    (Z : ∀ t : ℝ, V (Φ (t • v)))
    (W : ∀ t : ℝ, V (Φ (t • (r • v))))
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => Φ (t • v)) (Icc 0 1))
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨Φ (t • v), Z t⟩ : TotalSpace F V)) (Icc 0 1))
    (hZpar : ∀ t ∈ Icc 0 1,
      cov.derivAlongWithin (fun s : ℝ => Φ (s • v)) Z (Icc 0 1) t = 0)
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨Φ (t • (r • v)), W t⟩ : TotalSpace F V)) (Icc 0 1))
    (hWpar : ∀ t ∈ Icc 0 1,
      cov.derivAlongWithin (fun s : ℝ => Φ (s • (r • v))) W (Icc 0 1) t = 0)
    (hinit : HEq (W 0) (Z (r * 0))) : ∀ t ∈ Icc 0 1, HEq (W t) (Z (r * t)) := by
  apply parallel_section_reparam_heq (γ := fun t : ℝ => Φ (t • v))
    (δ := fun t : ℝ => Φ (t • (r • v))) (f := fun t : ℝ => r * t)
    (Z := Z) (W := W) (t₀ := 0) cov hcov
  · intro t
    rw [smul_smul, mul_comm]
  · norm_num
  · constructor <;> norm_num
  · exact hγ
  · exact hZ
  · exact hZpar
  · exact (contDiff_const.mul contDiff_id).contDiffOn
  · intro t ht
    exact ⟨mul_nonneg hr.1 ht.1, by nlinarith [hr.1, hr.2, ht.1, ht.2]⟩
  · exact hW
  · exact hWpar
  · exact hinit

/-- The SAME supplied original radial transport family obeys radial scaling.
Only its actual initial values, forward smoothness and parallel equations are
used; inverse smoothness and the metric law are not extra inputs to uniqueness. -/
theorem radialTransport_scaling_heq
    (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (U : TopologicalSpace.Opens D) (hU : StarConvex ℝ 0 (U : Set D))
    {Φ : D → M} (hΦ : ContMDiffOn 𝓘(ℝ, D) I ∞ Φ U)
    (T : ∀ t : ℝ, ∀ p : U, V (Φ ((0 : ℝ) • (p : D))) ≃L[ℝ] V (Φ (t • (p : D))))
    (hT₀ : ∀ p : U, ∀ v : V (Φ ((0 : ℝ) • (p : D))), T 0 p v = v)
    (hTf : ∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
      ∀ [MemTrivializationAtlas e],
      ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, D)).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × U) × F =>
          (⟨Φ (q.1.1 • (q.1.2 : D)), T q.1.1 q.1.2
            (e.symmL ℝ (Φ ((0 : ℝ) • (q.1.2 : D))) q.2)⟩ : TotalSpace F V))
        {q | q.1.1 ∈ Icc 0 1 ∧ Φ ((0 : ℝ) • (q.1.2 : D)) ∈ e.baseSet})
    (hTpar : ∀ p : U, ∀ v : V (Φ ((0 : ℝ) • (p : D))), ∀ t ∈ Icc 0 1,
      cov.derivAlongWithin (fun s : ℝ => Φ (s • (p : D)))
        (fun s => T s p v) (Icc 0 1) t = 0)
    (p : U) (r : ℝ) (hr : r ∈ Icc 0 1)
    (v : V (Φ ((0 : ℝ) • (p : D))))
    (w : V (Φ ((0 : ℝ) • (r • (p : D))))) (hvw : HEq w v) :
    ∀ t ∈ Icc 0 1,
      HEq (T t ⟨r • (p : D), hU.smul_mem p.property hr.1 hr.2⟩ w) (T (r * t) p v) := by
  have hdiff (q : U) (ξ : V (Φ ((0 : ℝ) • (q : D)))) :
      MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun t => (⟨Φ (t • (q : D)), T t q ξ⟩ : TotalSpace F V)) (Icc 0 1) := by
    let e := trivializationAt F V (Φ ((0 : ℝ) • (q : D)))
    have he : Φ ((0 : ℝ) • (q : D)) ∈ e.baseSet :=
      mem_baseSet_trivializationAt F V (Φ ((0 : ℝ) • (q : D)))
    let ξ₀ := e.continuousLinearMapAt ℝ (Φ ((0 : ℝ) • (q : D))) ξ
    have harg : ContMDiff 𝓘(ℝ, ℝ)
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, D)).prod 𝓘(ℝ, F)) ∞
        (fun s : ℝ => ((s, q), ξ₀)) :=
      (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
    have h := (hTf e).comp (harg.contMDiffOn (s := Icc 0 1)) (fun _ hs => ⟨hs, he⟩)
    simpa only [Function.comp_def, ξ₀, e.symmL_continuousLinearMapAt he] using
      h.mdifferentiableOn (by simp)
  apply parallel_section_radial_scaling_heq cov hcov (p : D) r hr
    (fun t => T t p v)
    (fun t => T t ⟨r • (p : D), hU.smul_mem p.property hr.1 hr.2⟩ w)
  · exact (contMDiffOn_radial_parameter_family U hU hΦ).comp
      (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ ht => ⟨ht, mem_univ p⟩)
  · exact hdiff p v
  · exact hTpar p v
  · exact hdiff ⟨r • (p : D), hU.smul_mem p.property hr.1 hr.2⟩ w
  · exact hTpar ⟨r • (p : D), hU.smul_mem p.property hr.1 hr.2⟩ w
  · have hz (s : ℝ) (hs : s = 0) : HEq (T s p v) v := by
      subst s
      exact heq_of_eq (hT₀ p v)
    exact (heq_of_eq (hT₀ ⟨r • (p : D), hU.smul_mem p.property hr.1 hr.2⟩ w)).trans
      (hvw.trans (hz (r * 0) (mul_zero r)).symm)

end Real

section Endpoint

variable {E H M F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [FiniteDimensional ℝ F] in
/-- A fixed original vector has the same value in every syntactically varying
radial source fiber. This uses an actual atlas trivialization at Phi(0), so
its coordinates are constant in the parameter, ready for joint smoothness. -/
theorem initialVector_in_radial_source_heq
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {Φ : D → M} (he : Φ 0 ∈ e.baseSet)
    (p : D) (ξ : V (Φ 0)) :
    HEq (e.symmL ℝ (Φ ((0 : ℝ) • p)) (e.continuousLinearMapAt ℝ (Φ 0) ξ)) ξ := by
  have hpoint (x y : M) (h : x = y) :
      HEq (e.symmL ℝ x (e.continuousLinearMapAt ℝ (Φ 0) ξ))
        (e.symmL ℝ y (e.continuousLinearMapAt ℝ (Φ 0) ξ)) := by
    cases h
    rfl
  exact (hpoint _ _ (by rw [zero_smul])).trans
    (heq_of_eq (e.symmL_continuousLinearMapAt he ξ))

omit [TopologicalSpace M] in
/-- An actual time-one endpoint section pulls back to the SAME transported
section, using the proved scaling law and a common initial vector. No smooth
extension or equality outside the specified radial domain is required. -/
theorem radial_endpoint_section_eq_transport
    (U : TopologicalSpace.Opens D) (hU : StarConvex ℝ 0 (U : Set D))
    {Φ : D → M}
    (T : ∀ t : ℝ, ∀ p : U, V (Φ ((0 : ℝ) • (p : D))) ≃L[ℝ] V (Φ (t • (p : D))))
    (hscale : ∀ (p : U) (r : ℝ) (hr : r ∈ Icc 0 1)
      (v : V (Φ ((0 : ℝ) • (p : D))))
      (w : V (Φ ((0 : ℝ) • (r • (p : D))))), HEq w v → ∀ t ∈ Icc 0 1,
      HEq (T t ⟨r • (p : D), hU.smul_mem p.property hr.1 hr.2⟩ w) (T (r * t) p v))
    (η : ∀ p : U, V (Φ ((0 : ℝ) • (p : D)))) (hη : ∀ p q : U, HEq (η p) (η q))
    (σ : ∀ x, V x) (hσ : ∀ p : U, HEq (σ (Φ (p : D))) (T 1 p (η p)))
    (p : U) (t : ℝ) (ht : t ∈ Icc 0 1) :
    σ (Φ (t • (p : D))) = T t p (η p) := by
  let pt : U := ⟨t • (p : D), hU.smul_mem p.property ht.1 ht.2⟩
  have hs := hscale p t ht (η p) (η pt) (hη pt p) 1 (by constructor <;> norm_num)
  have htime (a b : ℝ) (h : a = b) : HEq (T a p (η p)) (T b p (η p)) := by
    cases h
    rfl
  exact eq_of_heq ((hσ pt).trans (hs.trans (htime (t * 1) t (mul_one t))))

/-- The actual endpoint section is parallel along each radial curve. The
parallel equation is transferred from the SAME transported section using
within-interval locality, including both endpoints. -/
theorem radial_endpoint_section_parallel
    (cov : CovariantDerivative I F V)
    (U : TopologicalSpace.Opens D) (hU : StarConvex ℝ 0 (U : Set D))
    {Φ : D → M}
    (T : ∀ t : ℝ, ∀ p : U, V (Φ ((0 : ℝ) • (p : D))) ≃L[ℝ] V (Φ (t • (p : D))))
    (hscale : ∀ (p : U) (r : ℝ) (hr : r ∈ Icc 0 1)
      (v : V (Φ ((0 : ℝ) • (p : D))))
      (w : V (Φ ((0 : ℝ) • (r • (p : D))))), HEq w v → ∀ t ∈ Icc 0 1,
      HEq (T t ⟨r • (p : D), hU.smul_mem p.property hr.1 hr.2⟩ w) (T (r * t) p v))
    (η : ∀ p : U, V (Φ ((0 : ℝ) • (p : D)))) (hη : ∀ p q : U, HEq (η p) (η q))
    (σ : ∀ x, V x) (hσ : ∀ p : U, HEq (σ (Φ (p : D))) (T 1 p (η p)))
    (hTpar : ∀ p : U, ∀ t ∈ Icc 0 1,
      cov.derivAlongWithin (fun s : ℝ => Φ (s • (p : D)))
        (fun s => T s p (η p)) (Icc 0 1) t = 0)
    (p : U) (t : ℝ) (ht : t ∈ Icc 0 1) :
    cov.derivAlongWithin (fun s : ℝ => Φ (s • (p : D)))
      (fun s => σ (Φ (s • (p : D)))) (Icc 0 1) t = 0 := by
  have h := radial_endpoint_section_eq_transport U hU T hscale η hη σ hσ p
  exact (cov.derivAlongWithin_congr h (h t ht)).trans (hTpar p t ht)

end Endpoint

section Complex

variable {E H M F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

private local instance : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (V x)

variable [IsContMDiffRiemannianBundle I 1 F V]

/-- Construct the SAME original smooth complex unitary radial family together
with its proved radial-scaling coherence, retaining every original law. -/
theorem exists_radial_complex_unitary_transport_coherent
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
        HEq (T t ⟨0, h₀⟩ v) v) ∧
      (∀ (p : U) (r : ℝ) (hr : r ∈ Icc 0 1)
        (v : V (γ 0 p))
        (w : V (γ 0 ⟨r • (p : D), hU.smul_mem p.property hr.1 hr.2⟩)),
        HEq w v → ∀ t ∈ Icc 0 1,
          HEq (T t ⟨r • (p : D), hU.smul_mem p.property hr.1 hr.2⟩ w) (T (r * t) p v)) := by
  dsimp only
  obtain ⟨T, hγ₀, hγ₁, hT₀, hTf, hTi, hTpar, hTpiece, hTc, hTh, hTcenter⟩ :=
    exists_radial_complex_unitary_transport cov hcov hmetric hcomplex U hU hΦ
  refine ⟨T, hγ₀, hγ₁, hT₀, hTf, hTi, hTpar, hTpiece, hTc, hTh, hTcenter, ?_⟩
  intro p r hr v w hvw
  exact radialTransport_scaling_heq cov hcov U hU hΦ T hT₀ hTf hTpar p r hr v w hvw

end Complex

section Gauge

variable {E H M F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- A coframe defined by the SAME original transport at time one is in radial
gauge. Its parallel equation is derived from actual endpoint values and the
proved scaling law, rather than assumed for the coframe. -/
theorem pulledColumnConnection_radial_zero_of_endpoint_transport
    (cov : CovariantDerivative I F V) (q : ∀ y, V y ≃ₗᵢ[ℝ] F)
    (U : TopologicalSpace.Opens D) (hU : StarConvex ℝ 0 (U : Set D))
    {Φ : D → M}
    (T : ∀ t : ℝ, ∀ p : U, V (Φ ((0 : ℝ) • (p : D))) ≃L[ℝ] V (Φ (t • (p : D))))
    (hscale : ∀ (p : U) (r : ℝ) (hr : r ∈ Icc 0 1)
      (v : V (Φ ((0 : ℝ) • (p : D))))
      (w : V (Φ ((0 : ℝ) • (r • (p : D))))), HEq w v → ∀ t ∈ Icc 0 1,
      HEq (T t ⟨r • (p : D), hU.smul_mem p.property hr.1 hr.2⟩ w) (T (r * t) p v))
    (η : ∀ p : U, F → V (Φ ((0 : ℝ) • (p : D))))
    (hη : ∀ p r : U, ∀ ξ : F, HEq (η p ξ) (η r ξ))
    (hendpoint : ∀ p : U, ∀ ξ : F,
      HEq ((q (Φ (p : D))).symm ξ) (T 1 p (η p ξ)))
    (hTpar : ∀ p : U, ∀ ξ : F, ∀ t ∈ Icc 0 1,
      cov.derivAlongWithin (fun s : ℝ => Φ (s • (p : D)))
        (fun s => T s p (η p ξ)) (Icc 0 1) t = 0)
    (p : U)
    (hq : ∀ ξ : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace F V)) (Φ (p : D)))
    (hΦ : MDifferentiableAt 𝓘(ℝ, D) I Φ (p : D)) :
    pulledColumnConnectionForm cov q Φ (p : D) (p : D) = 0 := by
  apply pulledColumnConnection_radial_zero_of_parallel cov q (p : D) hq hΦ
  intro ξ
  exact radial_endpoint_section_parallel cov U hU T hscale
    (fun r => η r ξ) (fun r s => hη r s ξ) (fun y => (q y).symm ξ)
    (fun r => hendpoint r ξ) (fun r t ht => hTpar r ξ t ht)
    p 1 (by constructor <;> norm_num)

end Gauge

section SmoothEndpoint

variable {E H M F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The actual time-one transported section is smooth in the open parameter
chart, using one fixed source vector expressed in the actual bundle atlas. -/
theorem contMDiff_radial_timeOne_section
    (U : TopologicalSpace.Opens D) {Φ : D → M}
    (T : ∀ t : ℝ, ∀ p : U, V (Φ ((0 : ℝ) • (p : D))) ≃L[ℝ] V (Φ (t • (p : D))))
    (hTf : ∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
      ∀ [MemTrivializationAtlas e],
      ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, D)).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × U) × F =>
          (⟨Φ (q.1.1 • (q.1.2 : D)), T q.1.1 q.1.2
            (e.symmL ℝ (Φ ((0 : ℝ) • (q.1.2 : D))) q.2)⟩ : TotalSpace F V))
        {q | q.1.1 ∈ Icc 0 1 ∧ Φ ((0 : ℝ) • (q.1.2 : D)) ∈ e.baseSet})
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (he : Φ 0 ∈ e.baseSet) (ξ : V (Φ 0)) :
    ContMDiff 𝓘(ℝ, D) (I.prod 𝓘(ℝ, F)) ∞
      (fun p : U => (⟨Φ ((1 : ℝ) • (p : D)), T 1 p
        (e.symmL ℝ (Φ ((0 : ℝ) • (p : D)))
          (e.continuousLinearMapAt ℝ (Φ 0) ξ))⟩ : TotalSpace F V)) := by
  have harg : ContMDiff 𝓘(ℝ, D)
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, D)).prod 𝓘(ℝ, F)) ∞
      (fun p : U => (((1 : ℝ), p), e.continuousLinearMapAt ℝ (Φ 0) ξ)) :=
    (contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const
  apply contMDiffOn_univ.mp
  exact (hTf e).comp harg.contMDiffOn (by
    intro p _
    constructor
    · constructor <;> norm_num
    · simpa only [zero_smul] using he)

/-- Local smoothness of a section given by the actual time-one transport,
using the supplied smooth inverse chart and its actual inverse equation. -/
theorem contMDiffOn_radial_endpoint_section
    (U : TopologicalSpace.Opens D) {Φ : D → M}
    (T : ∀ t : ℝ, ∀ p : U, V (Φ ((0 : ℝ) • (p : D))) ≃L[ℝ] V (Φ (t • (p : D))))
    (hTf : ∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
      ∀ [MemTrivializationAtlas e],
      ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, D)).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × U) × F =>
          (⟨Φ (q.1.1 • (q.1.2 : D)), T q.1.1 q.1.2
            (e.symmL ℝ (Φ ((0 : ℝ) • (q.1.2 : D))) q.2)⟩ : TotalSpace F V))
        {q | q.1.1 ∈ Icc 0 1 ∧ Φ ((0 : ℝ) • (q.1.2 : D)) ∈ e.baseSet})
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (he : Φ 0 ∈ e.baseSet) (ξ : V (Φ 0))
    {S : Set M} (Ψ : M → U) (hΨ : ContMDiffOn I 𝓘(ℝ, D) ∞ Ψ S)
    (hinv : ∀ y ∈ S, Φ (Ψ y : D) = y)
    (σ : ∀ y, V y)
    (hσ : ∀ p : U, HEq (σ (Φ (p : D))) (T 1 p
      (e.symmL ℝ (Φ ((0 : ℝ) • (p : D)))
        (e.continuousLinearMapAt ℝ (Φ 0) ξ)))) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) S := by
  have h := (contMDiff_radial_timeOne_section U T hTf e he ξ).comp_contMDiffOn hΨ
  apply h.congr
  intro y hy
  apply TotalSpace.ext
  · change y = Φ ((1 : ℝ) • (Ψ y : D))
    simpa only [one_smul] using (hinv y hy).symm
  · have hbase (x z : M) (hxz : x = z) : HEq (σ x) (σ z) := by
      cases hxz
      rfl
    exact (hbase _ _ (hinv y hy).symm).trans (hσ (Ψ y))

end SmoothEndpoint

end IndexTheory.SpinCIndex
