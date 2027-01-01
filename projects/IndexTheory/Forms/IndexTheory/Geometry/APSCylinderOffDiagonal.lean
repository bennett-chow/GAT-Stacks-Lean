import IndexTheory.Analysis.TwoFormEigenformSupBound3
import IndexTheory.Analysis.APSHalfLineGaussianBounds
import IndexTheory.Geometry.APSCylinderHeatTrace
import IndexTheory.Geometry.HodgeLaplacianOneForm4

/-!
# Off-diagonal convergence of the APS cylinder heat kernel

Eigenfunctions of the scalar Laplacian on a closed three-manifold satisfy polynomial sup bounds,
so every eigenform of the odd signature operator does; hence for each `t > 0` both mode series of
the APS cylinder heat kernels converge absolutely and uniformly on `[0, ∞)² × Y²`, with Gaussian
decay in `u - v`.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory

/-! ### Sup bounds for Δ₀-eigenfunctions on a closed three-manifold

Bridge to the scalar Weyl bound of DifferentialGeometry (`scalar_diag_le`): a smooth function with
`Δ₀ f = μ f` lies in the span of the rough-Laplacian eigenfunctions of eigenvalue `μ`, so
`|f(x)|² ≤ ‖f‖² Σ_{λᵢ=μ} |eᵢ(x)|² ≤ B (μ + 2)^q ‖f‖²`. -/

section ZeroFormSup
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Elliptic DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (eigenvectorSmooth
  eigenvectorSmooth_toL2 tensorResolventEigenbasisVec tensorResolventHilbertEigenbasisSigma
  tensorResolventHilbertEigenbasisSigma_apply)
open IndexTheory.Analysis DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

private local instance s13CompleteE : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [T2Space M] [I.Boundaryless] in
private theorem s13_inner_pointwise {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M k) (x : M) :
    tensorInnerPointwise g 0 k x ((smoothFormToTensor g α).toFun x)
      ((smoothFormToTensor g β).toFun x) =
      (k.factorial : ℝ) * metricExteriorInnerAt g x (α x) (β x) := by
  have heval (γ : DifferentialForm I M k) :
      (smoothFormToTensor g γ).toSection x (unitZeroSec (I := I) (M := M) x) =
        (γ x).toContinuousMultilinearMap := by
    ext v
    change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x)) • (γ x) v = (γ x) v
    change (1 : ℝ) • (γ x) v = (γ x) v
    exact one_smul _ _
  rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply,
    tensorInnerPointwise_eq_inner0S, heval, heval]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x k b
    (metricInverseInBasis_of_orthonormal g b hb)]
  exact (factorial_mul_metricExteriorInnerAt g x b hb (α x) (β x)).symm

/-- **Uniform polynomial sup bound for Δ₀-eigenfunctions** on a closed oriented Riemannian
three-manifold: `|f(x)|² ≤ B (μ + 2)^q ‖f‖²` whenever `Δ₀ f = μ f`. -/
theorem exists_zeroFormEigenfunction_sup_bound3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    ∃ (q : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ (μ : ℝ) (f : DifferentialForm I M 0),
      metricHodgeLaplacian3Zero g o f = μ • f → ∀ x : M,
        (f x ![]) ^ 2 ≤ B * (μ + 2) ^ q * metricFormL2Inner g f f := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨q, B, hB, count, hcount, hdiag⟩ := scalar_diag_le (I := I) (M := M) g
  refine ⟨q, B, hB, fun μ f hf x => ?_⟩
  let b : HilbertBasis (TensorEigenIdx g 0 0) ℝ (TensorL2 0 0 g) :=
    tensorResolventHilbertEigenbasisSigma (tensorResolventL2_isCompactOperator g 0 0)
  let e : TensorEigenIdx g 0 0 → DifferentialForm I M 0 := fun i => hodge3ZeroFormEigenform g i
  have hb : ∀ i, b i = ((smoothFormToTensor g (e i) : SmoothCcTensor g 0 0) : TensorL2 0 0 g) := by
    intro i
    rw [smoothFormToTensor_hodge3ZeroFormEigenform, eigenvectorSmooth_toL2]
    exact tensorResolventHilbertEigenbasisSigma_apply _ i
  set v : TensorL2 0 0 g := ((smoothFormToTensor g f : SmoothCcTensor g 0 0) : TensorL2 0 0 g)
    with hv
  have hcoef : ∀ i, ⟪b i, v⟫_ℝ = metricFormL2Inner g (e i) f := by
    intro i
    rw [hb, hv, smoothFormToTensor_inner]
    simp
  have hvanish : ∀ i, TensorEigenIdx.lambda i ≠ μ → metricFormL2Inner g (e i) f = 0 := by
    intro i hi
    have h1 := metricHodgeLaplacian3Zero_pairing g o (e i) f
    have h2 := metricHodgeLaplacian3Zero_pairing g o f (e i)
    rw [metricHodgeLaplacian3Zero_hodge3ZeroFormEigenform, metricFormL2Inner_smul_left] at h1
    rw [hf, metricFormL2Inner_smul_left, metricFormL2Inner_symm g f (e i),
      metricFormL2Inner_symm g (DifferentialForm.exteriorDerivative f)] at h2
    have h3 : (TensorEigenIdx.lambda i - μ) * metricFormL2Inner g (e i) f = 0 := by
      rw [sub_mul]; linarith
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hi)
  set T := count (μ + 2) with hT
  have hout : ∀ i ∉ T, ⟪b i, v⟫_ℝ • b i = 0 := by
    intro i hi
    have hne : TensorEigenIdx.lambda i ≠ μ := by
      intro h
      exact hi (hcount (μ + 2) i (by rw [h]; linarith))
    rw [hcoef, hvanish i hne, zero_smul]
  have hsum : v = ∑ i ∈ T, ⟪b i, v⟫_ℝ • b i := by
    have h := b.hasSum_repr v
    simp only [HilbertBasis.repr_apply_apply] at h
    exact h.unique (hasSum_sum_of_ne_finset_zero hout)
  -- pull back to smooth forms
  have hf_eq : f = ∑ i ∈ T, metricFormL2Inner g (e i) f • e i := by
    apply smoothFormToAlternatingL2_injective g 0
    apply Subtype.ext
    rw [map_sum]
    simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul]
    change v = _
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoef, hb]
    rfl
  -- pointwise Cauchy–Schwarz
  let ev : DifferentialForm I M 0 →ₗ[ℝ] ℝ :=
    { toFun := fun α => α x ![]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfx : f x ![] = ∑ i ∈ T, metricFormL2Inner g (e i) f * e i x ![] := by
    have := congrArg ev hf_eq
    rw [map_sum] at this
    simpa [ev] using this
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq T (fun i => metricFormL2Inner g (e i) f)
    (fun i => e i x ![])
  rw [← hfx] at hCS
  have hBessel : ∑ i ∈ T, (metricFormL2Inner g (e i) f) ^ 2 ≤ metricFormL2Inner g f f := by
    have h := b.orthonormal.sum_inner_products_le (x := v) (s := T)
    have hn : ‖v‖ ^ 2 = metricFormL2Inner g f f := by
      rw [← real_inner_self_eq_norm_sq, hv, smoothFormToTensor_inner]; simp
    simp only [hcoef, Real.norm_eq_abs, sq_abs] at h
    rwa [hn] at h
  have hdiagT : ∑ i ∈ T, (e i x ![]) ^ 2 = diagonalKernel g 0 0 T x := by
    unfold diagonalKernel
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smoothFormToTensor_hodge3ZeroFormEigenform, s13_inner_pointwise,
      metricExteriorInnerAt_zeroForm g o (by norm_num)]
    simp [e, sq]
  have hd := hdiag (μ + 2) x
  rw [← hT, ← hdiagT] at hd
  have hnn : 0 ≤ ∑ i ∈ T, (e i x ![]) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hff : 0 ≤ metricFormL2Inner g f f := le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) hBessel
  calc (f x ![]) ^ 2 ≤ (∑ i ∈ T, (metricFormL2Inner g (e i) f) ^ 2) * ∑ i ∈ T, (e i x ![]) ^ 2 := hCS
    _ ≤ metricFormL2Inner g f f * (B * (μ + 2) ^ q) :=
        mul_le_mul hBessel hd hnn hff
    _ = B * (μ + 2) ^ q * metricFormL2Inner g f f := by ring

end ZeroFormSup

/-! ### Uniform off-diagonal bounds for the APS cylinder kernels (APS step A2.4(iii))

For `t > 0` the mode series `K_t((u,y),(v,y')) = Σ_i k_{λ_i}(t,u,v) φ_i(y) ⊗ φ_i(y')` (and the
adjoint one) is dominated, uniformly in `u, v ≥ 0` and `y, y' ∈ Y`, by a summable sequence times the
Gaussian `e^{-(u-v)²/4t}`. Ingredients: Gaussian mode bounds, the sup bound for two-form
eigenforms, the polynomial sup bound for Δ₀-eigenfunctions. -/

section CylinderOffDiagonal
open SpectralEta Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- **Uniform sup bound for the mode densities**: for each `s > 0` there are constants with
`|φ_i(y)|² ≤ B (λ_i² + 2)^q + C e^{2 λ_i² s}` for all modes and points. -/
theorem exists_evenModeDensity_le (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {s : ℝ} (hs : 0 < s) :
    ∃ (q : ℕ) (B C : ℝ), 0 ≤ B ∧ 0 ≤ C ∧ ∀ i y, evenModeDensity g o i y ≤
      B * (evenSigEigenvalue g o i ^ 2 + 2) ^ q +
        C * Real.exp (2 * evenSigEigenvalue g o i ^ 2 * s) := by
  obtain ⟨q, B, hB, hf⟩ := exists_zeroFormEigenfunction_sup_bound3 g o
  obtain ⟨C, hC, hw⟩ := exists_twoFormEigenform_sup_bound3 g o s hs
  refine ⟨q, B, 2 * C ^ 2, hB, by positivity, fun i y => ?_⟩
  set φ := evenSigForm g o i
  set lam := evenSigEigenvalue g o i
  have hsq := evenSignatureOperator3_sq g o φ
  rw [(evenSigEigenvalue_spec g o).2.1 i, map_smul, (evenSigEigenvalue_spec g o).2.1 i,
    smul_smul] at hsq
  have hΔ0 : metricHodgeLaplacian3Zero g o φ.1 = (lam * lam) • φ.1 :=
    (congrArg Prod.fst hsq).symm
  have hΔ2 : metricHodgeLaplacian3Two g o φ.2 = (lam * lam) • φ.2 :=
    (congrArg Prod.snd hsq).symm
  have hnorm : metricFormL2Inner g φ.1 φ.1 + metricFormL2Inner g φ.2 φ.2 = 1 := by
    have h := inner_evenFormToL2 g φ φ
    rw [(evenSigEigenvalue_spec g o).1 i, real_inner_self_eq_norm_sq,
      (evenSigBasis g o).orthonormal.1 i, one_pow] at h
    exact h.symm
  have h1 := metricFormL2Inner_self_nonneg g φ.1
  have h2 := metricFormL2Inner_self_nonneg g φ.2
  have hfy := hf (lam * lam) φ.1 hΔ0 y
  have hwy := hw (lam * lam) φ.2 hΔ2 y
  have hw2 : ‖smoothFormToAlternatingL2 g 2 φ.2‖ ^ 2 = 2 * metricFormL2Inner g φ.2 φ.2 := by
    rw [← real_inner_self_eq_norm_sq, smoothFormToAlternatingL2_inner]
    norm_num
  rw [hw2] at hwy
  have hf0 : metricExteriorInnerAt g y (φ.1 y) (φ.1 y) = (φ.1 y ![]) ^ 2 := by
    rw [metricExteriorInnerAt_zeroForm g o (by norm_num), sq]
  unfold evenModeDensity
  change metricExteriorInnerAt g y (φ.1 y) (φ.1 y) + metricExteriorInnerAt g y (φ.2 y) (φ.2 y) ≤ _
  rw [hf0]
  have hlam : lam * lam = lam ^ 2 := by ring
  rw [hlam] at hfy hwy
  have hpoly : 0 ≤ B * (lam ^ 2 + 2) ^ q := by positivity
  have hexp : 0 ≤ C ^ 2 * Real.exp (2 * lam ^ 2 * s) := by positivity
  calc (φ.1 y ![]) ^ 2 + metricExteriorInnerAt g y (φ.2 y) (φ.2 y)
      ≤ B * (lam ^ 2 + 2) ^ q * metricFormL2Inner g φ.1 φ.1 +
          C ^ 2 * Real.exp (2 * lam ^ 2 * s) * (2 * metricFormL2Inner g φ.2 φ.2) :=
        add_le_add hfy hwy
    _ ≤ B * (lam ^ 2 + 2) ^ q * 1 + C ^ 2 * Real.exp (2 * lam ^ 2 * s) * (2 * 1) := by
        gcongr <;> linarith
    _ = _ := by ring

private theorem c4_poly_exp_le (q : ℕ) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) (hx : 0 ≤ x) :
    (x + 2) ^ q * Real.exp (-(x * τ)) ≤ q.factorial * (1 / τ) ^ q * Real.exp (2 * τ) := by
  have h := Real.pow_div_factorial_le_exp (x := (x + 2) * τ) (by positivity) q
  have hfac : (0 : ℝ) < q.factorial := by exact_mod_cast q.factorial_pos
  rw [div_le_iff₀ hfac, mul_pow] at h
  have hτq : 0 < τ ^ q := pow_pos hτ q
  have hE : Real.exp ((x + 2) * τ) = Real.exp (x * τ) * Real.exp (2 * τ) := by
    rw [← Real.exp_add]; ring_nf
  rw [hE] at h
  have hx' : Real.exp (-(x * τ)) * Real.exp (x * τ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc (x + 2) ^ q * Real.exp (-(x * τ))
      = ((x + 2) ^ q * τ ^ q) * Real.exp (-(x * τ)) * (1 / τ) ^ q := by
        rw [div_pow, one_pow]; field_simp
    _ ≤ (Real.exp (x * τ) * Real.exp (2 * τ) * q.factorial) * Real.exp (-(x * τ)) * (1 / τ) ^ q := by
        gcongr
    _ = q.factorial * (1 / τ) ^ q * Real.exp (2 * τ) * (Real.exp (-(x * τ)) * Real.exp (x * τ)) := by
        ring
    _ = _ := by rw [hx', mul_one]

/-- **Uniform off-diagonal domination of the APS cylinder kernels.** For `t > 0` there is a
summable `M` with `|k_{λ_i}(t,u,v)| √(|φ_i(y)|² |φ_i(y')|²) ≤ M_i e^{-(u-v)²/4t}` for all
`u, v ≥ 0`, `y, y'`, for both the `D*D` and the `DD*` kernels. Hence the mode series of
`K_t((u,y),(v,y'))` converges absolutely and uniformly on `[0,∞)² × Y²`. -/
theorem exists_summable_apsCylinder_offDiag_bound (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {t : ℝ} (ht : 0 < t) :
    ∃ Mb : evenSigIdx g o → ℝ, Summable Mb ∧ ∀ i u v y y', 0 ≤ u → 0 ≤ v →
      |apsHeatKernel (evenSigEigenvalue g o i) t u v| *
          Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤
        Mb i * Real.exp (-(u - v) ^ 2 / (4 * t)) ∧
      |apsHeatKernelAdj (evenSigEigenvalue g o i) t u v| *
          Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤
        Mb i * Real.exp (-(u - v) ^ 2 / (4 * t)) := by
  obtain ⟨q, B, C, hB, hC, hρ⟩ := exists_evenModeDensity_le g o (s := t / 8) (by positivity)
  obtain ⟨-, -, -, ⟨c, hc, hgap⟩, ⟨σ, -, hσ⟩⟩ := evenSigEigenvalue_spec g o
  have hfin : Finite {i // evenSigEigenvalue g o i = 0} :=
    (evenSigEigenvalue_fiber_finite g o 0).to_subtype
  set lam := evenSigEigenvalue g o
  set D : evenSigIdx g o → ℝ := fun i =>
    B * (lam i ^ 2 + 2) ^ q + C * Real.exp (2 * lam i ^ 2 * (t / 8))
  set a : evenSigIdx g o → ℝ := fun i =>
    (2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) * Real.exp (-(lam i ^ 2) * t)
  refine ⟨fun i => a i * D i, ?_, fun i u v y y' hu hv => ?_⟩
  · -- summability
    have hsum := summable_apsHeatKernel_coeff lam hc hgap hσ (t := t / 2) (by positivity)
    set K : ℝ := B * (q.factorial * (1 / (t / 2)) ^ q * Real.exp (2 * (t / 2))) + C
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (hsum.mul_left K)
    · have : 0 ≤ D i := by positivity
      exact mul_nonneg (by positivity) this
    · have hτ : (0 : ℝ) < t / 2 := by positivity
      have hp := c4_poly_exp_le q hτ (lam i ^ 2) (sq_nonneg _)
      have hsqrt : 2 / Real.sqrt (4 * Real.pi * t) ≤ 2 / Real.sqrt (4 * Real.pi * (t / 2)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
      have he1 : Real.exp (-(lam i ^ 2) * t) * Real.exp (2 * lam i ^ 2 * (t / 8)) ≤
          Real.exp (-(lam i ^ 2) * (t / 2)) := by
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [sq_nonneg (lam i), ht.le]
      have he2 : Real.exp (-(lam i ^ 2) * t) * (lam i ^ 2 + 2) ^ q ≤
          (q.factorial * (1 / (t / 2)) ^ q * Real.exp (2 * (t / 2))) *
            Real.exp (-(lam i ^ 2) * (t / 2)) := by
        have hsplit : Real.exp (-(lam i ^ 2) * t) =
            Real.exp (-(lam i ^ 2 * (t / 2))) * Real.exp (-(lam i ^ 2) * (t / 2)) := by
          rw [← Real.exp_add]; ring_nf
        rw [hsplit]
        calc Real.exp (-(lam i ^ 2 * (t / 2))) * Real.exp (-(lam i ^ 2) * (t / 2)) *
              (lam i ^ 2 + 2) ^ q
            = ((lam i ^ 2 + 2) ^ q * Real.exp (-(lam i ^ 2 * (t / 2)))) *
                Real.exp (-(lam i ^ 2) * (t / 2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
      have hcoef : 0 ≤ 2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i| := by positivity
      have hcoef' : 2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i| ≤
          2 * |lam i| + 2 / Real.sqrt (4 * Real.pi * (t / 2)) := by linarith
      calc a i * D i
          = (2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) *
              (B * (Real.exp (-(lam i ^ 2) * t) * (lam i ^ 2 + 2) ^ q) +
                C * (Real.exp (-(lam i ^ 2) * t) * Real.exp (2 * lam i ^ 2 * (t / 8)))) := by
            simp only [a, D]; ring
        _ ≤ (2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) *
              (B * ((q.factorial * (1 / (t / 2)) ^ q * Real.exp (2 * (t / 2))) *
                Real.exp (-(lam i ^ 2) * (t / 2))) + C * Real.exp (-(lam i ^ 2) * (t / 2))) := by
            gcongr
        _ = (2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) * K *
              Real.exp (-(lam i ^ 2) * (t / 2)) := by simp only [K]; ring
        _ ≤ (2 * |lam i| + 2 / Real.sqrt (4 * Real.pi * (t / 2))) * K *
              Real.exp (-(lam i ^ 2) * (t / 2)) := by
            have hK : 0 ≤ K := by positivity
            gcongr
        _ = K * ((2 * |lam i| + 2 / Real.sqrt (4 * Real.pi * (t / 2))) *
              Real.exp (-(lam i ^ 2) * (t / 2))) := by ring
  · -- pointwise
    have hD : Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤ D i := by
      have hy := hρ i y
      have hy' := hρ i y'
      have h0 := evenModeDensity_nonneg g o i y
      have h0' := evenModeDensity_nonneg g o i y'
      rw [Real.sqrt_le_left (by positivity)]
      calc evenModeDensity g o i y * evenModeDensity g o i y' ≤ D i * D i :=
            mul_le_mul hy hy' h0' (h0.trans hy)
        _ = D i ^ 2 := by ring
    have hsq0 := Real.sqrt_nonneg (evenModeDensity g o i y * evenModeDensity g o i y')
    have hk := abs_apsHeatKernel_le (lam i) ht hu hv
    have hka := abs_apsHeatKernelAdj_le (lam i) ht hu hv
    have hG := (Real.exp_pos (-(u - v) ^ 2 / (4 * t))).le
    constructor
    · calc |apsHeatKernel (lam i) t u v| *
            Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y')
          ≤ (a i * Real.exp (-(u - v) ^ 2 / (4 * t))) * D i :=
            mul_le_mul hk hD hsq0 (by positivity)
        _ = a i * D i * Real.exp (-(u - v) ^ 2 / (4 * t)) := by ring
    · calc |apsHeatKernelAdj (lam i) t u v| *
            Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y')
          ≤ (a i * Real.exp (-(u - v) ^ 2 / (4 * t))) * D i :=
            mul_le_mul hka hD hsq0 (by positivity)
        _ = a i * D i * Real.exp (-(u - v) ^ 2 / (4 * t)) := by ring

end CylinderOffDiagonal

end IndexTheory
