import IndexTheory.Geometry.APSCylinderOffDiagonal
import IndexTheory.Analysis.TwoFormHeatDStarColumnRemainder3
import IndexTheory.Analysis.APSHalfLineDerivativeBounds

/-!
# Uniform-in-time bounds for the APS cylinder kernels

Eigenforms of the boundary Laplacian have pointwise bounds polynomial in the eigenvalue.
Together with the heat-weighted mode sums this gives, for every `0 < t ≤ 1`, one summable
domination of the half-line APS kernel series and of its `u`-derivative, with total
`K (1/t)^N` times a Gaussian in `u - v`.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory

/-! ### Polynomial sup bounds for the eigenforms of `B` on a closed three-manifold (APS A2.4)

The Sobolev bound `|P_τ α(x)|² ≤ C² ‖(Δ₂ + κ) α‖²` (uniform in `τ > 0`) applied to an eigenform
`Δ₂ α = ν α` (so `P_τ α = e^{-ντ} α`) at `τ = 1/(|ν|+1)` gives `|α(x)|² ≤ C (|ν|+1)² ‖α‖²`.
Together with the `Δ₀` bound this gives `|φ_i(y)|² ≤ B (λ_i² + 2)^q` for all modes of `B`, with
no exponential factor, which is what uniform-in-time control of the cylinder kernels needs. -/

section PolySupBound
attribute [local instance] DifferentialGeometry.Geometry.Curvature.twoFormFiniteDimensional
open SpectralEta Analysis
open DifferentialGeometry.Integral.L2 DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem c8_fiber_inner_exterior (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

/-- **Polynomial sup bound for two-form eigenforms** on a closed oriented Riemannian
three-manifold: `|α(x)|² ≤ C (|ν| + 1)² ‖α‖²` whenever `Δ₂ α = ν α`. -/
theorem exists_twoFormEigenform_poly_sup_bound3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : ℝ) (α : DifferentialForm I M 2),
      metricHodgeLaplacian3Two g o α = ν • α → ∀ x : M,
        metricExteriorInnerAt g x (α x) (α x) ≤
          C * (|ν| + 1) ^ 2 * ‖smoothFormToAlternatingL2 g 2 α‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_twoFormHeat_smoothInput_fiberInner_bound_one3 g o
  set κ : ℝ := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1 with hκ
  have hκ1 : 1 ≤ κ := by rw [hκ]; linarith [norm_nonneg (alternatingL2TwoFormCurvaturePotential g)]
  refine ⟨Real.exp 2 * C ^ 2 * κ ^ 2, by positivity, fun ν α hα x => ?_⟩
  have hν1 : 0 < |ν| + 1 := by positivity
  set τ : ℝ := (|ν| + 1)⁻¹ with hτdef
  have hτ : 0 < τ := inv_pos.mpr hν1
  have h := hbound τ hτ α x
  rw [smoothTwoFormHeatSemigroup_eigenform3 g o hτ α hα, DifferentialForm.smul_apply] at h
  have hop : (metricHodgeLaplacian3Two g o +
      κ • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) α =
        (ν + κ) • α := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hα]
    exact (add_smul ν κ α).symm
  rw [hop, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  have hsmul : (twoFormMetricData g x).inner (Real.exp (-ν * τ) • α x) (Real.exp (-ν * τ) • α x) =
      Real.exp (-ν * τ) ^ 2 * (twoFormMetricData g x).inner (α x) (α x) := by
    simp only [MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hsmul, c8_fiber_inner_exterior] at h
  -- `e^{-ντ}² · 2|α(x)|² ≤ C² (ν+κ)² ‖α‖²`
  have hexp : Real.exp (-ν * τ) ^ 2 * Real.exp (2 * ν * τ) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
    ring_nf
  have hντ : ν * τ ≤ 1 := by
    rw [hτdef, ← div_eq_mul_inv, div_le_one hν1]
    linarith [le_abs_self ν]
  have hE : Real.exp (2 * ν * τ) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
  have hνκ : (ν + κ) ^ 2 ≤ κ ^ 2 * (|ν| + 1) ^ 2 := by
    rw [← mul_pow]
    apply sq_le_sq'
    · nlinarith [neg_abs_le ν, abs_nonneg ν]
    · nlinarith [le_abs_self ν, abs_nonneg ν]
  have hext := metricExteriorInnerAt_self_nonneg g x (α x)
  have hL := sq_nonneg ‖smoothFormToAlternatingL2 g 2 α‖
  have hpos : 0 ≤ Real.exp (2 * ν * τ) := (Real.exp_pos _).le
  calc metricExteriorInnerAt g x (α x) (α x)
      ≤ 2 * metricExteriorInnerAt g x (α x) (α x) := by linarith
    _ = Real.exp (2 * ν * τ) *
          (Real.exp (-ν * τ) ^ 2 * (2 * metricExteriorInnerAt g x (α x) (α x))) := by
        rw [← mul_assoc, mul_comm (Real.exp (2 * ν * τ)), hexp, one_mul]
    _ ≤ Real.exp (2 * ν * τ) * (C ^ 2 * ((ν + κ) ^ 2 * ‖smoothFormToAlternatingL2 g 2 α‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h hpos
    _ ≤ Real.exp 2 * (C ^ 2 * ((κ ^ 2 * (|ν| + 1) ^ 2) * ‖smoothFormToAlternatingL2 g 2 α‖ ^ 2)) := by
        gcongr
    _ = Real.exp 2 * C ^ 2 * κ ^ 2 * (|ν| + 1) ^ 2 * ‖smoothFormToAlternatingL2 g 2 α‖ ^ 2 := by
        ring

/-- **Polynomial sup bound for the mode densities of `B`**: `|φ_i(y)|² ≤ B (λ_i² + 2)^q`. -/
theorem exists_evenModeDensity_le_poly (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    ∃ (q : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ i y,
      evenModeDensity g o i y ≤ B * (evenSigEigenvalue g o i ^ 2 + 2) ^ q := by
  obtain ⟨q, B, hB, hf⟩ := exists_zeroFormEigenfunction_sup_bound3 g o
  obtain ⟨C, hC, hw⟩ := exists_twoFormEigenform_poly_sup_bound3 g o
  refine ⟨max q 2, B + 2 * C, by positivity, fun i y => ?_⟩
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
  rw [abs_of_nonneg (sq_nonneg lam)] at hwy
  have hX : (1 : ℝ) ≤ lam ^ 2 + 2 := by nlinarith [sq_nonneg lam]
  have hq : (lam ^ 2 + 2) ^ q ≤ (lam ^ 2 + 2) ^ max q 2 :=
    pow_le_pow_right₀ hX (le_max_left _ _)
  have h2' : (lam ^ 2 + 1) ^ 2 ≤ (lam ^ 2 + 2) ^ max q 2 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans
      (pow_le_pow_right₀ hX (le_max_right _ _))
  calc (φ.1 y ![]) ^ 2 + metricExteriorInnerAt g y (φ.2 y) (φ.2 y)
      ≤ B * (lam ^ 2 + 2) ^ q * metricFormL2Inner g φ.1 φ.1 +
          C * (lam ^ 2 + 1) ^ 2 * (2 * metricFormL2Inner g φ.2 φ.2) :=
        add_le_add hfy hwy
    _ ≤ B * (lam ^ 2 + 2) ^ max q 2 * 1 + C * (lam ^ 2 + 2) ^ max q 2 * (2 * 1) := by
        gcongr <;> linarith
    _ = (B + 2 * C) * (lam ^ 2 + 2) ^ max q 2 := by ring

end PolySupBound

/-! ### Uniform-in-time domination of the APS cylinder kernels (APS step A2.4)

With the polynomial mode-density bound, the mode series of the cylinder kernels is dominated by
`(1/t)^N · e^{-(u-v)²/4t}` uniformly for `0 < t ≤ 1`: the weights `(λ²+2)^p e^{-λ² t}` have
`Σ_i ≤ K (1/t)^n`, from `Σ |λ_i|^{-σ} < ∞` and `x^n e^{-x} ≤ n!`. -/

section UniformCylinderBound
open SpectralEta Analysis

private theorem c9_poly_exp_le (q : ℕ) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) (hx : 0 ≤ x) :
    (x + 2) ^ q * Real.exp (-(x * τ)) ≤ q.factorial * (1 / τ) ^ q * Real.exp (2 * τ) := by
  have h := Real.pow_div_factorial_le_exp (x := (x + 2) * τ) (by positivity) q
  have hfac : (0 : ℝ) < q.factorial := by exact_mod_cast q.factorial_pos
  rw [div_le_iff₀ hfac, mul_pow] at h
  have hE : Real.exp ((x + 2) * τ) = Real.exp (x * τ) * Real.exp (2 * τ) := by
    rw [← Real.exp_add]; ring_nf
  rw [hE] at h
  have hx' : Real.exp (-(x * τ)) * Real.exp (x * τ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc (x + 2) ^ q * Real.exp (-(x * τ))
      = ((x + 2) ^ q * τ ^ q) * Real.exp (-(x * τ)) * (1 / τ) ^ q := by
        rw [div_pow, one_pow]; field_simp
    _ ≤ (Real.exp (x * τ) * Real.exp (2 * τ) * q.factorial) * Real.exp (-(x * τ)) *
          (1 / τ) ^ q := by
        gcongr
    _ = q.factorial * (1 / τ) ^ q * Real.exp (2 * τ) *
          (Real.exp (-(x * τ)) * Real.exp (x * τ)) := by
        ring
    _ = _ := by rw [hx', mul_one]

/-- **Heat weights with polynomial factors, uniformly in time.** For a spectrum with finitely many
zero modes, a gap and `Σ |λ_i|^{-σ} < ∞`, the sums `Σ_i (λ_i² + 2)^p e^{-λ_i² t}` are finite and
bounded by `K (1/t)^n` for `0 < t ≤ 1`. -/
theorem exists_tsum_modePoly_heat_le {ι : Type*} (lam : ι → ℝ) [Finite {i // lam i = 0}]
    {c σ : ℝ} (hc : 0 < c) (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (hσ0 : 0 < σ)
    (hσ : Summable fun i => |lam i| ^ (-σ)) (p : ℕ) :
    ∃ (K : ℝ) (n : ℕ), 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun i => (lam i ^ 2 + 2) ^ p * Real.exp (-(lam i ^ 2) * t)) ∧
      ∑' i, (lam i ^ 2 + 2) ^ p * Real.exp (-(lam i ^ 2) * t) ≤ K * (1 / t) ^ n := by
  classical
  set n : ℕ := p + ⌈σ⌉₊ with hn
  have hZ : Summable fun i => (if lam i = 0 then 1 else 0 : ℝ) := by
    apply summable_of_hasFiniteSupport
    have hfin : {i | lam i = 0}.Finite :=
      Set.finite_coe_iff.mp (inferInstanceAs (Finite {i // lam i = 0}))
    refine hfin.subset (fun i hi => ?_)
    by_contra h
    exact hi (by simp only [Set.mem_ofPred_eq] at h; simp [h])
  have hite : ∀ i, (0 : ℝ) ≤ (if lam i = 0 then 1 else 0 : ℝ) := fun i => by
    split_ifs <;> norm_num
  set w : ι → ℝ := fun i => 2 ^ p * (if lam i = 0 then 1 else 0 : ℝ) +
    n.factorial * Real.exp 2 * |lam i| ^ (-σ) with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i =>
    add_nonneg (mul_nonneg (by positivity) (hite i))
      (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _))
  have hws : Summable w := (hZ.mul_left _).add (hσ.mul_left _)
  refine ⟨∑' i, w i, n, tsum_nonneg hw0, fun t ht ht1 => ?_⟩
  have h1t : (1 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have h1tn : (1 : ℝ) ≤ (1 / t) ^ n := one_le_pow₀ h1t
  have hbound : ∀ i, (lam i ^ 2 + 2) ^ p * Real.exp (-(lam i ^ 2) * t) ≤ (1 / t) ^ n * w i := by
    intro i
    rcases hgap i with h | h
    · have hl : (lam i ^ 2 + 2) ^ p * Real.exp (-(lam i ^ 2) * t) = 2 ^ p := by
        rw [h]; simp
      have hi : (if lam i = 0 then 1 else 0 : ℝ) = 1 := by simp [h]
      have hw1 : (2 : ℝ) ^ p ≤ w i := by
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ n.factorial * Real.exp 2)
          (Real.rpow_nonneg (abs_nonneg (lam i)) (-σ))
        simp only [hw, hi, mul_one]
        linarith
      rw [hl]
      calc (2 : ℝ) ^ p = 1 * 2 ^ p := (one_mul _).symm
        _ ≤ (1 / t) ^ n * w i := mul_le_mul h1tn hw1 (by positivity) (by positivity)
    · have habs : 0 < |lam i| := hc.trans_le h
      have hX : (1 : ℝ) ≤ lam i ^ 2 + 2 := by nlinarith [sq_nonneg (lam i)]
      have hlam : |lam i| ≤ lam i ^ 2 + 2 := by
        nlinarith [sq_abs (lam i), abs_nonneg (lam i)]
      have hσle : |lam i| ^ σ ≤ (lam i ^ 2 + 2) ^ ⌈σ⌉₊ := by
        calc |lam i| ^ σ ≤ (lam i ^ 2 + 2) ^ σ :=
              Real.rpow_le_rpow (abs_nonneg _) hlam hσ0.le
          _ ≤ (lam i ^ 2 + 2) ^ (⌈σ⌉₊ : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX (Nat.le_ceil σ)
          _ = (lam i ^ 2 + 2) ^ ⌈σ⌉₊ := Real.rpow_natCast _ _
      have hinv : |lam i| ^ (-σ) * |lam i| ^ σ = 1 := by
        rw [Real.rpow_neg (abs_nonneg _)]
        exact inv_mul_cancel₀ (Real.rpow_pos_of_pos habs σ).ne'
      have hpoly := c9_poly_exp_le n ht (lam i ^ 2) (sq_nonneg _)
      have hE : Real.exp (2 * t) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
      have hneg : Real.exp (-(lam i ^ 2) * t) = Real.exp (-(lam i ^ 2 * t)) := by
        rw [neg_mul]
      have hr0 : 0 ≤ |lam i| ^ (-σ) := Real.rpow_nonneg (abs_nonneg _) _
      have hwi : n.factorial * Real.exp 2 * |lam i| ^ (-σ) ≤ w i :=
        le_add_of_nonneg_left (mul_nonneg (by positivity) (hite i))
      calc (lam i ^ 2 + 2) ^ p * Real.exp (-(lam i ^ 2) * t)
          = |lam i| ^ (-σ) * (|lam i| ^ σ * ((lam i ^ 2 + 2) ^ p *
              Real.exp (-(lam i ^ 2 * t)))) := by
            rw [hneg, ← mul_assoc, hinv, one_mul]
        _ ≤ |lam i| ^ (-σ) * ((lam i ^ 2 + 2) ^ ⌈σ⌉₊ * ((lam i ^ 2 + 2) ^ p *
              Real.exp (-(lam i ^ 2 * t)))) := by
            gcongr
        _ = |lam i| ^ (-σ) * ((lam i ^ 2 + 2) ^ n * Real.exp (-(lam i ^ 2 * t))) := by
            rw [hn, pow_add]; ring
        _ ≤ |lam i| ^ (-σ) * (n.factorial * (1 / t) ^ n * Real.exp 2) := by
            exact mul_le_mul_of_nonneg_left (hpoly.trans (by gcongr)) hr0
        _ = (1 / t) ^ n * (n.factorial * Real.exp 2 * |lam i| ^ (-σ)) := by ring
        _ ≤ (1 / t) ^ n * w i := by gcongr
  have hsum : Summable (fun i => (lam i ^ 2 + 2) ^ p * Real.exp (-(lam i ^ 2) * t)) :=
    Summable.of_nonneg_of_le (fun i => by positivity) hbound (hws.mul_left _)
  refine ⟨hsum, ?_⟩
  calc ∑' i, (lam i ^ 2 + 2) ^ p * Real.exp (-(lam i ^ 2) * t)
      ≤ ∑' i, (1 / t) ^ n * w i := hsum.tsum_le_tsum hbound (hws.mul_left _)
    _ = (1 / t) ^ n * ∑' i, w i := tsum_mul_left
    _ = (∑' i, w i) * (1 / t) ^ n := mul_comm _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- **Uniform-in-time off-diagonal domination of the APS cylinder kernels.** There are `K, N` such
that for every `0 < t ≤ 1` some summable `M` with `Σ_i M_i ≤ K (1/t)^N` dominates
`|k_{λ_i}(t,u,v)| √(|φ_i(y)|² |φ_i(y')|²) ≤ M_i e^{-(u-v)²/4t}` for all `u, v ≥ 0`, `y, y'`, for both
the `D*D` and the `DD*` kernels. -/
theorem exists_apsCylinder_offDiag_uniform_bound (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ Mb : evenSigIdx g o → ℝ, Summable Mb ∧ ∑' i, Mb i ≤ K * (1 / t) ^ N ∧
        (∀ i, 0 ≤ Mb i) ∧ ∀ i u v y y', 0 ≤ u → 0 ≤ v →
          |apsHeatKernel (evenSigEigenvalue g o i) t u v| *
              Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤
            Mb i * Real.exp (-(u - v) ^ 2 / (4 * t)) ∧
          |apsHeatKernelAdj (evenSigEigenvalue g o i) t u v| *
              Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤
            Mb i * Real.exp (-(u - v) ^ 2 / (4 * t)) := by
  obtain ⟨q, B, hB, hρ⟩ := exists_evenModeDensity_le_poly g o
  obtain ⟨-, -, -, ⟨c, hc, hgap⟩, ⟨σ, hσ0, hσ⟩⟩ := evenSigEigenvalue_spec g o
  have hfin : Finite {i // evenSigEigenvalue g o i = 0} :=
    (evenSigEigenvalue_fiber_finite g o 0).to_subtype
  set lam := evenSigEigenvalue g o
  obtain ⟨K, n, hK, hS⟩ := exists_tsum_modePoly_heat_le lam hc hgap hσ0 hσ (q + 1)
  refine ⟨3 * B * K, n + 1, by positivity, fun t ht ht1 => ?_⟩
  obtain ⟨hsum, hle⟩ := hS t ht ht1
  have h1t : (1 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  refine ⟨fun i => 3 * B * (1 / t) * ((lam i ^ 2 + 2) ^ (q + 1) * Real.exp (-(lam i ^ 2) * t)),
    hsum.mul_left _, ?_, fun i => by positivity, fun i u v y y' hu hv => ?_⟩
  · rw [tsum_mul_left]
    calc 3 * B * (1 / t) * ∑' i, (lam i ^ 2 + 2) ^ (q + 1) * Real.exp (-(lam i ^ 2) * t)
        ≤ 3 * B * (1 / t) * (K * (1 / t) ^ n) := by gcongr
      _ = 3 * B * K * (1 / t) ^ (n + 1) := by rw [pow_succ]; ring
  · have hX : (1 : ℝ) ≤ lam i ^ 2 + 2 := by nlinarith [sq_nonneg (lam i)]
    have hD : Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤
        B * (lam i ^ 2 + 2) ^ q := by
      have hy := hρ i y
      have hy' := hρ i y'
      have h0 := evenModeDensity_nonneg g o i y
      have h0' := evenModeDensity_nonneg g o i y'
      rw [Real.sqrt_le_left (by positivity)]
      calc evenModeDensity g o i y * evenModeDensity g o i y' ≤
            (B * (lam i ^ 2 + 2) ^ q) * (B * (lam i ^ 2 + 2) ^ q) :=
            mul_le_mul hy hy' h0' (h0.trans hy)
        _ = (B * (lam i ^ 2 + 2) ^ q) ^ 2 := by ring
    have hsqrt : 2 / Real.sqrt (4 * Real.pi * t) ≤ 1 / t := by
      rw [div_le_div_iff₀ (by positivity) ht]
      have h4 : 2 * t ≤ Real.sqrt (4 * Real.pi * t) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith [Real.pi_gt_three]
      linarith
    have hlam : |lam i| ≤ lam i ^ 2 + 2 := by
      nlinarith [sq_abs (lam i), abs_nonneg (lam i)]
    have hcoef : 2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i| ≤ 3 * (1 / t) * (lam i ^ 2 + 2) := by
      have ha : 1 / t ≤ 1 / t * (lam i ^ 2 + 2) := le_mul_of_one_le_right (by positivity) hX
      have hb : lam i ^ 2 + 2 ≤ 1 / t * (lam i ^ 2 + 2) := le_mul_of_one_le_left (by positivity) h1t
      linarith
    have hsq0 := Real.sqrt_nonneg (evenModeDensity g o i y * evenModeDensity g o i y')
    have hG := (Real.exp_pos (-(u - v) ^ 2 / (4 * t))).le
    have he := (Real.exp_pos (-(lam i ^ 2) * t)).le
    have hmain : ∀ k : ℝ, |k| ≤ (2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) *
        Real.exp (-(lam i ^ 2) * t) * Real.exp (-(u - v) ^ 2 / (4 * t)) →
        |k| * Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤
          3 * B * (1 / t) * ((lam i ^ 2 + 2) ^ (q + 1) * Real.exp (-(lam i ^ 2) * t)) *
            Real.exp (-(u - v) ^ 2 / (4 * t)) := by
      intro k hk
      calc |k| * Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y')
          ≤ ((2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) *
              Real.exp (-(lam i ^ 2) * t) * Real.exp (-(u - v) ^ 2 / (4 * t))) *
              (B * (lam i ^ 2 + 2) ^ q) := mul_le_mul hk hD hsq0 (by positivity)
        _ ≤ ((3 * (1 / t) * (lam i ^ 2 + 2)) *
              Real.exp (-(lam i ^ 2) * t) * Real.exp (-(u - v) ^ 2 / (4 * t))) *
              (B * (lam i ^ 2 + 2) ^ q) := by gcongr
        _ = _ := by rw [pow_succ]; ring
    exact ⟨hmain _ (abs_apsHeatKernel_le (lam i) ht hu hv),
      hmain _ (abs_apsHeatKernelAdj_le (lam i) ht hu hv)⟩

end UniformCylinderBound

/-! ### Uniform-in-time domination of the normal derivative of the cylinder kernels

The same uniform bound for `∂_u k_λ(t,u,v)`, with Gaussian `e^{-(u-v)²/8t}`: the input for the
cut-off commutator of the cylinder piece of the APS parametrix. -/

section UniformCylinderDuBound
open SpectralEta Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- **Uniform-in-time domination of `∂_u` of the APS cylinder kernels.** There are `K, N` such that
for every `0 < t ≤ 1` some summable `M` with `Σ_i M_i ≤ K (1/t)^N` dominates
`|∂_u k_{λ_i}(t,u,v)| √(|φ_i(y)|² |φ_i(y')|²) ≤ M_i e^{-(u-v)²/8t}` for all `u, v ≥ 0`, `y, y'`, for
both the `D*D` and the `DD*` kernels. -/
theorem exists_apsCylinderDu_offDiag_uniform_bound (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ Mb : evenSigIdx g o → ℝ, Summable Mb ∧ ∑' i, Mb i ≤ K * (1 / t) ^ N ∧
        (∀ i, 0 ≤ Mb i) ∧ ∀ i u v y y', 0 ≤ u → 0 ≤ v →
          |apsHeatKernelDu (evenSigEigenvalue g o i) t u v| *
              Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤
            Mb i * Real.exp (-(u - v) ^ 2 / (8 * t)) ∧
          |apsHeatKernelAdjDu (evenSigEigenvalue g o i) t u v| *
              Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤
            Mb i * Real.exp (-(u - v) ^ 2 / (8 * t)) := by
  obtain ⟨q, B, hB, hρ⟩ := exists_evenModeDensity_le_poly g o
  obtain ⟨-, -, -, ⟨c, hc, hgap⟩, ⟨σ, hσ0, hσ⟩⟩ := evenSigEigenvalue_spec g o
  have hfin : Finite {i // evenSigEigenvalue g o i = 0} :=
    (evenSigEigenvalue_fiber_finite g o 0).to_subtype
  set lam := evenSigEigenvalue g o
  obtain ⟨K, n, hK, hS⟩ := exists_tsum_modePoly_heat_le lam hc hgap hσ0 hσ (q + 1)
  refine ⟨4 * B * K, n + 1, by positivity, fun t ht ht1 => ?_⟩
  obtain ⟨hsum, hle⟩ := hS t ht ht1
  have h1t : (1 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  refine ⟨fun i => 4 * B * (1 / t) * ((lam i ^ 2 + 2) ^ (q + 1) * Real.exp (-(lam i ^ 2) * t)),
    hsum.mul_left _, ?_, fun i => by positivity, fun i u v y y' hu hv => ?_⟩
  · rw [tsum_mul_left]
    calc 4 * B * (1 / t) * ∑' i, (lam i ^ 2 + 2) ^ (q + 1) * Real.exp (-(lam i ^ 2) * t)
        ≤ 4 * B * (1 / t) * (K * (1 / t) ^ n) := by gcongr
      _ = 4 * B * K * (1 / t) ^ (n + 1) := by rw [pow_succ]; ring
  · have hX : (1 : ℝ) ≤ lam i ^ 2 + 2 := by nlinarith [sq_nonneg (lam i)]
    have hD : Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤
        B * (lam i ^ 2 + 2) ^ q := by
      have hy := hρ i y
      have hy' := hρ i y'
      have h0 := evenModeDensity_nonneg g o i y
      have h0' := evenModeDensity_nonneg g o i y'
      rw [Real.sqrt_le_left (by positivity)]
      calc evenModeDensity g o i y * evenModeDensity g o i y' ≤
            (B * (lam i ^ 2 + 2) ^ q) * (B * (lam i ^ 2 + 2) ^ q) :=
            mul_le_mul hy hy' h0' (h0.trans hy)
        _ = (B * (lam i ^ 2 + 2) ^ q) ^ 2 := by ring
    have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    have hst0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hst1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
    have htle : t ≤ Real.sqrt t := by nlinarith
    have h4 : 2 * Real.sqrt t ≤ Real.sqrt (4 * Real.pi * t) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [Real.sq_sqrt ht.le, Real.pi_gt_three]
    have hpi : 1 ≤ Real.sqrt Real.pi := Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
    have hlam : |lam i| ≤ lam i ^ 2 + 2 := by
      nlinarith [sq_abs (lam i), abs_nonneg (lam i)]
    have hc1 : 2 / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) ≤ 1 / t := by
      rw [div_le_div_iff₀ (by positivity) ht]
      nlinarith
    have hc3 : |lam i| / (Real.sqrt Real.pi * Real.sqrt t) ≤ (lam i ^ 2 + 2) * (1 / t) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) ht]
      have hpt : t ≤ Real.sqrt Real.pi * Real.sqrt t := by nlinarith
      calc |lam i| * t ≤ (lam i ^ 2 + 2) * t := by gcongr
        _ ≤ (lam i ^ 2 + 2) * (Real.sqrt Real.pi * Real.sqrt t) := by gcongr
    have hcoef : 2 / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) + 2 * lam i ^ 2 +
        |lam i| / (Real.sqrt Real.pi * Real.sqrt t) ≤ 4 * (1 / t) * (lam i ^ 2 + 2) := by
      have ha : 1 / t ≤ 1 / t * (lam i ^ 2 + 2) := le_mul_of_one_le_right (by positivity) hX
      have hb : lam i ^ 2 + 2 ≤ 1 / t * (lam i ^ 2 + 2) := le_mul_of_one_le_left (by positivity) h1t
      nlinarith [sq_nonneg (lam i)]
    have hsq0 := Real.sqrt_nonneg (evenModeDensity g o i y * evenModeDensity g o i y')
    have hmain : ∀ k : ℝ, |k| ≤ (2 / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) +
        2 * lam i ^ 2 + |lam i| / (Real.sqrt Real.pi * Real.sqrt t)) *
        Real.exp (-(lam i ^ 2) * t) * Real.exp (-(u - v) ^ 2 / (8 * t)) →
        |k| * Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤
          4 * B * (1 / t) * ((lam i ^ 2 + 2) ^ (q + 1) * Real.exp (-(lam i ^ 2) * t)) *
            Real.exp (-(u - v) ^ 2 / (8 * t)) := by
      intro k hk
      calc |k| * Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y')
          ≤ ((2 / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) + 2 * lam i ^ 2 +
              |lam i| / (Real.sqrt Real.pi * Real.sqrt t)) *
              Real.exp (-(lam i ^ 2) * t) * Real.exp (-(u - v) ^ 2 / (8 * t))) *
              (B * (lam i ^ 2 + 2) ^ q) := mul_le_mul hk hD hsq0 (by positivity)
        _ ≤ ((4 * (1 / t) * (lam i ^ 2 + 2)) *
              Real.exp (-(lam i ^ 2) * t) * Real.exp (-(u - v) ^ 2 / (8 * t))) *
              (B * (lam i ^ 2 + 2) ^ q) := by gcongr
        _ = _ := by rw [pow_succ]; ring
    exact ⟨hmain _ (abs_apsHeatKernelDu_le (lam i) ht hu hv),
      hmain _ (abs_apsHeatKernelAdjDu_le (lam i) ht hu hv)⟩

end UniformCylinderDuBound

end IndexTheory
