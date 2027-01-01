/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Distance.Calabi
import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
import DifferentialGeometry.Geometry.Operator.Laplacian.Comparison
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import DifferentialGeometry.Geometry.Metric.Completeness
import RicciFlow.Geometry.LaplacianViscosity
import RicciFlow.Geometry.SuperRicciFlow
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The sharp viscosity Laplacian comparison for the squared distance under `Ric ≥ 0`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
`H_n`-concentration, static case. For a static metric the variance bound of the source reduces,
one variable at a time, to the Laplacian comparison `Δ_x d(O, x)² ≤ 2n` for a metric with
`Ric ≥ 0` on an `n`-manifold. It holds in the viscosity sense on the whole manifold, including
the pole `O` and the cut locus of `O`:

- the viscosity notion is `IsLaplacianLEViscosityAt g f c x` (module
  `RicciFlow.Geometry.LaplacianViscosity`): every globally smooth `w` with `w - f` locally
  maximal at `x` satisfies `Δ_g w (x) ≤ c`;
- `isLaplacianLEViscosityAt_sqDist_self`: at the pole, `Δ w (O) ≤ 2n` for every smooth `w`
  with `w - d(O, ·)²` locally maximal at `O`, for any metric. The proof traces the Hessian of
  `w` along the unit-speed geodesics `γ_i` with `γ_i'(0)` an orthonormal basis, using
  `d(O, γ_i(s)) ≤ |s|`;
- `isLaplacianLEViscosityAt_sqDist`: **the comparison** `Δ d(O, ·)² ≤ 2n` in the viscosity
  sense at every point, for `Ric ≥ 0`. Away from the pole it uses Calabi's trick with a split
  minimizing geodesic: the support function `ρ̃ = s₀ r + d(γ(s₀ r), ·)` is smooth near `x`, lies
  above `d(O, ·)`, has `|∇ρ̃| = 1` and the sharp bound `Δ ρ̃ ≤ (n - 1)/((1 - s₀) r)`
  (DifferentialGeometry's `exists_calabiTail_of_split`, `exists_intrMean_on`,
  `calabi_support_of_tail_of_frame`). Then `Δ ρ̃² ≤ 2(n - 1)/(1 - s₀) + 2`, and `s₀ → 0`.

The constant `2n` is sharp (Euclidean space). The library's packaged barrier
`dist_isLaplacianLEBarrierAt` has the weaker constant `2(n - 1)/r`; the split tail recovers the
sharp one.
-/

open Set Filter Function Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- One-variable second derivative test: at a local maximum of a smooth function the second
derivative is nonpositive. -/
private theorem deriv_deriv_nonpos_of_isLocalMax {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) {a : ℝ}
    (hmax : IsLocalMax m a) : deriv (deriv m) a ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hd : deriv m a = 0 := hmax.deriv_eq_zero
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := deriv m) hpos hd
  have hright := deriv_pos_right_of_sign_deriv (f := m) (nhdsWithin_le_nhds hsign)
  obtain ⟨b, hab, hb⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hright
  have hlt : ∀ s ∈ Ioo a b, m a < m s := by
    intro s hs
    have hmono := strictMonoOn_of_deriv_pos (convex_Icc a s) hm.continuous.continuousOn
      (fun t ht => by
        rw [interior_Icc] at ht
        exact hb ⟨ht.1, ht.2.trans hs.2⟩)
    exact hmono (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1
  obtain ⟨s, hs1, hs2⟩ :=
    ((hmax.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hab)).exists
  exact (lt_irrefl _ ((hlt s hs2).trans_le hs1))

/-- If a smooth `k` satisfies `k s ≤ k 0 + s²` near `0`, then `k''(0) ≤ 2`. -/
private theorem iterate_deriv_two_le_of_le_add_sq {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hle : ∀ᶠ s in 𝓝 (0 : ℝ), k s ≤ k 0 + s ^ 2) : deriv^[2] k 0 ≤ 2 := by
  set m : ℝ → ℝ := fun s => k s - s ^ 2 with hm
  have hk1 : Differentiable ℝ k := hk.differentiable (by simp)
  have hdk : Differentiable ℝ (deriv k) :=
    (hk.iterate_deriv 1).differentiable (by simp)
  have hdm : deriv m = fun s => deriv k s - 2 * s := by
    funext s
    have h : HasDerivAt (fun x => k x - x ^ 2) (deriv k s - 2 * s) s := by
      convert (hk1 s).hasDerivAt.sub (hasDerivAt_pow 2 s) using 1
      norm_num
    exact h.deriv
  have hddm : deriv (deriv m) 0 = deriv (deriv k) 0 - 2 := by
    have h : HasDerivAt (fun x => deriv k x - 2 * x) (deriv (deriv k) 0 - 2) 0 := by
      convert (hdk 0).hasDerivAt.sub ((hasDerivAt_id (0 : ℝ)).const_mul 2) using 1
      · funext x
        simp
      · ring
    rw [hdm]
    exact h.deriv
  have hmax : IsLocalMax m 0 := by
    filter_upwards [hle] with s hs
    simp only [hm]
    norm_num
    linarith
  have hsm : ContDiff ℝ ∞ m := hk.sub (contDiff_id.pow 2)
  have h := deriv_deriv_nonpos_of_isLocalMax hsm hmax
  rw [hddm] at h
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  linarith

variable [CompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **The comparison at the pole.** For any metric on a compact manifold, `Δ d(O, ·)² ≤ 2n`
holds at `O` in the viscosity sense: if `w` is smooth and `w - d(O, ·)²` has a local maximum at
`O`, then `Δ_g w (O) ≤ 2n`. Along the geodesic `γ` with `γ(0) = O` and unit `γ'(0) = e`,
`w(γ(s)) ≤ w(O) + d(O, γ(s))² ≤ w(O) + s²`, so `Hess w (e, e) = (w ∘ γ)''(0) ≤ 2`; summing over
an orthonormal basis gives the bound. -/
theorem isLaplacianLEViscosityAt_sqDist_self (g : SmoothRiemannianMetric I M) (O : M) :
    IsLaplacianLEViscosityAt g (fun y => (riemannianEDistOf (I := I) g O y).toReal ^ 2)
      (2 * Module.finrank ℝ E) O := by
  intro w hw hmax
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := (RiemannianMetricComplete.of_compact g).complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g := fun y v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  obtain ⟨B, hB⟩ := Tensor0SBundle.exists_orthonormal_basis g O
  rw [laplacian_eq_sum_hessFun g w hw O B hB]
  have hterm : ∀ i, hessFun g w O (B i) (B i) ≤ 2 := by
    intro i
    set v : TangentSpace I O := B i with hv
    set γ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm O v with hγ
    have hγs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := intrinsicGeodesic_contMDiff g hEnorm O v
    have hγg := intrinsicGeodesic_isGeodesic g hEnorm O v
    have hγ0 : γ 0 = O := intrinsicGeodesic_zero g hEnorm O v
    have hγ'0 := intrinsicGeodesic_mfderiv_zero g hEnorm O v
    have h2 := deriv2_comp_geo g hw hγs hγg 0
    have hvv : g.inner O v v = 1 := by simpa using hB i i
    have hk : ContDiff ℝ ∞ (w ∘ γ) := by
      rw [← contMDiff_iff_contDiff]
      exact hw.comp hγs
    have hdist : ∀ s : ℝ, (riemannianEDistOf (I := I) g O (γ s)).toReal ≤ |s| := by
      intro s
      rw [riemannianEDistOf_eq_riemannianEDist g hEnorm]
      have hsq : Real.sqrt (g.inner O v v) = 1 := by rw [hvv, Real.sqrt_one]
      rcases le_total 0 s with hs | hs
      · have h := intrinsicGeodesic_riemannianEDist_le g hEnorm O v hs
        rw [intrinsicGeodesic_zero, hsq, one_mul, sub_zero] at h
        rw [abs_of_nonneg hs]
        exact ENNReal.toReal_le_of_le_ofReal hs h
      · have h := intrinsicGeodesic_riemannianEDist_le g hEnorm O v hs
        rw [intrinsicGeodesic_zero, hsq, one_mul, zero_sub, riemannianEDist_comm] at h
        rw [abs_of_nonpos hs]
        exact ENNReal.toReal_le_of_le_ofReal (neg_nonneg.mpr hs) h
    have hle : ∀ᶠ s in 𝓝 (0 : ℝ), (w ∘ γ) s ≤ (w ∘ γ) 0 + s ^ 2 := by
      have hcont : Tendsto γ (𝓝 0) (𝓝 O) := by
        rw [← hγ0]
        exact hγs.continuous.tendsto 0
      filter_upwards [hcont.eventually hmax] with s hs
      simp only [Function.comp_apply, hγ0]
      have hO : (riemannianEDistOf (I := I) g O O).toReal = 0 := by
        rw [riemannianEDistOf_eq_riemannianEDist g hEnorm, riemannianEDist_self,
          ENNReal.toReal_zero]
      simp only [hO] at hs
      have hd := hdist s
      have hd0 : 0 ≤ (riemannianEDistOf (I := I) g O (γ s)).toReal := ENNReal.toReal_nonneg
      have : (riemannianEDistOf (I := I) g O (γ s)).toReal ^ 2 ≤ s ^ 2 := by
        rw [← sq_abs s]
        exact pow_le_pow_left₀ hd0 hd 2
      linarith
    have hbound := iterate_deriv_two_le_of_le_add_sq hk hle
    rw [h2] at hbound
    have hrw : ∀ (x : M) (hx : x = O) (u : TangentSpace I x), (u : E) = (v : E) →
        hessFun g w x u u = hessFun g w O v v := by
      rintro x rfl u hu
      rw [show u = v from hu]
    exact (hrw (γ 0) hγ0 _ hγ'0).symm.le.trans hbound
  calc ∑ i, hessFun g w O (B i) (B i) ≤
        ∑ _i : Fin (Module.finrank ℝ (TangentSpace I O)), (2 : ℝ) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * Module.finrank ℝ E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        rfl

variable [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Calabi's bound away from the pole with the split parameter `s₀`. -/
private theorem laplacian_le_of_isLocalMax_sub_sqDist_split (g : SmoothRiemannianMetric I M)
    (hg : RicciNonneg g) {O x : M} (hOx : O ≠ x)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w)
    (hmax : IsLocalMax (fun y => w y - (riemannianEDistOf (I := I) g O y).toReal ^ 2) x)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (hs₀half : s₀ ≤ 1 / 2) :
    laplacian (LeviCivita g) g w x ≤
      2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (1 - s₀) + 2 := by
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := (RiemannianMetricComplete.of_compact g).complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g := fun y v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  have hfin : riemannianEDist I O x ≠ ⊤ := riemannianEDist_ne_top (I := I) O x
  have hr : 0 < (riemannianEDist I O x).toReal := by
    refine ENNReal.toReal_pos (fun h0 => hOx ?_) hfin
    exact riemannianEDist_eq_zero_imp_eq (I := I) O x h0
  obtain ⟨v, hexp, hlen⟩ := minExp_of_ne_top (I := I) g hEnorm O x hfin
  obtain ⟨tail, -, hterm⟩ := exists_calabiTail_of_split (I := I) g hEnorm v hexp hlen hr rfl
    s₀ hs₀ hs₀half
  have hsqrt_pos :
      0 < Real.sqrt (g.inner tail.splitPoint tail.endpointVector tail.endpointVector) := by
    rw [tail.endpointVector_norm]
    exact tail.terminalLength_pos
  have hu_pos : 0 < g.inner tail.splitPoint tail.endpointVector tail.endpointVector :=
    Real.sqrt_pos.mp hsqrt_pos
  obtain ⟨wf, hwLI, hwperp, hmean⟩ := VolumeComparison.exists_intrMean_on (I := I) g hEnorm
    tail.splitPoint tail.endpointVector 0 tail.conjugateScale le_rfl tail.one_lt_conjugateScale
    hu_pos tail.no_conjugate (fun _ t _ => by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
        zero_mul]
      exact hg _ _)
  obtain ⟨hrho_inf, hrho_x, hupper, hrho_ev, hrho_grad, hgrad_norm, hlap_eq⟩ :=
    calabi_support_of_tail_of_frame (I := I) g hEnorm tail wf hwLI hwperp
  set rho : M → ℝ := fun y => tail.initialLength + branchRadius (I := I) g tail.branch y
    with hrho_def
  dsimp only at hmean
  rw [tail.endpointVector_norm] at hmean
  have hlap_rho : laplacian (LeviCivita g) g rho x ≤
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / tail.terminalLength := by
    rw [hlap_eq]
    simpa using hmean
  have hdistOf : ∀ y, (riemannianEDistOf (I := I) g O y).toReal =
      (riemannianEDist I O y).toReal := fun y => by
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm]
  have hmin : IsLocalMin (fun y => rho y * rho y - w y) x := by
    filter_upwards [hupper, hmax] with y hy hmy
    simp only [hdistOf] at hmy
    have h0 : 0 ≤ (riemannianEDist I O y).toReal := ENNReal.toReal_nonneg
    have hsq : (riemannianEDist I O y).toReal ^ 2 ≤ rho y * rho y := by
      rw [sq]
      exact mul_le_mul hy hy h0 (h0.trans hy)
    have hx : rho x * rho x = (riemannianEDist I O x).toReal ^ 2 := by rw [hrho_x, sq]
    change rho x * rho x - w x ≤ rho y * rho y - w y
    rw [hx]
    linarith
  have hcmp := laplacian_le_of_isLocalMin_sub (LeviCivita g) g (leviCivita_isMetricCompatible g)
    (BoundarylessManifold.isInteriorPoint (I := I)) ((hrho_inf.mul hrho_inf).of_le (by simp))
    ((hw x).of_le (by simp)) hmin
  have hmul : laplacian (LeviCivita g) g (rho * rho) x =
      rho x * laplacian (LeviCivita g) g rho x + rho x * laplacian (LeviCivita g) g rho x +
        2 * g.inner x (gradientFun g rho x) (gradientFun g rho x) :=
    laplacian_mul_at (LeviCivita g) g hrho_ev hrho_ev hrho_grad hrho_grad
  rw [hmul, hgrad_norm, hrho_x] at hcmp
  rw [hterm] at hlap_rho
  have h1s : 0 < 1 - s₀ := sub_pos.mpr hs₀.2
  have key : (riemannianEDist I O x).toReal * laplacian (LeviCivita g) g rho x ≤
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (1 - s₀) := by
    calc (riemannianEDist I O x).toReal * laplacian (LeviCivita g) g rho x ≤
          (riemannianEDist I O x).toReal * (((Module.finrank ℝ E - 1 : ℕ) : ℝ) /
            ((1 - s₀) * (riemannianEDist I O x).toReal)) :=
          mul_le_mul_of_nonneg_left hlap_rho hr.le
      _ = ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (1 - s₀) := by
          field_simp
  rw [mul_div_assoc]
  linarith

/-- **The sharp Laplacian comparison for the squared distance (journal Theorem 3.36(B), static
case, analytic input).** On a compact connected boundaryless `n`-manifold with `Ric_g ≥ 0`,
for every pole `O` the squared distance `d_g(O, ·)²` satisfies `Δ_g d_g(O, ·)² ≤ 2n` in the
viscosity sense at every point, including `O` and the cut locus of `O`. -/
theorem isLaplacianLEViscosityAt_sqDist (g : SmoothRiemannianMetric I M) (hg : RicciNonneg g)
    (O x : M) :
    IsLaplacianLEViscosityAt g (fun y => (riemannianEDistOf (I := I) g O y).toReal ^ 2)
      (2 * Module.finrank ℝ E) x := by
  rcases eq_or_ne O x with rfl | hOx
  · exact isLaplacianLEViscosityAt_sqDist_self g O
  intro w hw hmax
  have hn1 : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  set m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) with hm
  have hmn : m = n - 1 := by rw [hm, hn, Nat.cast_sub hn1, Nat.cast_one]
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast hn1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set s₀ : ℝ := min (1 / 2) (ε / (4 * n)) with hs₀
  have hs₀pos : 0 < s₀ := lt_min (by norm_num) (by positivity)
  have hs₀half : s₀ ≤ 1 / 2 := min_le_left _ _
  have hs₀ε : s₀ ≤ ε / (4 * n) := min_le_right _ _
  have h := laplacian_le_of_isLocalMax_sub_sqDist_split g hg hOx hw hmax
    ⟨hs₀pos, by linarith⟩ hs₀half
  have h1s : 0 < 1 - s₀ := by linarith
  have hdiv : 2 * m / (1 - s₀) ≤ 2 * m + 4 * m * s₀ := by
    rw [div_le_iff₀ h1s]
    nlinarith [mul_nonneg hm0 hs₀pos.le]
  have hms : 4 * m * s₀ ≤ ε := by
    have h4 : 4 * n * s₀ ≤ ε := by
      rw [le_div_iff₀ (by positivity)] at hs₀ε
      linarith
    nlinarith
  linarith

end RicciFlow.Geometry

end
