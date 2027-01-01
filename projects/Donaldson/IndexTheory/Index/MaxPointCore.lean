import IndexTheory.Index.SpinCBundleConnectionLaplacian4
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# The maximum-point inequality for Codex's spin-c connection Laplacian (core)

At a maximum point `x₀` of `x ↦ ‖s x‖` of a smooth positive spinor `s` on a manifold without
boundary, for every Codex spin-c connection `A` with smooth frame data,
`0 ≤ Re ⟪∇_A*∇_A s (x₀), s x₀⟫`, where `∇*∇ = positiveConnectionLaplacian A g` is the negative
metric trace of the covariant Hessian (`maxPoint_re_inner_nonneg`).

Proof. Take the frame fields `Y_a` of the chart at `x₀`. Along an integral curve `γ` of `Y_a`
through `x₀`, the function `ψ t = ‖s (γ t)‖²` has a maximum at `0`. By metric compatibility of the
connection, `ψ' t = 2 Re ⟪∇_{Y_a} s, s⟫ (γ t)`, and the derivative of this at `0` is
`2 (Re ⟪∇_{X_a} ∇_{Y_a} s, s⟫ + ‖∇_{X_a} s‖²)` (`X_a = Y_a x₀`). The one-variable second
derivative test gives `Re ⟪∇_{X_a} ∇_{Y_a} s, s⟫ ≤ -‖∇_{X_a} s‖²`, and the first derivative
test gives `Re ⟪∇_v s, s⟫ = 0` at `x₀` for every tangent vector `v` (so the Levi-Civita
correction term of the Hessian drops out). Summing over `a` gives the claim.
-/

noncomputable section

namespace IndexTheory.Analysis.MaxPoint
open Bundle Set Filter
open IndexTheory.Index IndexTheory.Index.Spin4 IndexTheory.Index.Spin4.BundleConnectionLaplacian4
open scoped Manifold ContDiff Topology

/-- **One-variable second derivative test.** If `φ` has a local maximum at `0`, `φ' = d` near `0`
and `d` has derivative `c` at `0`, then `c ≤ 0`. -/
theorem second_deriv_nonpos_of_isLocalMax {φ d : ℝ → ℝ} {c : ℝ}
    (hmax : IsLocalMax φ 0) (hφ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (d t) t)
    (hd : HasDerivAt d c 0) : c ≤ 0 := by
  have hd0 : d 0 = 0 := hmax.hasDerivAt_eq_zero hφ.self_of_nhds
  by_contra hc
  rw [not_le] at hc
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < d t := by
    have := hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hc)
    filter_upwards [this, self_mem_nhdsWithin] with t ht ht0
    simp only [zero_add, hd0, sub_zero, smul_eq_mul] at ht
    have ht0' : (0 : ℝ) < t := ht0
    exact (pos_iff_pos_of_mul_pos ht).mp (inv_pos.mpr ht0')
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt φ (d t) t ∧ φ t ≤ φ 0 :=
    nhdsWithin_le_nhds (hφ.and hmax)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h1.and h2)
  have hu0 : (0 : ℝ) < u := hu
  set b := u / 2
  have hb : 0 < b := by positivity
  have hbu : b < u := by simp only [b]; linarith
  have hcont : ContinuousOn φ (Icc 0 b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; exact hφ.self_of_nhds.continuousAt
    · exact (hsub ⟨h, lt_of_le_of_lt ht.2 hbu⟩).2.1.continuousAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ d hb hcont
    (fun t ht => (hsub ⟨ht.1, ht.2.trans hbu⟩).2.1)
  have hpos : 0 < d ξ := (hsub ⟨hξ.1, hξ.2.trans hbu⟩).1
  have hle : φ b ≤ φ 0 := (hsub ⟨hb, hbu⟩).2.2
  rw [hslope, sub_zero] at hpos
  have : 0 < φ b - φ 0 := by
    have := mul_pos hpos hb
    rwa [div_mul_cancel₀ _ hb.ne'] at this
  linarith

section Curve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Chain rule along a curve: a vector-valued function composed with a curve of velocity `v`
has derivative `mvfderiv h (γ t) v`. -/
theorem hasDerivAt_comp_of_hasMFDerivAt {h : M → W} {γ : ℝ → M} {t : ℝ}
    {v : TangentSpace I (γ t)}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hh : MDifferentiableAt I 𝓘(ℝ, W) h (γ t)) :
    HasDerivAt (fun τ => h (γ τ)) (mvfderiv I h (γ t) v) t := by
  have h1 := hh.hasMFDerivAt.comp t hγ
  rw [hasMFDerivAt_iff_hasFDerivAt] at h1
  rw [hasDerivAt_iff_hasFDerivAt]
  refine h1.congr_fderiv ?_
  ext
  change mfderiv I 𝓘(ℝ, W) h (γ t) ((1 : ℝ) • v) = (1 : ℝ) • mfderiv I 𝓘(ℝ, W) h (γ t) v
  rw [one_smul, one_smul]

end Curve

/-- The real part of `⟪v, v⟫` is `‖v‖²`. -/
theorem re_inner_self_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (v : F) :
    (inner ℂ v v).re = ‖v‖ ^ 2 := by
  exact inner_self_eq_norm_sq (𝕜 := ℂ) v

/-- The real part of `⟪v, w⟫` is symmetric. -/
theorem re_inner_comm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (v w : F) :
    (inner ℂ v w).re = (inner ℂ w v).re := by
  rw [← inner_conj_symm (𝕜 := ℂ) v w, Complex.conj_re]

section Spinor
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- The Hermitian product of two differentiable positive spinor sections is differentiable. -/
theorem mdifferentiableAt_inner_section {u v : ∀ x, C.positiveCore.Fiber x} {x : M}
    (hu : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, u y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
    (hv : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, v y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x) :
    MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => inner ℂ (u y) (v y)) x := by
  let Z := C.positiveRealCore
  have hu' := mdifferentiableAt_coreChartCoordinates Z hu _ (Z.mem_baseSet_at x)
  have hv' := mdifferentiableAt_coreChartCoordinates Z hv _ (Z.mem_baseSet_at x)
  have heq : (fun y => inner ℂ (u y) (v y)) = fun y =>
      inner ℂ (coreChartCoordinates Z (Z.indexAt x) u y)
        (coreChartCoordinates Z (Z.indexAt x) v y) :=
    funext fun y => (C.positiveLocalTriv_inner (Z.indexAt x) y (u y) (v y)).symm
  rw [heq]
  exact ((contDiff_inner (𝕜 := ℂ) (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt
    (by simp)).comp x (hu'.prodMk_space hv')

/-- **Along one vector field.** Let `s` be a differentiable positive spinor whose norm is maximal
at `x₀`, and `Y` a `C¹` vector field near `x₀` with `∇_Y s` differentiable at `x₀`. Then
`Re ⟪∇_{Y x₀} s, s x₀⟫ = 0` and `Re ⟪∇_{Y x₀} (∇_Y s), s x₀⟫ ≤ -‖∇_{Y x₀} s‖²`. -/
theorem re_inner_along_field (A : SpinCConnectionForms4 C) (s : ∀ x, C.positiveCore.Fiber x)
    (hs : ∀ y, MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) y)
    {x₀ : M} (hmax : ∀ y, ‖s y‖ ≤ ‖s x₀‖) (Y : ∀ y : M, TangentSpace I y)
    (hY : ContMDiffAt I I.tangent 1 (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x₀)
    (hT : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, A.positiveCovariantDerivative s y (Y y)⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber)) x₀) :
    (inner ℂ (A.positiveCovariantDerivative s x₀ (Y x₀)) (s x₀)).re = 0 ∧
      (inner ℂ (A.positiveCovariantDerivative (fun y => A.positiveCovariantDerivative s y (Y y))
        x₀ (Y x₀)) (s x₀)).re ≤ -‖A.positiveCovariantDerivative s x₀ (Y x₀)‖ ^ 2 := by
  obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt (I := I) (v := Y) (0 : ℝ) hY
    BoundarylessManifold.isInteriorPoint
  subst hγ0
  set T : ∀ y, C.positiveCore.Fiber y := fun y => A.positiveCovariantDerivative s y (Y y)
    with hTdef
  set N : M → ℂ := fun y => inner ℂ (s y) (s y) with hNdef
  set K : M → ℂ := fun y => inner ℂ (T y) (s y) with hKdef
  have hN : ∀ y, MDifferentiableAt I 𝓘(ℝ, ℂ) N y := fun y =>
    mdifferentiableAt_inner_section (hs y) (hs y)
  have hK : MDifferentiableAt I 𝓘(ℝ, ℂ) K (γ 0) := mdifferentiableAt_inner_section hT (hs _)
  -- metric compatibility
  have hNd : ∀ y (w : TangentSpace I y),
      (mvfderiv I N y w).re = 2 * (inner ℂ (A.positiveCovariantDerivative s y w) (s y)).re := by
    intro y w
    rw [A.positiveCovariantDerivative_metric (hs y) (hs y) w, Complex.add_re,
      re_inner_comm (s y)]
    ring
  have hKd : (mvfderiv I K (γ 0) (Y (γ 0))).re =
      (inner ℂ (A.positiveCovariantDerivative T (γ 0) (Y (γ 0))) (s (γ 0))).re +
        ‖A.positiveCovariantDerivative s (γ 0) (Y (γ 0))‖ ^ 2 := by
    rw [A.positiveCovariantDerivative_metric hT (hs _) (Y (γ 0)), Complex.add_re]
    congr 1
    exact re_inner_self_eq _
  -- the squared norm along the curve
  let ψ : ℝ → ℝ := fun t => (N (γ t)).re
  have hψmax : IsLocalMax ψ 0 := Filter.Eventually.of_forall fun t => by
    change (inner ℂ (s (γ t)) (s (γ t))).re ≤ (inner ℂ (s (γ 0)) (s (γ 0))).re
    rw [re_inner_self_eq, re_inner_self_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmax _) 2
  have hψd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt ψ (2 * (K (γ t)).re) t := by
    filter_upwards [hγ] with t ht
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_comp_of_hasMFDerivAt ht (hN (γ t)))
    refine h2.congr_deriv ?_
    rw [Complex.reCLM_apply, hNd]
  have hd : HasDerivAt (fun t => 2 * (K (γ t)).re) (2 * (mvfderiv I K (γ 0) (Y (γ 0))).re) 0 :=
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_comp_of_hasMFDerivAt hγ.self_of_nhds hK))).const_mul 2
  have h1 := hψmax.hasDerivAt_eq_zero hψd.self_of_nhds
  have h2 := second_deriv_nonpos_of_isLocalMax hψmax hψd hd
  constructor
  · have : (K (γ 0)).re = 0 := by linarith
    exact this
  · rw [hKd] at h2
    linarith

/-- **The maximum-point inequality** (Ayush, request A2a). On a manifold without boundary, for
every Codex spin-c connection `A` with smooth frame data, every smooth positive spinor `s` and
every maximum point `x₀` of `x ↦ ‖s x‖`, the connection Laplacian `∇*∇ s` pairs nonnegatively
with `s` at `x₀`. In fact `Re ⟪∇*∇ s, s⟫ (x₀) ≥ Σ_a ‖∇_{e_a} s (x₀)‖²`. -/
theorem maxPoint_re_inner_nonneg [T2Space M] (A : SpinCConnectionForms4 C)
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) (x₀ : M)
    (hmax : IsMaxOn (fun x => ‖s x‖) Set.univ x₀) :
    0 ≤ (inner ℂ (positiveConnectionLaplacian A g s x₀) (s x₀)).re := by
  set LC := DifferentialGeometry.Geometry.Connection.LeviCivita g
  set k := C.indexAt x₀
  have hk : x₀ ∈ C.baseSet k := C.mem_baseSet_at x₀
  let Q := (q k x₀).toContinuousLinearEquiv g
  let Y : Fin 4 → ∀ y : M, TangentSpace I y := fun a y =>
    ((q k y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)
  have hYs : ∀ a, ContMDiffAt I I.tangent ∞ (fun y => (⟨y, Y a y⟩ : TangentBundle I M)) x₀ :=
    fun a => (R.frame_smooth k a).contMDiffAt ((C.isOpen_baseSet k).mem_nhds hk)
  have hs : ∀ y, MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) y :=
    fun y => s.mdifferentiableAt
  have hDs := (BundleConnectionSmooth4.contMDiff_positiveCovariantDerivative A g q R
    s.contMDiff).mdifferentiableAt (x := x₀) (by simp)
  have hT : ∀ a, MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, A.positiveCovariantDerivative s y (Y a y)⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber)) x₀ :=
    fun a => hDs.clm_bundle_apply ((hYs a).mdifferentiableAt (by simp))
  have hmax' : ∀ y, ‖s y‖ ≤ ‖s x₀‖ := fun y => hmax (mem_univ y)
  have key := fun a =>
    re_inner_along_field A s hs hmax' (Y a) ((hYs a).of_le (by norm_num)) (hT a)
  -- the first-order term vanishes in every direction
  have hzero : ∀ v : TangentSpace I x₀,
      (inner ℂ (A.positiveCovariantDerivative s x₀ v) (s x₀)).re = 0 := by
    intro v
    have hv : v = ∑ b : Fin 4, (Q v) b • Y b x₀ := by
      have h := ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (Q v)).symm
      simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at h
      conv_lhs => rw [← Q.symm_apply_apply v, h]
      simp only [map_sum, map_smul]
      rfl
    rw [hv, map_sum, sum_inner, Complex.re_sum]
    apply Finset.sum_eq_zero
    intro b _
    rw [map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left]
    simp [(key b).1]
  -- the Laplacian through the Hessian
  have hhess : ∀ a, A.positiveCovariantDerivative.hessian LC s x₀ (Y a x₀) (Y a x₀) =
      A.positiveCovariantDerivative (fun y => A.positiveCovariantDerivative s y (Y a y)) x₀
          (Y a x₀) - A.positiveCovariantDerivative s x₀ (LC (Y a) x₀ (Y a x₀)) := fun a =>
    A.positiveCovariantDerivative.hessian_apply LC hDs ((hYs a).mdifferentiableAt (by simp))
      (Y a x₀)
  have hL : positiveConnectionLaplacian A g s x₀ =
      -∑ a, (A.positiveCovariantDerivative (fun y => A.positiveCovariantDerivative s y (Y a y)) x₀
          (Y a x₀) - A.positiveCovariantDerivative s x₀ (LC (Y a) x₀ (Y a x₀))) := by
    rw [positiveConnectionLaplacian_eq A g s x₀ (q k x₀)]
    congr 1
    exact Finset.sum_congr rfl fun a _ => hhess a
  rw [hL, inner_neg_left, Complex.neg_re, sum_inner, Complex.re_sum, neg_nonneg]
  apply Finset.sum_nonpos
  intro a _
  rw [inner_sub_left, Complex.sub_re, hzero, sub_zero]
  have h := (key a).2
  have h0 : 0 ≤ ‖A.positiveCovariantDerivative s x₀ (Y a x₀)‖ ^ 2 := sq_nonneg _
  linarith

end Spinor

end IndexTheory.Analysis.MaxPoint
