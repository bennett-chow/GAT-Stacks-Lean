module

public import GenericTypeI.Category.AllHorizon
public import DifferentialGeometry.Geometry.Operator.Laplacian.LocalOrthonormalTrace
public import DifferentialGeometry.Geometry.Curvature.CurvatureRicciContraction
public import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
public import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
public import DifferentialGeometry.Geometry.Metric.Completeness
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Smooth dependence on a regular slab and adjoint injectivity (Section 4)

This file formalizes the adjoint-injectivity step in the proof of `thm:access`
(`paper/generic-type-i.tex`, lines 648--653) and isolates the smooth-dependence input used in
Section 3 (`paper/generic-type-i.tex`, lines 498--516).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Bundle Filter Set
open scoped Bundle _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.SpaceOfMetrics

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The Fischer--Marsden adjoint tensor `B = Hess ψ - (Δψ) g - ψ Ric` of a smooth function
(`paper/generic-type-i.tex`, line 648).  The statement `B = 0` is expanded pointwise. -/
def IsAdjointSolution (g : SmoothRiemannianMetric I M) (ψ : M → ℝ) : Prop :=
  ∀ (x : M) (v w : TangentSpace I x),
    hessFun (I := I) g ψ x v w
      - laplacian (I := I) (leviCivitaConnection (I := I) g) g ψ x * g.inner x v w
      - ψ x * ricciTensor (I := I) g x v w = 0

/-- A scalar second-order linear ODE `u'' = a u` with bounded coefficient has only the zero
solution when `u` and `u'` vanish at the initial time.  This is the pathwise uniqueness used in
the proof of `paper/generic-type-i.tex`, lines 648--653.  We prove it by applying Grönwall's
inequality to the first-order system `(u, u')`. -/
theorem eq_zero_of_second_order
    {u a : ℝ → ℝ} {K : ℝ}
    (hu : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hu' : ContinuousOn (deriv u) (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (deriv u t) t)
    (hsecond : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (deriv u) (a t * u t) t)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, |a t| ≤ K)
    (hu0 : u 0 = 0) (hu'0 : deriv u 0 = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, u t = 0 := by
  let F : ℝ → ℝ × ℝ := fun t => (u t, deriv u t)
  let F' : ℝ → ℝ × ℝ := fun t => (deriv u t, a t * u t)
  let K' : ℝ := max K 1
  have hK' : 0 ≤ K' := le_trans zero_le_one (le_max_right K 1)
  have hFcont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := hu.prodMk hu'
  have hFderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt F (F' t) (Set.Ici t) t := by
    intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
    exact ((hderiv t htIcc).prodMk (hsecond t htIcc)).hasDerivWithinAt
  have hF0 : F 0 = 0 := by
    simp [F, hu0, hu'0]
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖F' t‖ ≤ K' * ‖F t‖ := by
    intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
    have hKabs : |a t| ≤ K' := le_trans (ha t htIcc) (le_max_left K 1)
    have huabs : |u t| ≤ ‖F t‖ := by
      rw [Prod.norm_def]
      exact le_max_left _ _
    have hduabs : |deriv u t| ≤ ‖F t‖ := by
      rw [Prod.norm_def]
      exact le_max_right _ _
    rw [Prod.norm_def]
    simp only [F', Real.norm_eq_abs]
    refine max_le ?_ ?_
    · calc |deriv u t| ≤ ‖F t‖ := hduabs
        _ ≤ K' * ‖F t‖ := le_mul_of_one_le_left (norm_nonneg _) (le_max_right K 1)
    · rw [abs_mul]
      calc |a t| * |u t| ≤ K' * ‖F t‖ :=
            mul_le_mul hKabs huabs (abs_nonneg _) hK'
        _ = K' * ‖F t‖ := rfl
  have hzero : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t = 0 := by
    intro t ht
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hFcont hFderiv hF0
      (fun s hs => by simpa using hbound s hs) t ht
  intro t ht
  have := congrArg Prod.fst (hzero t ht)
  simpa [F] using this

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M]
  [ConnectedSpace M] in
private theorem continuous_ricci_velocity
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    Continuous (fun t : ℝ => ricciTensor (I := I) g (γ t)
      ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)
      ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)) := by
  have hLift : Continuous (fun t : ℝ =>
      (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hVel : Continuous (fun t : ℝ =>
      (TotalSpace.mk' E (γ t)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1) :
        TangentBundle I M)) :=
    (hγ.continuous_tangentMap (by simp)).comp hLift
  have hRicSec : Continuous (fun t : ℝ =>
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (γ t) (ricciTensor (I := I) g (γ t))) :=
    (ricciTensor_contMDiff (I := I) g).continuous.comp hγ.continuous
  have hScalar := Continuous.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := fun x : M => TangentSpace I x)
    (E₂ := fun x : M => TangentSpace I x)
    (E₃ := fun _ : M => ℝ)
    (b := γ) hRicSec hVel hVel
  exact (continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp hScalar

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
private theorem continuous_metric_inner_velocity
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    Continuous (fun t : ℝ => g.inner (γ t)
      ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)
      ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)) := by
  have hLift : Continuous (fun t : ℝ =>
      (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hVel : Continuous (fun t : ℝ =>
      (TotalSpace.mk' E (γ t)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1) :
        TangentBundle I M)) :=
    (hγ.continuous_tangentMap (by simp)).comp hLift
  have hInnerSec : Continuous (fun t : ℝ =>
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (γ t) (g.inner (γ t))) :=
    g.contMDiff.continuous.comp hγ.continuous
  have hScalar := Continuous.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := fun x : M => TangentSpace I x)
    (E₂ := fun x : M => TangentSpace I x)
    (E₃ := fun _ : M => ℝ)
    (b := γ) hInnerSec hVel hVel
  exact (continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp hScalar

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M]
  [ConnectedSpace M] in
/-- Tracing the adjoint equation `B = 0` gives `(1 - n) Δψ = R ψ`
(`paper/generic-type-i.tex`, line 649). -/
theorem adjoint_trace (g : SmoothRiemannianMetric I M) {ψ : M → ℝ}
    (hψ : ContMDiff I (𝓘(ℝ, ℝ)) ∞ ψ)
    (hB : IsAdjointSolution (I := I) g ψ) (x : M) :
    (1 - ((Module.finrank ℝ E : ℕ) : ℝ)) *
        laplacian (I := I) (leviCivitaConnection (I := I) g) g ψ x =
      metricScalarAt (I := I) g x * ψ x := by
  obtain ⟨b, hb⟩ :=
    DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) (M := M) g x
  have hfr : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  let bE : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    b.reindex (finCongr hfr)
  have hbE : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (bE i) (bE j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    change g.inner x ((b.reindex (finCongr hfr)) i) ((b.reindex (finCongr hfr)) j) =
      if i = j then (1 : ℝ) else 0
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    by_cases hij : i = j
    · subst j
      rw [hb]
      simp
    · have hne : (finCongr hfr).symm i ≠ (finCongr hfr).symm j := by
        intro h
        exact hij ((finCongr hfr).symm.injective h)
      rw [hb]
      simp [hij]
  have hsum : (∑ i : Fin (Module.finrank ℝ E),
      (hessFun (I := I) g ψ x (bE i) (bE i)
        - laplacian (I := I) (leviCivitaConnection (I := I) g) g ψ x *
            g.inner x (bE i) (bE i)
        - ψ x * ricciTensor (I := I) g x (bE i) (bE i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    exact hB x (bE i) (bE i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  have htrace := laplacian_eq_sum_hessFun_of_contMDiffOn_orthonormal (I := I) g
    isOpen_univ hψ.contMDiffOn (Set.mem_univ x) (fun i => bE i) hbE
  have hscalar := metricScalarAt_eq_sum_ricciTensor_orthonormal (I := I) g bE hbE
  have hgram : (∑ i : Fin (Module.finrank ℝ E),
      g.inner x (bE i) (bE i)) = ((Module.finrank ℝ E : ℕ) : ℝ) := by
    simp [hbE]
  have hlapSum : (∑ i : Fin (Module.finrank ℝ E),
      laplacian (I := I) (leviCivitaConnection (I := I) g) g ψ x *
        g.inner x (bE i) (bE i)) =
      laplacian (I := I) (leviCivitaConnection (I := I) g) g ψ x *
        ((Module.finrank ℝ E : ℕ) : ℝ) := by
    rw [← Finset.mul_sum, hgram]
  have hricSum : (∑ i : Fin (Module.finrank ℝ E),
      ψ x * ricciTensor (I := I) g x (bE i) (bE i)) =
      ψ x * metricScalarAt (I := I) g x := by
    rw [← Finset.mul_sum, ← hscalar]
  rw [← htrace, hlapSum, hricSum] at hsum
  have hmain : (1 - ((Module.finrank ℝ E : ℕ) : ℝ)) *
      laplacian (I := I) (leviCivitaConnection (I := I) g) g ψ x =
      metricScalarAt (I := I) g x * ψ x := by
    linarith
  exact hmain

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M]
  [ConnectedSpace M] in
/-- Substituting the traced equation into the adjoint equation gives
`Hess ψ = ψ (Ric - R/(n-1) g)` (`paper/generic-type-i.tex`, line 649). -/
theorem adjoint_hessian (g : SmoothRiemannianMetric I M) {ψ : M → ℝ}
    (hψ : ContMDiff I (𝓘(ℝ, ℝ)) ∞ ψ)
    (hB : IsAdjointSolution (I := I) g ψ) (hn : 2 ≤ Module.finrank ℝ E)
    (x : M) (v w : TangentSpace I x) :
    hessFun (I := I) g ψ x v w =
      ψ x * (ricciTensor (I := I) g x v w -
        metricScalarAt (I := I) g x / (((Module.finrank ℝ E : ℕ) : ℝ) - 1) *
          g.inner x v w) := by
  have hnR : (0 : ℝ) < ((Module.finrank ℝ E : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((Module.finrank ℝ E : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  have hnne : (((Module.finrank ℝ E : ℕ) : ℝ) - 1) ≠ 0 := ne_of_gt hnR
  have ht := adjoint_trace (I := I) g hψ hB x
  have hlap : laplacian (I := I) (leviCivitaConnection (I := I) g) g ψ x =
      - (metricScalarAt (I := I) g x * ψ x) /
        (((Module.finrank ℝ E : ℕ) : ℝ) - 1) := by
    field_simp [hnne] at ht ⊢
    linarith
  have h := hB x v w
  rw [hlap] at h
  field_simp [hnne] at h ⊢
  linarith

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M]
  [ConnectedSpace M] in
/-- Pathwise uniqueness for the adjoint equation: a smooth solution of `B = 0` which vanishes
to first order at the initial point of a geodesic vanishes on the whole geodesic segment.
This is the ODE argument in `paper/generic-type-i.tex`, lines 648--653. -/
theorem adjoint_eq_zero_along_geodesic
    (g : SmoothRiemannianMetric I M) {ψ : M → ℝ}
    (hψ : ContMDiff I (𝓘(ℝ, ℝ)) ∞ ψ)
    (hB : IsAdjointSolution (I := I) g ψ) (hn : 2 ≤ Module.finrank ℝ E)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hgeo : DifferentialGeometry.Geometry.Riemannian.Geodesic.IsGeodesic (I := I) g γ)
    (hψ0 : ψ (γ 0) = 0) (hd0 : deriv (ψ ∘ γ) 0 = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ (γ t) = 0 := by
  let u : ℝ → ℝ := fun t => ψ (γ t)
  let a : ℝ → ℝ := fun t =>
    ricciTensor (I := I) g (γ t)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1) -
      metricScalarAt (I := I) g (γ t) /
          (((Module.finrank ℝ E : ℕ) : ℝ) - 1) *
        g.inner (γ t)
          ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)
          ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)
  have hscalar : Continuous (fun t : ℝ => metricScalarAt (I := I) g (γ t)) :=
    (metricScalar_smooth (I := I) g).continuous.comp hγ.continuous
  have ha : Continuous a := by
    dsimp [a]
    exact (continuous_ricci_velocity g hγ).sub
      ((hscalar.div_const (((Module.finrank ℝ E : ℕ) : ℝ) - 1)).mul
        (continuous_metric_inner_velocity g hγ))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha.continuousOn
  have haC : ∀ t ∈ Set.Icc (0 : ℝ) 1, |a t| ≤ C := by
    intro t ht
    simpa [Real.norm_eq_abs] using hC t ht
  have huC : ContDiff ℝ ∞ u := by
    dsimp [u]
    exact (hψ.comp hγ).contDiff
  have hC2 : ContDiff ℝ 2 u := huC.of_le (by norm_num)
  have hu : ContinuousOn u (Set.Icc (0 : ℝ) 1) := huC.continuous.continuousOn
  have hu' : ContinuousOn (deriv u) (Set.Icc (0 : ℝ) 1) :=
    (huC.continuous_deriv (by simp)).continuousOn
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (deriv u t) t := by
    intro t _
    exact (huC.differentiable (by simp)).differentiableAt.hasDerivAt
  have hsecond : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (deriv u) (a t * u t) t := by
    intro t _
    have hbase : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
      hC2.differentiable_deriv_two.differentiableAt.hasDerivAt
    have hfun : deriv (deriv u) t = a t * u t := by
      have hiter : deriv (deriv u) t = (deriv^[2] u) t := by
        rw [← iteratedDeriv_eq_iterate (n := 2)]
        simp [iteratedDeriv_succ]
      have hgeo2 : (deriv^[2] u) t =
          hessFun (I := I) g ψ (γ t)
            ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)
            ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1) := by
        simpa [u, Function.comp_def] using deriv2_comp_geo (I := I) g hψ hγ hgeo t
      have hhess := adjoint_hessian (I := I) g hψ hB hn (γ t)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)
      rw [hiter, hgeo2, hhess]
      simp [a, u, mul_comm]
    exact hbase.congr_deriv hfun
  have hzero := eq_zero_of_second_order (u := u) (a := a) (K := C) hu hu' hderiv hsecond haC
    (by simpa [u] using hψ0) (by simpa [u, Function.comp_def] using hd0)
  intro t ht
  simpa [u] using hzero t ht

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Unique continuation for the Fischer--Marsden adjoint equation
(`paper/generic-type-i.tex`, lines 648--653): a smooth solution which vanishes on a nonempty
open set is identically zero on a closed connected manifold.  The proof joins a point of the
open set to an arbitrary point by a minimizing geodesic and applies pathwise ODE uniqueness. -/
theorem scalar_adjoint_eq_zero_of_open_vanish
    (g : SmoothRiemannianMetric I M) {ψ : M → ℝ}
    (hψ : ContMDiff I (𝓘(ℝ, ℝ)) ∞ ψ)
    (hB : IsAdjointSolution (I := I) g ψ) (hn : 2 ≤ Module.finrank ℝ E)
    {U : Set M} (hU : IsOpen U) (hUne : U.Nonempty)
    (hzeroU : ∀ x ∈ U, ψ x = 0) :
    ∀ x : M, ψ x = 0 := by
  obtain ⟨x₀, hx₀⟩ := hUne
  intro y
  by_cases hy : y = x₀
  · subst hy
    exact hzeroU y hx₀
  · let eMetric : EMetricSpace M := DifferentialGeometry.inducedEMetricSpace (I := I) g
    let rBundle : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    let data := DifferentialGeometry.inducedMetricSpace_riemannian (I := I) (M := M) g
    let rMan : IsRiemannianManifold I M := data.1
    let hEnorm : DifferentialGeometry.Geometry.Riemannian.IsMetricNorm (I := I) g := data.2.1
    let hCont : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := data.2.2
    let hComp : CompleteSpace M :=
      @completeSpace_of_isComplete_univ M eMetric.toUniformSpace
        (@IsCompact.isComplete M eMetric.toUniformSpace Set.univ isCompact_univ)
    obtain ⟨γ, L, hL, hγ0, hγL, hγ, hgeo, _hunit, _hmin, _hdist⟩ :=
      @exists_smooth_unit_speed_minimizing_geodesic_between_points_of_ne
        E _ _ _ _ H _ I _ M _ _ _ _ _ _ rBundle _ eMetric.toPseudoEMetricSpace
          rMan hComp hCont g hEnorm x₀ y (fun h => hy h.symm)
    let η : ℝ → M := fun t => γ (L * t)
    have hη0 : η 0 = x₀ := by simp [η, hγ0]
    have hη1 : η 1 = y := by simpa [η] using hγL
    have hηC : ContMDiff 𝓘(ℝ, ℝ) I ∞ η := by
      dsimp [η]
      exact hγ.comp ((contDiff_const.mul contDiff_id).contMDiff)
    have hgeoOn : DifferentialGeometry.Geometry.Riemannian.Geodesic.IsGeodesicOn
        (I := I) g γ Set.univ := hgeo.isGeodesicOn Set.univ
    have hcomp := DifferentialGeometry.Geometry.Riemannian.Geodesic.isGeodesicOn_comp_affine
      (I := I) (g := g) (γ := γ) (s := Set.univ) (c := L) (d := 0) hgeoOn
    have hηgeo : DifferentialGeometry.Geometry.Riemannian.Geodesic.IsGeodesic
        (I := I) g η := by
      intro t
      simpa [η] using hcomp t (Set.mem_univ _)
    have hψ0 : ψ (η 0) = 0 := by simpa [hη0] using hzeroU x₀ hx₀
    have hx0η : η 0 ∈ U := by simpa [hη0] using hx₀
    have hUpre : η ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hηC.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hx0η)
    have hev : (fun t : ℝ => ψ (η t)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
      filter_upwards [hUpre] with t ht
      exact hzeroU (η t) ht
    have hd0 : deriv (fun t : ℝ => ψ (η t)) 0 = 0 := by
      have hderiv := hev.deriv_eq
      simpa using hderiv
    have hzero := adjoint_eq_zero_along_geodesic (I := I) g hψ hB hn hηC hηgeo hψ0 hd0
    have h1 := hzero 1 (by norm_num)
    simpa [hη1] using h1

/-- Linearly independent adjoint test functions cannot have a nontrivial adjoint solution whose
support misses an open set (`paper/generic-type-i.tex`, lines 648--653). -/
theorem linearIndependent_adjoint_nonzero
    (g : SmoothRiemannianMetric I M) (hn : 2 ≤ Module.finrank ℝ E)
    {m : ℕ} (ψ : Fin m → C^∞⟮I, M; ℝ⟯)
    (hψ : LinearIndependent ℝ (fun i => (ψ i : M → ℝ)))
    (hinterior : (interior (⋃ i : Fin m, tsupport (ψ i))ᶜ).Nonempty)
    {c : Fin m → ℝ}
    (hB : IsAdjointSolution (I := I) g (fun x => ∑ i, c i * ψ i x))
    (hc : c ≠ 0) : False := by
  let U : Set M := interior (⋃ i : Fin m, tsupport (ψ i))ᶜ
  have hUopen : IsOpen U := isOpen_interior
  have hψcomb : ContMDiff I (𝓘(ℝ, ℝ)) ∞ (fun x => ∑ i : Fin m, c i * ψ i x) := by
    refine ContMDiff.sum (t := Finset.univ) (f := fun i x => c i * ψ i x) ?_
    intro i _
    have h := (contMDiff_const (c := c i)).mul (ψ i).contMDiff
    change ContMDiff I (𝓘(ℝ, ℝ)) ∞ (fun x => c i * ψ i x) at h
    exact h
  have hvanish : ∀ x ∈ U, (∑ i : Fin m, c i * ψ i x) = 0 := by
    intro x hx
    have hxcomp : x ∉ ⋃ i : Fin m, tsupport (ψ i) := by
      have hx' := interior_subset hx
      simpa using hx'
    have hterm : ∀ i : Fin m, ψ i x = 0 := by
      intro i
      by_contra hne
      exact hxcomp (Set.mem_iUnion.mpr
        ⟨i, subset_tsupport (ψ i) (Function.mem_support.mpr hne)⟩)
    simp [hterm]
  have hzero := scalar_adjoint_eq_zero_of_open_vanish (I := I) g hψcomb hB hn
    hUopen hinterior hvanish
  have hrel : (∑ i : Fin m, c i • (ψ i : M → ℝ)) = 0 := by
    funext x
    have hx := hzero x
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx
  have hczero : c = 0 := by
    funext i
    exact (Fintype.linearIndependent_iff.mp hψ) c hrel i
  exact hc hczero

section SmoothDependenceRegularSlab

open scoped ENNReal
open DifferentialGeometry.RicciFlow

variable {N : Type u} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ N]
  [CompactSpace N] [T2Space N]

/-- The local, fixed-slab continuous-dependence input missing from `DGprod` for the
Ricci--DeTurck equation: on a sufficiently small `C^∞` neighbourhood of a metric `g₀`, the
maximal-flow metrics exist up to a fixed regular time `v`, and both the joint curvature maximum
and its time slices depend continuously on the initial metric.  The joint-continuity field is the
parabolic estimate proved from the implicit function theorem in the manuscript; the slice field
is retained separately because the published `DGprod` API has no theorem identifying
`curvatureMax` as a continuous functional of the metric. -/
def LocalContinuousDependenceHypothesis : Prop :=
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 N :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := N)
      (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  ∀ (g₀ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N) (v : ℝ), 0 ≤ v →
    ENNReal.ofReal v < maximalTime g₀.toMetric →
    ∃ W : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N), IsOpen W ∧ g₀ ∈ W ∧
      (∀ g ∈ W, ENNReal.ofReal v < maximalTime g.toMetric) ∧
      ContinuousOn (fun p : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N × ℝ =>
        curvatureMax p.1.toMetric p.2) (W ×ˢ Set.Icc 0 v) ∧
      ∀ u ∈ Set.Icc 0 v,
        ContinuousAt (fun g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N =>
          curvatureMax g.toMetric u) g₀

omit [CompactSpace N] in
/-- Bootstrapping the local fixed-slab continuous-dependence input to the full
`SmoothDependenceRegularSlab` property of Section 3. -/
theorem smoothDependenceRegularSlab_of_local
    (h : LocalContinuousDependenceHypothesis (N := N)) :
    SmoothDependenceRegularSlab N := by
  unfold SmoothDependenceRegularSlab
  intro g₀ v hv hT
  obtain ⟨W, hW, hg, hreg, _hcont, hpoint⟩ := h g₀ v hv hT
  refine ⟨W, hW, hg, hreg, ?_⟩
  intro u hu0 huv
  exact hpoint u ⟨hu0, huv⟩

omit [CompactSpace N] in
/-- Continuity of `g ↦ curvatureMax g u` along a continuously varying family of initial metrics
on a regular slab, obtained from the isolated local continuous-dependence hypothesis.  This is
the curvature-maximum consequence of `C^2` continuous dependence used in Section 3; the missing
`DGprod` input is exactly `LocalContinuousDependenceHypothesis`. -/
theorem curvatureMax_continuous_of_metric_continuous
    (h : LocalContinuousDependenceHypothesis (N := N))
    (u : ℝ) (hu0 : 0 ≤ u)
    {X : Type*} [TopologicalSpace X]
    (F : X → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N)
    (hF : Continuous F)
    (hreg : ∀ x, ENNReal.ofReal u < maximalTime (F x).toMetric) :
    Continuous fun x => curvatureMax (F x).toMetric u := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨_W, _hW, _hg, _hreg, _hcont, hpoint⟩ := h (F x) u hu0 (hreg x)
  exact (hpoint u ⟨hu0, le_rfl⟩).comp hF.continuousAt

end SmoothDependenceRegularSlab

end GenericTypeI
