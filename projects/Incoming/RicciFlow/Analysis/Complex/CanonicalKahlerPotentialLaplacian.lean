/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import RicciFlow.Analysis.Complex.ComplexMixedTraceVolume
import DifferentialGeometry.Tensor.Alternating.BundleCompSmooth
import DifferentialGeometry.Tensor.Exterior.ZeroForm
import DifferentialGeometry.Geometry.Connection.ExteriorDerivative
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian

/-!
# Canonical dᶜ and the physical Kähler Laplacian

The native real one-form uses the normalization `dᶜ φ = -dφ ∘ J / 2` on the
original complex manifold. All real structures are the canonical restrictions
of its original complex atlas.
-/

noncomputable section

open Bundle Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators

namespace ComplexManifold

universe uE uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The real manifold structure is induced by the original complex atlas. -/
local instance : IsManifold 𝓘(ℝ, E) ∞ M := realIsManifold

attribute [local instance] seminormedAddCommGroupTangentSpace
  normedAddCommGroupTangentSpace normedSpaceTangentSpace

set_option backward.isDefEq.respectTransparency false in
/-- The canonical smooth real one-form `-dφ ∘ J / 2`, with no choice of metric. -/
def canonicalDC (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : DifferentialForm 𝓘(ℝ, E) M 1 := by
  let α := DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction φ φ.contMDiff)
  letI : FiberBundle E (TangentSpace 𝓘(ℝ, E) : M → Type uE) := inferInstance
  refine (- (1 / 2) : ℝ) • ⟨fun x => (α x).compContinuousLinearMap
    (canonicalRealTangentJ x), ?_⟩
  exact α.contMDiff_toFun.alternating_bundle_comp
    (canonicalRealTangentJ (E := E) (M := M)).contMDiff_toFun

/-- Evaluation of the actual canonical one-form on a tangent vector. -/
theorem canonicalDC_apply (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    canonicalDC φ x ![v] = -(mvfderiv 𝓘(ℝ, E) φ x (canonicalRealTangentJ x v)) / 2 := by
  change (- (1 / 2) : ℝ) *
    (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction φ φ.contMDiff) x)
      ((canonicalRealTangentJ x) ∘ ![v]) = _
  have hv : (canonicalRealTangentJ x) ∘ ![v] =
      (fun _ : Fin 1 => canonicalRealTangentJ x v) := by
    funext i
    fin_cases i
    rfl
  have hd := DifferentialForm.exteriorDerivative_ofFunction_apply φ φ.contMDiff x
    (canonicalRealTangentJ x v)
  change (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction φ φ.contMDiff) x)
    (fun _ : Fin 1 => canonicalRealTangentJ x v) = _ at hd
  rw [hv, hd]
  ring

/-- The normalization determines the whole smooth native one-form uniquely. -/
theorem canonicalDC_unique (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (β : DifferentialForm 𝓘(ℝ, E) M 1)
    (hβ : ∀ x v, β x ![v] = -(mvfderiv 𝓘(ℝ, E) φ x (canonicalRealTangentJ x v)) / 2) :
    β = canonicalDC φ := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  rw [hv, hβ, canonicalDC_apply]

/-- The underlying native cotangent field of the canonical one-form. -/
def canonicalDCCovector (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
  (- (1 / 2) : ℝ) • (mvfderiv 𝓘(ℝ, E) φ x).comp (canonicalRealTangentJ x)

/-- Pointwise evaluation of the native cotangent field. -/
theorem canonicalDCCovector_apply (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    canonicalDCCovector φ x v = -(mvfderiv 𝓘(ℝ, E) φ x
      (canonicalRealTangentJ x v)) / 2 := by
  change (- (1 / 2) : ℝ) *
    mvfderiv 𝓘(ℝ, E) φ x (canonicalRealTangentJ x v) = _
  ring

variable [FiniteDimensional ℂ E]

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness of the actual cotangent field in the native bundle topology. -/
theorem canonicalDCCovector_contMDiff (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ) x (canonicalDCCovector φ x)) := by
  have hd := cotangentCov_mvfderiv_smooth φ.contMDiff
  have hc := hd.clm_bundle_comp
    (canonicalRealTangentJ (E := E) (M := M)).contMDiff_toFun
  exact hc.const_smul_section

/-- The covector and alternating-form constructors give the same native one-form. -/
theorem ofCotangent_canonicalDCCovector (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    DifferentialForm.ofCotangent (canonicalDCCovector φ)
      (canonicalDCCovector_contMDiff φ) = canonicalDC φ := by
  apply canonicalDC_unique
  intro x v
  exact canonicalDCCovector_apply φ x v

variable [T2Space M]

/-- Parallelism of canonical J gives the covariant derivative of the actual dᶜ field. -/
theorem covariant_canonicalDCCovector (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : DifferentialGeometry.ComplexDifferential.CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (canonicalFundamentalForm g) = 0)
    (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (cotangentCov (LeviCivita g)).toFun (canonicalDCCovector φ) x u v =
      -(hessFun g φ x u (canonicalRealTangentJ x v)) / 2 := by
  let Y := Geometry.Curvature.smoothExtensionTangent (I := 𝓘(ℝ, E)) x v
  have hY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    Geometry.Curvature.smoothExtensionTangent_contMDiff (I := 𝓘(ℝ, E)) x v
  have hYx : Y x = v := Geometry.Curvature.smoothExtensionTangent_eq x v
  have hJY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, canonicalRealTangentJ y (Y y)⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    fun y => ComplexDifferential.CanonicalKahler.canonicalJ_apply_contMDiffAt Y y (hY y)
  have hd := cotangentCov_mvfderiv_smooth φ.contMDiff
  have hθ := canonicalDCCovector_contMDiff φ
  have hp := cotangentCov_dualPairing (LeviCivita g)
    ((hθ x).mdifferentiableAt (by simp))
    ((hY x).mdifferentiableAt (by simp)) u
  have hq := cotangentCov_dualPairing (LeviCivita g)
    ((hd x).mdifferentiableAt (by simp))
    ((hJY x).mdifferentiableAt (by simp)) u
  have hpair := cotangentCov_pairing_contMDiff hd hJY
  have heq : (fun y => canonicalDCCovector φ y (Y y)) =
      fun y => (- (1 / 2) : ℝ) *
        mvfderiv 𝓘(ℝ, E) φ y (canonicalRealTangentJ y (Y y)) := rfl
  rw [heq, DifferentialGeometry.mvfderiv_const_mul 𝓘(ℝ, E) (- (1 / 2))
    ((hpair x).mdifferentiableAt (by simp))] at hp
  rw [DifferentialGeometry.ComplexDifferential.CanonicalKahler.localParallel_of_closed
    g hg hc Y x (hY x) u] at hq
  rw [hYx] at hp hq
  rw [canonicalDCCovector_apply] at hp
  rw [hessFun_eq_abstract g φ.contMDiff]
  change (- (1 / 2) : ℝ) *
    (mvfderiv 𝓘(ℝ, E) (fun y : M => mvfderiv 𝓘(ℝ, E) φ y
      (canonicalRealTangentJ y (Y y))) x u) =
      (cotangentCov (LeviCivita g)).toFun (canonicalDCCovector φ) x u v +
      -(mvfderiv 𝓘(ℝ, E) φ x (canonicalRealTangentJ x (LeviCivita g Y x u))) / 2 at hp
  change _ = (cotangentCov (LeviCivita g)).toFun (mvfderiv 𝓘(ℝ, E) φ) x u
      (canonicalRealTangentJ x v) + _ at hq
  change (cotangentCov (LeviCivita g)).toFun (canonicalDCCovector φ) x u v =
    -((cotangentCov (LeviCivita g)).toFun (mvfderiv 𝓘(ℝ, E) φ) x u
      (canonicalRealTangentJ x v)) / 2
  rw [hq] at hp
  linarith only [hp]

/-- The unnormalized exterior derivative has the expected coefficient-one Hessian formula. -/
theorem exteriorDerivative_canonicalDC (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : DifferentialGeometry.ComplexDifferential.CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (canonicalFundamentalForm g) = 0)
    (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    DifferentialForm.exteriorDerivative (canonicalDC φ) x ![u, v] =
      (hessFun g φ x v (canonicalRealTangentJ x u) -
        hessFun g φ x u (canonicalRealTangentJ x v)) / 2 := by
  rw [← ofCotangent_canonicalDCCovector φ,
    DifferentialForm.exteriorDerivative_ofCotangent_apply (LeviCivita g),
    covariant_canonicalDCCovector g hg hc, covariant_canonicalDCCovector g hg hc,
    LeviCivita_torsion_eq_zero]
  change -_ / 2 - (-_ / 2) + canonicalDCCovector φ x 0 = _
  rw [map_zero]
  ring

/-- The produced exterior form is invariant under the same canonical complex structure. -/
theorem exteriorDerivative_canonicalDC_real11
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : DifferentialGeometry.ComplexDifferential.CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (canonicalFundamentalForm g) = 0)
    (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    DifferentialForm.exteriorDerivative (canonicalDC φ) x
      ![canonicalRealTangentJ x u, canonicalRealTangentJ x v] =
      DifferentialForm.exteriorDerivative (canonicalDC φ) x ![u, v] := by
  rw [exteriorDerivative_canonicalDC g hg hc, exteriorDerivative_canonicalDC g hg hc,
    canonicalRealTangentJ_sq, canonicalRealTangentJ_sq, map_neg, map_neg]
  rw [hessFun_symm_of_boundaryless g φ.contMDiff x (canonicalRealTangentJ x v) u,
    hessFun_symm_of_boundaryless g φ.contMDiff x (canonicalRealTangentJ x u) v]
  ring

/-- Twisting the actual exterior derivative gives the J-average of the physical Hessian. -/
theorem exteriorDerivative_canonicalDC_twisted
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : DifferentialGeometry.ComplexDifferential.CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (canonicalFundamentalForm g) = 0)
    (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    DifferentialForm.exteriorDerivative (canonicalDC φ) x ![u, canonicalRealTangentJ x v] =
      (hessFun g φ x u v +
        hessFun g φ x (canonicalRealTangentJ x u) (canonicalRealTangentJ x v)) / 2 := by
  rw [exteriorDerivative_canonicalDC g hg hc, canonicalRealTangentJ_sq, map_neg,
    hessFun_symm_of_boundaryless g φ.contMDiff x (canonicalRealTangentJ x v)
      (canonicalRealTangentJ x u)]
  ring

omit [T2Space M] [FiniteDimensional ℂ E] in
private theorem trace_eq_orthonormal_sum (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (x : M) {n : ℕ} (B : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0)
    (A : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x) A = ∑ i, g.inner x (A (B i)) (B i) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ B]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hh : g.inner x (B i) (A (B i)) = B.repr (A (B i)) i := by
    calc
      g.inner x (B i) (A (B i)) =
          g.inner x (B i) (∑ j, B.repr (A (B i)) j • B j) :=
        congrArg (g.inner x (B i)) (B.sum_repr (A (B i))).symm
      _ = _ := by
        simp only [map_sum, map_smul, smul_eq_mul, hB]
        simp
  exact hh.symm.trans (g.symm x _ _)

/-- The actual Levi-Civita Laplacian is twice the complex trace of ddᶜ. -/
theorem covariantLaplacian_canonicalDC (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : DifferentialGeometry.ComplexDifferential.CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (canonicalFundamentalForm g) = 0)
    (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    laplacian (LeviCivita g) g φ x = 2 * ComplexDifferential.MixedTrace.complexTrace g
      (DifferentialForm.exteriorDerivative (canonicalDC φ)) x := by
  classical
  let B := smoothOrthoFrameBasis g x
  have hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa only [B, smoothOrthoFrameBasis_apply, ComplexDifferential.CurvedMapEnergy.frame]
      using ComplexDifferential.CurvedMapEnergy.frame_orthonormal g x i j
  let J : TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    { (canonicalRealTangentJ x).toLinearMap with
      invFun := fun v => -canonicalRealTangentJ x v
      left_inv := fun v => by
        change -canonicalRealTangentJ x (canonicalRealTangentJ x v) = v
        rw [canonicalRealTangentJ_sq, neg_neg]
      right_inv := fun v => by
        change canonicalRealTangentJ x (-canonicalRealTangentJ x v) = v
        rw [map_neg, canonicalRealTangentJ_sq, neg_neg] }
  let C := B.map J
  have hC : ∀ i j, g.inner x (C i) (C j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    exact (hg x (B i) (B j)).trans (hB i j)
  have hL := laplacian_eq_sum_hessFun g φ φ.contMDiff x B hB
  have hJ := laplacian_eq_sum_hessFun g φ φ.contMDiff x C hC
  have ht := trace_eq_orthonormal_sum g x B hB
    (ComplexDifferential.MixedTrace.raisedEndomorphism g
      (DifferentialForm.exteriorDerivative (canonicalDC φ)) x)
  simp_rw [ComplexDifferential.MixedTrace.inner_raisedEndomorphism,
    exteriorDerivative_canonicalDC_twisted g hg hc] at ht
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← hL] at ht
  change _ = (laplacian (LeviCivita g) g φ x + ∑ i, hessFun g φ x (C i) (C i)) / 2 at ht
  rw [← hJ] at ht
  unfold ComplexDifferential.MixedTrace.complexTrace ComplexDifferential.MixedTrace.realTrace
  rw [ht]
  ring

omit [T2Space M] in
/-- The fundamental form has trace equal to complex dimension, also in dimension zero. -/
theorem complexTrace_canonicalFundamentalForm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : DifferentialGeometry.ComplexDifferential.CanonicalKahler.Hermitian g) (x : M) :
    ComplexDifferential.MixedTrace.complexTrace g (canonicalFundamentalForm g) x =
      (Module.finrank ℂ E : ℝ) := by
  have hw : ComplexDifferential.MixedTrace.raisedEndomorphism g (canonicalFundamentalForm g) x =
      LinearMap.id := by
    ext v
    apply (metricFlatMap g x).injective
    ext z
    rw [metricFlatMap_apply, ComplexDifferential.MixedTrace.inner_raisedEndomorphism,
      canonicalFundamentalForm_apply g hg, hg]
    rfl
  unfold ComplexDifferential.MixedTrace.complexTrace ComplexDifferential.MixedTrace.realTrace
  rw [hw, LinearMap.trace_id]
  have hd : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * Module.finrank ℂ E := by
    change Module.finrank ℝ E = _
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
  rw [hd]
  push_cast
  ring

omit [T2Space M] in
/-- The native metric trace is additive in actual smooth two-forms. -/
theorem complexTrace_add (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (α β : DifferentialForm 𝓘(ℝ, E) M 2) (x : M) :
    ComplexDifferential.MixedTrace.complexTrace g (α + β) x =
      ComplexDifferential.MixedTrace.complexTrace g α x +
      ComplexDifferential.MixedTrace.complexTrace g β x := by
  have ha : ComplexDifferential.MixedTrace.raisedEndomorphism g (α + β) x =
      ComplexDifferential.MixedTrace.raisedEndomorphism g α x +
      ComplexDifferential.MixedTrace.raisedEndomorphism g β x := by
    ext v
    apply (metricFlatMap g x).injective
    ext z
    simp only [metricFlatMap_apply, LinearMap.add_apply, map_add,
      ComplexDifferential.MixedTrace.inner_raisedEndomorphism]
    rfl
  unfold ComplexDifferential.MixedTrace.complexTrace ComplexDifferential.MixedTrace.realTrace
  rw [ha, map_add]
  ring

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- The canonical normalization sends the zero smooth function to the zero native form. -/
theorem canonicalDC_zero : canonicalDC (0 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) = 0 := by
  symm
  apply canonicalDC_unique
  intro x v
  change 0 = -(mvfderiv 𝓘(ℝ, E) (fun _ : M => (0 : ℝ)) x
    (canonicalRealTangentJ x v)) / 2
  rw [mvfderiv_const, zero_apply]
  norm_num

omit [T2Space M] in
/-- The actual metric trace of a zero two-form is zero. -/
theorem complexTrace_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) :
    ComplexDifferential.MixedTrace.complexTrace g (0 : DifferentialForm 𝓘(ℝ, E) M 2) x = 0 := by
  have h := complexTrace_add g (0 : DifferentialForm 𝓘(ℝ, E) M 2) 0 x
  rw [zero_add] at h
  linarith only [h]

/-- The physical divergence-gradient Laplacian, with the original smooth metric and function. -/
theorem laplacian_canonicalDC (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : DifferentialGeometry.ComplexDifferential.CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (canonicalFundamentalForm g) = 0)
    (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    ΔG g φ x = 2 * ComplexDifferential.MixedTrace.complexTrace g
      (DifferentialForm.exteriorDerivative (canonicalDC φ)) x := by
  have he : (⟨(φ : M → ℝ), φ.contMDiff⟩ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) = φ := by
    ext y
    rfl
  have h := laplacian_levi_eq g φ.contMDiff x
  rw [he] at h
  exact h.symm.trans (covariantLaplacian_canonicalDC g hg hc φ x)

/-- The actual potential decomposition yields the physical scalar trace identity. -/
theorem laplacian_of_canonical_potential (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : DifferentialGeometry.ComplexDifferential.CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (canonicalFundamentalForm g) = 0)
    (α : DifferentialForm 𝓘(ℝ, E) M 2) (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hpot : canonicalFundamentalForm g = α + DifferentialForm.exteriorDerivative (canonicalDC φ))
    (x : M) : ΔG g φ x = 2 * (Module.finrank ℂ E : ℝ) -
      2 * ComplexDifferential.MixedTrace.complexTrace g α x := by
  have ht := congrArg (fun a => ComplexDifferential.MixedTrace.complexTrace g a x) hpot
  rw [complexTrace_canonicalFundamentalForm g hg, complexTrace_add] at ht
  have hd := laplacian_canonicalDC g hg hc φ x
  linarith only [ht, hd]

end ComplexManifold

namespace DifferentialGeometry.ComplexDifferential.CanonicalKahlerPotential
universe uE uM
section Geometry
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
/-- The real manifold structure is derived from the original complex atlas. -/
local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The original Hermitian condition and closed native fundamental form; parallelism is derived. -/
def IsKahler (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  (∀ x v w, g.inner x (ComplexManifold.canonicalRealTangentJ x v)
    (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w) ∧
  DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0

/-- The real native two-form is invariant under the same canonical complex structure. -/
def IsReal11 (α : DifferentialForm 𝓘(ℝ, E) M 2) : Prop :=
  ∀ x v w, α x ![ComplexManifold.canonicalRealTangentJ x v,
    ComplexManifold.canonicalRealTangentJ x w] = α x ![v,w]

/-- The actual one-form normalization is minus one half of the differential composed with J. -/
def IsDC (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (β : DifferentialForm 𝓘(ℝ, E) M 1) : Prop :=
  ∀ x v, β x ![v] = -(mvfderiv 𝓘(ℝ, E) φ x
    (ComplexManifold.canonicalRealTangentJ x v)) / 2

/-- The native smooth potential decomposition; no differential or trace conclusion is an input. -/
def Potential (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (α : DifferentialForm 𝓘(ℝ, E) M 2) (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : Prop :=
  ∃ β : DifferentialForm 𝓘(ℝ, E) M 1, IsDC φ β ∧
    ComplexManifold.canonicalFundamentalForm g = α + DifferentialForm.exteriorDerivative β

/-- The entire frozen three-clause differential producer, including complex dimension zero. -/
def DifferentialContract : Prop :=
  (∀ φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∃! β : DifferentialForm 𝓘(ℝ, E) M 1, IsDC φ β) ∧
  (∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (β : DifferentialForm 𝓘(ℝ, E) M 1), IsKahler g → IsDC φ β →
    IsReal11 (DifferentialForm.exteriorDerivative β) ∧
    ∀ x, ΔG g φ x = 2 * MixedTrace.complexTrace g (DifferentialForm.exteriorDerivative β) x) ∧
  (∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : DifferentialForm 𝓘(ℝ, E) M 2)
    (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯), IsKahler g → IsReal11 α → Potential g α φ →
    ∀ x, ΔG g φ x = 2*(Module.finrank ℂ E : ℝ)-2*MixedTrace.complexTrace g α x)

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- Existence and uniqueness of the literal original dᶜ normalization. -/
theorem exists_unique_dc (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ∃! β : DifferentialForm 𝓘(ℝ, E) M 1, IsDC φ β := by
  exact ⟨ComplexManifold.canonicalDC φ, ComplexManifold.canonicalDC_apply φ,
    fun β hβ => ComplexManifold.canonicalDC_unique φ β hβ⟩

/-- Every normalized one-form has the produced real (1,1) exterior form
and physical trace. -/
theorem dc_exterior_and_laplacian (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (β : DifferentialForm 𝓘(ℝ, E) M 1)
    (hg : IsKahler g) (hβ : IsDC φ β) :
    IsReal11 (DifferentialForm.exteriorDerivative β) ∧
      ∀ x, ΔG g φ x = 2 * MixedTrace.complexTrace g (DifferentialForm.exteriorDerivative β) x := by
  rw [ComplexManifold.canonicalDC_unique φ β hβ]
  exact ⟨ComplexManifold.exteriorDerivative_canonicalDC_real11 g hg.1 hg.2 φ,
    ComplexManifold.laplacian_canonicalDC g hg.1 hg.2 φ⟩

/-- The original potential gives the actual metric-dimension and background-trace formula. -/
theorem potential_laplacian (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (α : DifferentialForm 𝓘(ℝ, E) M 2) (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hg : IsKahler g) (hp : Potential g α φ) (x : M) :
    ΔG g φ x = 2 * (Module.finrank ℂ E : ℝ) - 2 * MixedTrace.complexTrace g α x := by
  obtain ⟨β, hβ, heq⟩ := hp
  rw [ComplexManifold.canonicalDC_unique φ β hβ] at heq
  exact ComplexManifold.laplacian_of_canonical_potential g hg.1 hg.2 α φ heq x

/-- All three clauses of the original differential contract are proved on the original manifold. -/
theorem differentialContract : DifferentialContract (E := E) (M := M) := by
  refine ⟨exists_unique_dc, dc_exterior_and_laplacian, ?_⟩
  intro g α φ hg _hα hp
  exact potential_laplacian g α φ hg hp

end Geometry

/-- Original complex model, topology, complex atlas and manifold universes;
no compactness, measure, sigma-compactness or positive-dimension assumption. -/
def GeometricFamily : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M],
    DifferentialContract (E := E) (M := M)

/-- The complete context-quantified geometric family, with no dimension or global restrictions. -/
theorem geometricFamily : GeometricFamily.{uE,uM} := by
  intro E _ _ _ M _ _ _ _
  exact differentialContract

end DifferentialGeometry.ComplexDifferential.CanonicalKahlerPotential

namespace DifferentialGeometry.ComplexDifferential.CanonicalKahlerPotential

open CanonicalKahler
open private plane_real_inner from RicciFlow.Analysis.Complex.CurvedHolomorphicMapEnergy

/-- The actual Euclidean complex plane is Kähler with its canonical original complex structure. -/
theorem euclideanPlane_isKahler : IsKahler (euclideanMetric (E := ℂ)) := by
  let g := euclideanMetric (E := ℂ)
  have hg : Hermitian g := by
    change ∀ (z v w : ℂ), g.inner z (ComplexManifold.canonicalRealTangentJ z v)
      (ComplexManifold.canonicalRealTangentJ z w) = g.inner z v w
    intro z v w
    erw [canonicalJ_model, canonicalJ_model, euclideanMetric_inner, euclideanMetric_inner]
    change inner ℝ (Complex.I * v) (Complex.I * w) = inner ℝ v w
    simp [Complex.I_mul, mul_comm]
  refine ⟨hg, ?_⟩
  apply ContMDiffSection.ext
  intro z
  apply ContinuousAlternatingMap.ext
  intro v
  change DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) z v = 0
  have hv : v = ![v 0, v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  have h := exteriorDerivative_model g hg z (show ℂ from v 0)
    (show ℂ from v 1) (show ℂ from v 2)
  rw [h]
  change (fderiv ℝ (fun _ : ℂ => inner ℝ (Complex.I * (show ℂ from v 1))
      (show ℂ from v 2)) z) (show ℂ from v 0) +
    (fderiv ℝ (fun _ : ℂ => inner ℝ (Complex.I * (show ℂ from v 2))
      (show ℂ from v 0)) z) (show ℂ from v 1) +
    (fderiv ℝ (fun _ : ℂ => inner ℝ (Complex.I * (show ℂ from v 0))
      (show ℂ from v 1)) z) (show ℂ from v 2) = 0
  simp only [fderiv_const_apply]
  change (0 : ℝ) + 0 + 0 = 0
  simp only [zero_add]

/-- The original quadratic potential is obtained by scaling the native Gaussian potential. -/
def quadraticPotential : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯ :=
  (2 : ℝ) • Geometry.gaussianPotential (E := ℂ)

/-- Literal normalization of the nonconstant quadratic potential. -/
theorem quadraticPotential_apply (z : ℂ) : quadraticPotential z = Complex.normSq z / 2 := by
  change 2 * (‖z‖ ^ 2 / 4) = _
  erw [Complex.normSq_eq_norm_sq]
  ring

/-- The produced physical Hessian is the Euclidean metric, not an assumed tensor. -/
theorem quadraticPotential_hessian (z v w : ℂ) :
    hessFun (euclideanMetric (E := ℂ)) quadraticPotential z v w = inner ℝ v w := by
  change hessFun (euclideanMetric (E := ℂ))
    ((2 : ℝ) • (Geometry.gaussianPotential (E := ℂ) : ℂ → ℝ)) z v w = _
  erw [hessFun_smul]
  change 2 * hessFun (euclideanMetric (E := ℂ)) Geometry.gaussianPotential z v w = _
  erw [Geometry.gaussianPotential_hessian]
  change 2 * ((1 / 2 : ℝ) * inner ℝ v w) = inner ℝ v w
  ring

/-- The actual native scalar differential of the same quadratic function. -/
theorem quadraticPotential_mvfderiv (z v : ℂ) :
    mvfderiv 𝓘(ℝ, ℂ) quadraticPotential z v = inner ℝ z v := by
  change mvfderiv 𝓘(ℝ, ℂ) (fun y : ℂ => 2 * Geometry.gaussianPotential y) z v = _
  erw [DifferentialGeometry.mvfderiv_const_mul 𝓘(ℝ, ℂ) (2 : ℝ)
    ((Geometry.gaussianPotential (E := ℂ)).contMDiff.contMDiffAt.mdifferentiableAt (by simp))]
  change 2 * mvfderiv 𝓘(ℝ, ℂ) Geometry.gaussianPotential z v = _
  have hi := inner_gradFun (euclideanMetric (E := ℂ)) Geometry.gaussianPotential z
    (show TangentSpace 𝓘(ℝ, ℂ) z from v)
  change inner ℝ (show ℂ from gradFun (euclideanMetric (E := ℂ))
    Geometry.gaussianPotential z) v = mvfderiv 𝓘(ℝ, ℂ) Geometry.gaussianPotential z v at hi
  rw [Geometry.gaussianPotential_gradFun, real_inner_smul_left] at hi
  linarith only [hi]

/-- Nonzero coordinate formula for the genuinely produced canonical one-form. -/
theorem quadraticPotential_dc (z v : ℂ) :
    ComplexManifold.canonicalDC quadraticPotential z ![v] =
      (z.re * v.im - z.im * v.re) / 2 := by
  erw [ComplexManifold.canonicalDC_apply, quadraticPotential_mvfderiv, canonicalJ_model]
  change -(inner ℝ z (Complex.I * v)) / 2 = _
  simp only [plane_real_inner, Complex.I_mul]
  ring

/-- The explicit nonzero exterior form is produced from the same quadratic Hessian. -/
theorem quadraticPotential_ddc_apply (z v w : ℂ) :
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC quadraticPotential) z
      ![v, w] = inner ℝ (Complex.I * v) w := by
  have hg := euclideanPlane_isKahler
  erw [ComplexManifold.exteriorDerivative_canonicalDC (euclideanMetric (E := ℂ)) hg.1 hg.2,
    quadraticPotential_hessian, quadraticPotential_hessian, canonicalJ_model, canonicalJ_model]
  change (inner ℝ w (Complex.I * v) - inner ℝ v (Complex.I * w)) / 2 = _
  simp only [plane_real_inner, Complex.I_mul]
  ring

/-- The same quadratic Hessian produces the actual canonical fundamental form. -/
theorem quadraticPotential_ddc :
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC quadraticPotential) =
      ComplexManifold.canonicalFundamentalForm (euclideanMetric (E := ℂ)) := by
  apply ContMDiffSection.ext
  intro z
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  erw [quadraticPotential_ddc_apply,
    ComplexManifold.canonicalFundamentalForm_apply _ euclideanPlane_isKahler.1,
    canonicalJ_model]
  rfl

/-- The physical Euclidean potential decomposition is produced from the actual dᶜ form. -/
theorem quadraticPotential_potential :
    Potential (euclideanMetric (E := ℂ)) 0 quadraticPotential := by
  refine ⟨ComplexManifold.canonicalDC quadraticPotential,
    ComplexManifold.canonicalDC_apply quadraticPotential, ?_⟩
  erw [zero_add, quadraticPotential_ddc]

/-- The actual positive-divergence Laplacian of the quadratic potential is two. -/
theorem quadraticPotential_laplacian (z : ℂ) :
    ΔG (euclideanMetric (E := ℂ)) quadraticPotential z = 2 := by
  erw [potential_laplacian _ _ _ euclideanPlane_isKahler quadraticPotential_potential,
    ComplexManifold.complexTrace_zero, Module.finrank_self]
  norm_num

end DifferentialGeometry.ComplexDifferential.CanonicalKahlerPotential

namespace DifferentialGeometry.ComplexDifferential.CanonicalKahlerPotential
universe uE uM
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Original literal nonconstant potential consumer; neither beta nor its trace is supplied. -/
def NonconstantPotentialConsumer : Prop :=
  let g := euclideanMetric (E := ℂ)
  ∃ φ : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯,
    (∀ z, φ z = Complex.normSq z/2) ∧
    Potential g (0 : DifferentialForm 𝓘(ℝ, ℂ) ℂ 2) φ ∧
    ∀ z, ΔG g φ z = 2

/-- Original literal fixed-alpha specialization, with all time slices on the same carrier. -/
def FixedAlphaConsumer : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M],
  letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
  ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (α₀ : DifferentialForm 𝓘(ℝ, E) M 2)
    (J : Set ℝ), (∀ t ∈ J, IsKahler (g t)) → IsReal11 α₀ →
    (∀ t ∈ J, Potential (g t) α₀ (φ t)) →
    ∀ t ∈ J, ∀ x, ΔG (g t) (φ t) x =
      2*(Module.finrank ℂ E : ℝ)-2*MixedTrace.complexTrace (g t) α₀ x

/-- The same quadratic potential supplies an explicit nonzero Hessian and native exterior form. -/
def QuadraticFormConsumer : Prop :=
  let g := euclideanMetric (E := ℂ)
  ∃ (φ : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯) (β : DifferentialForm 𝓘(ℝ, ℂ) ℂ 1),
    (∀ z, φ z = Complex.normSq z / 2) ∧ IsDC φ β ∧
    (∀ (z v : ℂ), β z ![v] = (z.re * v.im - z.im * v.re) / 2) ∧
    DifferentialForm.exteriorDerivative β = ComplexManifold.canonicalFundamentalForm g ∧
    (∀ (z v w : ℂ), hessFun g φ z v w = inner ℝ v w) ∧
    DifferentialForm.exteriorDerivative β (0 : ℂ) ![(1 : ℂ), Complex.I] = 1 ∧
    hessFun g φ (0 : ℂ) (1 : ℂ) (1 : ℂ) = 1 ∧
    (∀ z, ΔG g φ z = 2)

/-- Inhabited native complex rank zero, with a produced unique zero one-form and exact trace. -/
def ZeroDimensionConsumer : Prop :=
  let E := EuclideanSpace ℂ (Fin 0)
  let g := euclideanMetric (E := E)
  let φ := (0 : C^∞⟮𝓘(ℝ, E), E; ℝ⟯)
  Nonempty E ∧ IsKahler g ∧
  (∃! β : DifferentialForm 𝓘(ℝ, E) E 1, IsDC φ β) ∧
  IsDC φ (0 : DifferentialForm 𝓘(ℝ, E) E 1) ∧
  Potential g (0 : DifferentialForm 𝓘(ℝ, E) E 2) φ ∧
  ComplexManifold.canonicalFundamentalForm g = 0 ∧
  (∀ x, ΔG g φ x = 0 ∧
    MixedTrace.complexTrace g (ComplexManifold.canonicalFundamentalForm g) x = 0)

/-- Empty original complex manifold, distinct from the inhabited zero-dimensional model. -/
def EmptyConsumer : Prop :=
  letI : TopologicalSpace Empty := ⊥
  letI : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
  letI : IsManifold 𝓘(ℂ, ℂ) ∞ Empty := inferInstance
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ Empty := ComplexManifold.realIsManifold
  IsEmpty Empty ∧ ∃ g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Empty,
    IsKahler g ∧
    ∀ φ : C^∞⟮𝓘(ℝ, ℂ), Empty; ℝ⟯,
      (∃! β : DifferentialForm 𝓘(ℝ, ℂ) Empty 1, IsDC φ β) ∧
      IsDC φ (0 : DifferentialForm 𝓘(ℝ, ℂ) Empty 1) ∧
      Potential g (0 : DifferentialForm 𝓘(ℝ, ℂ) Empty 2) φ ∧
      ∀ x, ΔG g φ x = 0

/-- Every promised positive and degenerate consumer belongs to the literal family. -/
def ConsumerContract : Prop :=
  NonconstantPotentialConsumer ∧ FixedAlphaConsumer.{uE,uM} ∧ QuadraticFormConsumer ∧
    ZeroDimensionConsumer ∧ EmptyConsumer

/-- The whole geometric differential family and every genuine consumer. -/
def FullContract : Prop := GeometricFamily.{uE,uM} ∧ ConsumerContract.{uE,uM}


/-- The same nonconstant quadratic function supplies the actual potential and Laplacian. -/
theorem nonconstantPotentialConsumer : NonconstantPotentialConsumer :=
  ⟨quadraticPotential, quadraticPotential_apply, quadraticPotential_potential,
    quadraticPotential_laplacian⟩

/-- A fixed background form is retained across every supplied time slice on the same manifold. -/
theorem fixedAlphaConsumer : FixedAlphaConsumer.{uE,uM} := by
  intro E _ _ _ M _ _ _ _
  let : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
  intro g φ α J hg _hα hp t ht x
  exact potential_laplacian (g t) α (φ t) (hg t ht) (hp t ht) x

/-- The quadratic consumer has both a nonzero exterior form and a nonzero physical Hessian. -/
theorem quadraticFormConsumer : QuadraticFormConsumer := by
  refine ⟨quadraticPotential, ComplexManifold.canonicalDC quadraticPotential,
    quadraticPotential_apply, ComplexManifold.canonicalDC_apply quadraticPotential,
    quadraticPotential_dc, quadraticPotential_ddc, quadraticPotential_hessian,
    ?_, ?_, quadraticPotential_laplacian⟩
  · erw [quadraticPotential_ddc_apply]
    norm_num
  · erw [quadraticPotential_hessian]
    norm_num

/-- In complex dimension zero the original inhabited model supplies every degenerate clause. -/
theorem zeroDimensionConsumer : ZeroDimensionConsumer := by
  let E := EuclideanSpace ℂ (Fin 0)
  let g := euclideanMetric (E := E)
  let φ := (0 : C^∞⟮𝓘(ℝ, E), E; ℝ⟯)
  have H := CanonicalKahler.zero_dimension_consumer
  have hc : IsDC φ (0 : DifferentialForm 𝓘(ℝ, E) E 1) := by
    have h := ComplexManifold.canonicalDC_apply φ
    rw [ComplexManifold.canonicalDC_zero] at h
    exact h
  have hd : DifferentialForm.exteriorDerivative
      (0 : DifferentialForm 𝓘(ℝ, E) E 1) = 0 :=
    (DifferentialForm.exteriorDerivativeLinearMap (IM := 𝓘(ℝ, E)) (M := E) 1).map_zero
  refine ⟨H.1, ⟨H.2.1, H.2.2.2.1⟩, exists_unique_dc φ, hc, ?_, H.2.2.1, ?_⟩
  · exact ⟨0, hc, by rw [H.2.2.1, hd, zero_add]⟩
  · intro x
    refine ⟨?_, ?_⟩
    · exact Δ_g_const g 0 x
    · rw [H.2.2.1, ComplexManifold.complexTrace_zero]

/-- The separate empty manifold retains all original geometric contexts and conclusions. -/
theorem emptyConsumer : EmptyConsumer := by
  let : TopologicalSpace Empty := ⊥
  let : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
  let : IsManifold 𝓘(ℂ, ℂ) ∞ Empty := inferInstance
  let : IsManifold 𝓘(ℝ, ℂ) ∞ Empty := ComplexManifold.realIsManifold
  obtain ⟨g, hg, _hf, hc, _⟩ := CanonicalKahler.empty_consumer
  refine ⟨inferInstance, g, ⟨hg, hc⟩, ?_⟩
  intro φ
  have hz : IsDC φ (0 : DifferentialForm 𝓘(ℝ, ℂ) Empty 1) := fun x => nomatch x
  refine ⟨exists_unique_dc φ, hz, ⟨0, hz, ?_⟩, fun x => nomatch x⟩
  ext x
  exact x.elim

/-- Every positive, nonconstant, fixed-background and degenerate consumer is produced. -/
theorem consumerContract : ConsumerContract.{uE,uM} :=
  ⟨nonconstantPotentialConsumer, fixedAlphaConsumer, quadraticFormConsumer,
    zeroDimensionConsumer, emptyConsumer⟩

/-- The entire approved geometric family and all five genuine consumers. -/
theorem fullContract : FullContract.{uE,uM} := ⟨geometricFamily, consumerContract⟩

end DifferentialGeometry.ComplexDifferential.CanonicalKahlerPotential
