/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorCommutator
import DifferentialGeometry.Geometry.Curvature.Product

/-! Curvature and Ricci compatibility of the canonical complex structure on a Kähler manifold.
The inputs are the original complex atlas, Hermitian metric and closed fundamental form.
The native covariant commutator and trace give the conclusions without a rank restriction.
-/
noncomputable section
open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.ComplexDifferential.CanonicalKahlerRicciCompatibility
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

/-- The original complex atlas supplies the real smooth structure. -/
local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

private theorem covApply_smooth (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {X Y : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hX : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (T% (covApply (LeviCivita g) X Y)) := by
  rw [← contMDiffOn_univ]
  apply covApply_contMDiffOn hX
  simpa only [ENat.coe_top_add_one] using hY

private theorem riemannSec_canonicalJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hp : CanonicalKahler.LocalParallel g)
    {X Y Z : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hX : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Z)) (x : M) :
    riemannSec (LeviCivita g) X Y (fun y => ComplexManifold.canonicalRealTangentJ y (Z y)) x =
      ComplexManifold.canonicalRealTangentJ x (riemannSec (LeviCivita g) X Y Z x) := by
  have hYZ : covApply (LeviCivita g) Y
      (fun y => ComplexManifold.canonicalRealTangentJ y (Z y)) =
      fun y => ComplexManifold.canonicalRealTangentJ y (covApply (LeviCivita g) Y Z y) := by
    funext y
    exact hp Z y hZ.contMDiffAt (Y y)
  have hXZ : covApply (LeviCivita g) X
      (fun y => ComplexManifold.canonicalRealTangentJ y (Z y)) =
      fun y => ComplexManifold.canonicalRealTangentJ y (covApply (LeviCivita g) X Z y) := by
    funext y
    exact hp Z y hZ.contMDiffAt (X y)
  rw [riemannSec_def, hYZ, hXZ,
    hp _ x (covApply_smooth g hY hZ).contMDiffAt,
    hp _ x (covApply_smooth g hX hZ).contMDiffAt, hp Z x hZ.contMDiffAt]
  simp only [riemannSec_def, map_sub]

/-- The actual curvature operator commutes with canonical J in the vector slot. -/
theorem riemannOp_canonicalJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : M) (v w z : TangentSpace 𝓘(ℝ, E) x) :
    riemannOp (LeviCivita g) x v w (ComplexManifold.canonicalRealTangentJ x z) =
      ComplexManifold.canonicalRealTangentJ x (riemannOp (LeviCivita g) x v w z) := by
  let X : ∀ y : M, TangentSpace 𝓘(ℝ, E) y := smoothExtensionTangent x v
  let Y : ∀ y : M, TangentSpace 𝓘(ℝ, E) y := smoothExtensionTangent x w
  let Z : ∀ y : M, TangentSpace 𝓘(ℝ, E) y := smoothExtensionTangent x z
  have hX : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% X) :=
    smoothExtensionTangent_contMDiff x v
  have hY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Y) :=
    smoothExtensionTangent_contMDiff x w
  have hZ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Z) :=
    smoothExtensionTangent_contMDiff x z
  have hJZ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (T% (fun y => ComplexManifold.canonicalRealTangentJ y (Z y))) :=
    fun y => CanonicalKahler.canonicalJ_apply_contMDiffAt Z y (hZ y)
  have hXx : X x = v := smoothExtensionTangent_eq x v
  have hYx : Y x = w := smoothExtensionTangent_eq x w
  have hZx : Z x = z := smoothExtensionTangent_eq x z
  have hleft := riemannOp_apply_smooth (cov := LeviCivita g) (x := x) hX hY hJZ
  have hright := riemannOp_apply_smooth (cov := LeviCivita g) (x := x) hX hY hZ
  rw [hXx, hYx, hZx] at hleft hright
  exact hleft.trans ((riemannSec_canonicalJ g
    (CanonicalKahler.localParallel_of_closed g hg hc) hX hY hZ x).trans
      (congrArg (ComplexManifold.canonicalRealTangentJ x) hright.symm))

/-- Simultaneous canonical J in the first curvature pair leaves the operator unchanged. -/
theorem riemannOp_canonicalJ_pair (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : M) (v w z : TangentSpace 𝓘(ℝ, E) x) :
    riemannOp (LeviCivita g) x (ComplexManifold.canonicalRealTangentJ x v)
      (ComplexManifold.canonicalRealTangentJ x w) z = riemannOp (LeviCivita g) x v w z := by
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro a
  rw [riemannOp_inner_pair_symm g x _ _ z a,
    riemannOp_canonicalJ g hg hc x z a v, hg,
    riemannOp_inner_pair_symm g x v w z a]

/-- The native Ricci contraction is invariant under canonical J, also in dimension zero. -/
theorem ricciTensor_canonicalJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    ricciTensor g x (ComplexManifold.canonicalRealTangentJ x v)
      (ComplexManifold.canonicalRealTangentJ x w) = ricciTensor g x v w := by
  let J := ComplexManifold.canonicalRealTangentJ (E := E) x
  have hJ (a : TangentSpace 𝓘(ℝ, E) x) : J (J a) = -a :=
    ComplexManifold.canonicalRealTangentJ_sq x a
  let e : TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x := {
    J.toLinearMap with
    invFun := fun a => -J a
    left_inv := fun a => by
      change -J (J a) = a
      rw [hJ, neg_neg]
    right_inv := fun a => by
      change J (-J a) = a
      rw [map_neg, hJ, neg_neg] }
  have he : ricciEndo g x (J v) (J w) = e.conj (ricciEndo g x v w) := by
    ext a
    change riemannOp (LeviCivita g) x a (J v) (J w) =
      J (riemannOp (LeviCivita g) x (-J a) v w)
    rw [← riemannOp_canonicalJ g hg hc x (-J a) v w]
    have hh := riemannOp_canonicalJ_pair g hg hc x (-J a) v (J w)
    change riemannOp (LeviCivita g) x (J (-J a)) (J v) (J w) =
      riemannOp (LeviCivita g) x (-J a) v (J w) at hh
    rw [map_neg, hJ, neg_neg] at hh
    exact hh
  rw [ricciTensor_apply, ricciTensor_apply, he]
  exact LinearMap.trace_conj' (ricciEndo g x v w) e

omit [FiniteDimensional ℂ E] [T2Space M] in
private theorem inner_canonicalJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    g.inner x (ComplexManifold.canonicalRealTangentJ x v) w =
      -g.inner x v (ComplexManifold.canonicalRealTangentJ x w) := by
  have h := hg x v (ComplexManifold.canonicalRealTangentJ x w)
  rw [ComplexManifold.canonicalRealTangentJ_sq, map_neg] at h
  change -g.inner x (ComplexManifold.canonicalRealTangentJ x v) w = _ at h
  linarith

/-- Raising an index with the actual Hermitian metric gives commuting native linear maps. -/
theorem ricciSharp_canonicalJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : M) :
    (ricciSharp g x).comp (ComplexManifold.canonicalRealTangentJ x) =
      (ComplexManifold.canonicalRealTangentJ x).comp (ricciSharp g x) := by
  ext v
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro w
  change g.inner x (ricciSharp g x (ComplexManifold.canonicalRealTangentJ x v)) w =
    g.inner x (ComplexManifold.canonicalRealTangentJ x (ricciSharp g x v)) w
  rw [inner_ricciSharp, inner_canonicalJ g hg, inner_ricciSharp]
  have h := ricciTensor_canonicalJ g hg hc x v (ComplexManifold.canonicalRealTangentJ x w)
  rw [ComplexManifold.canonicalRealTangentJ_sq, map_neg] at h
  change -ricciTensor g x (ComplexManifold.canonicalRealTangentJ x v) w = _ at h
  linarith

/-- The round model's raised Ricci map is the identity on every actual tangent vector. -/
theorem round_ricciSharp (z v : ℂ) : ricciSharp CurvedMapEnergy.roundMetric z v = v := by
  apply SmoothRiemannianMetric.eq_of_inner_eq CurvedMapEnergy.roundMetric
  intro w
  erw [inner_ricciSharp]
  exact CurvedMapEnergy.roundMetric_ricci z v w

open private modelProductMetric_riemann from RicciFlow.Analysis.Complex.CanonicalKahlerParallelism

/-- Ricci of the original self-charted complex product is the sum of the two actual factors. -/
theorem modelProductMetric_ricci
    (g h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) (x v w : ℂ × ℂ) :
    ricciTensor (CanonicalKahler.modelProductMetric g h) x v w =
      ricciTensor g x.1 v.1 w.1 + ricciTensor h x.2 v.2 w.2 := by
  have he : (ricciEndo (CanonicalKahler.modelProductMetric g h) x v w :
      (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ)) =
      LinearMap.prodMap (ricciEndo g x.1 v.1 w.1) (ricciEndo h x.2 v.2 w.2) := by
    ext u
    exact modelProductMetric_riemann g h x u v w
  have ht := congrArg (LinearMap.trace ℝ (ℂ × ℂ)) he
  exact ht.trans (LinearMap.trace_prodMap' (ricciEndo g x.1 v.1 w.1)
    (ricciEndo h x.2 v.2 w.2))

/-- The round-times-flat Ricci tensor has precisely the nonzero round summand. -/
theorem roundFlat_ricci (x v w : ℂ × ℂ) :
    ricciTensor (CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
      (euclideanMetric (E := ℂ))) x v w =
      4 / (1 + Complex.normSq x.1)^2 * inner ℝ v.1 w.1 := by
  rw [modelProductMetric_ricci]
  change ricciTensorBilin CurvedMapEnergy.roundMetric x.1 v.1 w.1 +
    ricciTensorBilin (euclideanMetric (E := ℂ)) x.2 v.2 w.2 = _
  rw [CurvedMapEnergy.roundMetric_ricci, CurvedMapEnergy.euclidean_plane_ricci,
    add_zero, CurvedMapEnergy.roundMetric_inner]

/-- Raising with the actual product metric gives eigenvalues one and zero. -/
theorem roundFlat_ricciSharp (x v : ℂ × ℂ) :
    ricciSharp (CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
      (euclideanMetric (E := ℂ))) x v = (v.1, 0) := by
  apply SmoothRiemannianMetric.eq_of_inner_eq
    (CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric (euclideanMetric (E := ℂ)))
  intro w
  erw [inner_ricciSharp, roundFlat_ricci, CanonicalKahler.modelProductMetric_inner,
    CurvedMapEnergy.roundMetric_inner]
  change 4 / (1 + Complex.normSq x.1)^2 * inner ℝ v.1 w.1 =
    4 / (1 + Complex.normSq x.1)^2 * inner ℝ v.1 w.1 + inner ℝ (0 : ℂ) w.2
  rw [inner_zero_left, add_zero]

end DifferentialGeometry.ComplexDifferential.CanonicalKahlerRicciCompatibility
