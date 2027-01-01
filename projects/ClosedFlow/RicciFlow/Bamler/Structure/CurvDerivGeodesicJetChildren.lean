/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowCurvatureInterpolationChildren
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.GeodesicKernel_S75
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Covariant

/-! # The curvature jet along a geodesic, over two children

`CurvDerivGeodesicJetStatement` (child I1b of `RowCurvatureInterpolationChildren.lean`) is
closed here over two generic children.

* `CurvDerivGeodesicJetGeodesicStatement`: on a closed manifold, the complete unit speed
  geodesic `γ` with `γ(0) = x`, `γ'(0) = v`, smooth on `ℝ`, with `d(x, γ t) ≤ t` for `t ≥ 0`.
* `CurvDerivGeodesicJetParallelStatement`: along a smooth curve `γ : ℝ → M`, every
  `v ∈ T_{γ 0} M` extends to a field `V` that is parallel on all of `ℝ`, with
  differentiable chart representative and constant `g`-length.

Proved here: `curvDerivGeodesicJet_of_children`. With `W = γ'` and parallel `V_a`
(`V_a(0) = u_{a+1}`), `f(t) = ∇^j Rm(V(t))`, `f₁(t) = ∇^{j+1} Rm(W, V)`,
`f₂(t) = ∇^{j+2} Rm(W, W, V)`; `hasDerivAt_eval_parallel_S75` (twice; the second time with
the parallel tuple `(W, V)`, `∇_{γ'} γ' = 0`) and `curvCovDeriv (k + 1) = ∇ curvCovDeriv k`
give `f' = f₁`, `f₁' = f₂`, and `curv_apply_le` with unit slots gives the bounds.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **Child J1: the complete unit speed geodesic** (one smooth metric on a closed manifold).
For a `g`-unit vector `v ∈ T_x M` there is a smooth `γ : ℝ → M` with `γ 0 = x`, `γ'(0) = v`,
the geodesic equation and `|γ'| = 1` at every time, and `d_g(x, γ t) ≤ t` for `t ≥ 0`.

*Why true (route).* `M` is compact, hence complete for `riemannianEDistOf g`; with the
instance bridge of `SliceChartNormalOscillation.lean` take `γ = intrinsicGeodesic g hc x v`:
`intrinsicGeodesic_zero`, `intrinsicGeodesic_mfderiv_zero`, `intrinsicGeodesic_contMDiff`,
`intrinsicGeodesic_isGeodesic`, `intrinsicGeodesic_speedSq_eq` and
`intrinsicGeodesic_riemannianEDist_le` (with `s = 0`, `√(g(v, v)) = 1`).

*Refute verdict.* Not vacuous (`dim E > 0`, e.g. a round sphere). Junk: none; `NeZero` is
implied by the existence of a unit vector, and the consumer derives it. -/
def CurvDerivGeodesicJetGeodesicStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
    g.inner x v v = 1 →
    ∃ γ : ℝ → M, γ 0 = x ∧ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 (1 : ℝ) : E) = (v : E) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ ∧ (∀ t, HasGeodesicEquationAt g γ t) ∧
      (∀ t, g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)) = 1) ∧
      ∀ t, 0 ≤ t → riemannianEDistOf g x (γ t) ≤ ENNReal.ofReal t

/-- **Child J2: a parallel field along a smooth curve on all of `ℝ`** (one smooth metric).
For `γ : ℝ → M` smooth and `v ∈ T_{γ 0} M` there is `V` along `γ` with `V 0 = v`,
differentiable chart representative and `∇_{γ'} V = 0` at every `t ∈ ℝ`, and
`g(V t, V t) = g(v, v)`.

*Why true (route).* Levi-Civita parallel transport along a smooth curve is a linear ODE in
charts, so it exists on all of `ℝ` and is isometric. Library: the bundle-level
`IsMetricCompatible.exists_parallel_orthonormal_frame_on_interval` on `J = univ` (with
`derivAlongWithin_leviCivita_eq_covDerivAlong_of_mdifferentiableAt` to pass to
`covDerivAlong`), or `exists_global_parallel_transport_on_Ioo` on `(-δ, L + δ)` glued by
`parallel_transport_unique_of_eq_at_point` over `L ∈ ℕ`, in both time directions, with
`parallel_transport_preserves_inner_product`.

*Refute verdict.* Not vacuous. Junk: none (`dim E = 0` forces `V = 0`). Global in time is
needed by the consumer, whose `HasDerivAt` hypotheses are on all of `ℝ`. -/
def CurvDerivGeodesicJetParallelStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : ℝ → M),
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ → ∀ v : TangentSpace 𝓘(ℝ, E) (γ 0),
    ∃ V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t), V 0 = v ∧
      (∀ t, DifferentiableAt ℝ (chartRepAt γ V t) t) ∧
      (∀ t, covDerivAlong g γ V t = 0) ∧
      ∀ t, g.inner (γ t) (V t) (V t) = g.inner (γ 0) v v

/-! ## The parent -/

/-- `∇^{k+1} Rm = ∇ (∇^k Rm)` pointwise, with the derivative slot first. -/
theorem curvCovDeriv_succ_apply_eq_totalNabla {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (k : ℕ) (y : M)
    (v : Fin (k + 1 + 4) → TangentSpace 𝓘(ℝ, E) y) :
    curvCovDeriv g (k + 1) y v =
      totalNabla0SFun (k + 4) (LeviCivita g) (curvCovDeriv g k) y v := by
  rw [curvCovDeriv_succ, curvStep_eq_covStep, covStep_apply]
  rfl

/-- **`CurvDerivGeodesicJetStatement` over its two children.** -/
theorem curvDerivGeodesicJet_of_children
    (hG : CurvDerivGeodesicJetGeodesicStatement.{u} E)
    (hP : CurvDerivGeodesicJetParallelStatement.{u} E) :
    CurvDerivGeodesicJetStatement.{u} E := by
  intro M _ _ _ _ _ g j x u hu
  have hne : NeZero (Module.finrank ℝ E) := by
    refine ⟨fun h0 => ?_⟩
    have : Subsingleton E := Module.finrank_zero_iff.mp h0
    have h00 : u 0 = 0 := Subsingleton.elim (α := E) _ _
    have h1 := hu 0
    rw [h00] at h1
    simp at h1
  obtain ⟨γ, rfl, hW0, hγs, hgeo, hspeed, hdist⟩ := hG M g x (u 0) (hu 0)
  have hγ2 : ∀ t, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 γ t := fun t =>
    (hγs t).of_le (by decide)
  have hmd : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t := fun t =>
    (hγ2 t).mdifferentiableAt (by norm_num)
  have hPa := fun a : Fin (j + 4) => hP M g γ hγs (u a.succ)
  choose V hV0 hVd hVp hVn using hPa
  let W : (r : ℝ) → TangentSpace 𝓘(ℝ, E) (γ r) := fun r => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ r (1 : ℝ)
  let X : Fin (j + 4 + 1) → (r : ℝ) → TangentSpace 𝓘(ℝ, E) (γ r) :=
    Fin.cons (α := fun _ => (r : ℝ) → TangentSpace 𝓘(ℝ, E) (γ r)) W V
  have hXt : ∀ t, (fun a => X a t) = Fin.cons (W t) (fun a => V a t) := by
    intro t
    funext a
    refine Fin.cases ?_ (fun b => ?_) a <;> simp [X]
  have hX : ∀ a t, DifferentiableAt ℝ (chartRepAt γ (X a) t) t := by
    intro a t
    refine Fin.cases ?_ (fun b => ?_) a
    · exact DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.velocity_coord_diff
        γ t (hγ2 t)
    · exact hVd b t
  have hXpar : ∀ a t, covDerivAlong g γ (X a) t = 0 := by
    intro a t
    refine Fin.cases ?_ (fun b => ?_) a
    · exact covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2 g γ t (hγ2 t) (hgeo t)
    · exact hVp b t
  have hunitV : ∀ t a, g.inner (γ t) (V a t) (V a t) = 1 := fun t a => (hVn a t).trans (hu _)
  have hunitX : ∀ t a, g.inner (γ t) (X a t) (X a t) = 1 := by
    intro t a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact hspeed t
    · exact hunitV t b
  have hprod : ∀ {n : ℕ} (y : M) (v : Fin n → TangentSpace 𝓘(ℝ, E) y),
      (∀ a, g.inner y (v a) (v a) = 1) → ∏ a, Real.sqrt (g.inner y (v a) (v a)) = 1 := by
    intro n y v hv
    simp [hv]
  have hu' : (Fin.cons (W 0) (fun a => V a 0) : Fin (j + 4 + 1) → TangentSpace 𝓘(ℝ, E) (γ 0)) =
      u := by
    funext a
    refine Fin.cases ?_ (fun b => ?_) a
    · simp only [Fin.cons_zero]
      exact hW0
    · simp only [Fin.cons_succ]
      exact hV0 b
  refine ⟨γ, fun r => curvCovDeriv g j (γ r) (fun a => V a r),
    fun r => totalNabla0SFun (j + 4) (LeviCivita g) (curvCovDeriv g j) (γ r)
      (Fin.cons (W r) (fun a => V a r)),
    fun r => totalNabla0SFun (j + 1 + 4) (LeviCivita g) (curvCovDeriv g (j + 1)) (γ r)
      (Fin.cons (W r) (fun a => X a r)), rfl, ?_, ?_, ?_, ?_⟩
  · change totalNabla0SFun (j + 4) (LeviCivita g) (curvCovDeriv g j) (γ 0)
      (Fin.cons (W 0) (fun a => V a 0)) = _
    rw [hu']
    exact (curvCovDeriv_succ_apply_eq_totalNabla g j (γ 0) u).symm
  · intro t
    exact GC.LongTime.Ch12.hasDerivAt_eval_parallel_S75 g (curvCovDeriv g j) γ t (hmd t) V
      (fun a => hVd a t) (fun a => hVp a t)
  · intro t
    have h := GC.LongTime.Ch12.hasDerivAt_eval_parallel_S75 g (curvCovDeriv g (j + 1)) γ t
      (hmd t) X (fun a => hX a t) (fun a => hXpar a t)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    change totalNabla0SFun (j + 4) (LeviCivita g) (curvCovDeriv g j) (γ r)
      (Fin.cons (W r) (fun a => V a r)) = curvCovDeriv g (j + 1) (γ r) (fun a => X a r)
    rw [hXt r]
    exact (curvCovDeriv_succ_apply_eq_totalNabla g j (γ r) _).symm
  · intro t ht
    refine ⟨hdist t ht, ?_, ?_⟩
    · have h := curv_apply_le g j (γ t) (fun a => V a t)
      rwa [hprod (γ t) _ (fun a => hunitV t a), mul_one] at h
    · have h := curv_apply_le g (j + 2) (γ t) (Fin.cons (W t) (fun a => X a t))
      rw [hprod (γ t) _ ?_, mul_one] at h
      · change |totalNabla0SFun (j + 1 + 4) (LeviCivita g) (curvCovDeriv g (j + 1)) (γ t)
          (Fin.cons (W t) (fun a => X a t))| ≤ _
        rw [← curvCovDeriv_succ_apply_eq_totalNabla g (j + 1) (γ t)]
        exact h
      · intro a
        refine Fin.cases ?_ (fun b => ?_) a
        · exact hspeed t
        · exact hunitX t b

end RicciFlow.Bamler.Structure
