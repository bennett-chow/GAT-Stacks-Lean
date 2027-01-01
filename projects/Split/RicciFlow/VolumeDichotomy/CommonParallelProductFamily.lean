/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.GlobalParallelLineFamily

/-! # Extend an actual initial line product to a common metric family

The initial global product is supplied by the actual Busemann construction.
No product identity at another time is assumed. The argument reuses the
parallel-flow isometry proof in the pinned GlobalParallelLineFamily source,
without its simply-connectedness premise for producing a potential.
-/
noncomputable section
open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
attribute [local instance] DifferentialGeometry.seminormedAddCommGroupTangentSpace
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
attribute [local instance] DifferentialGeometry.normedSpaceTangentSpace

omit [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space N] in
private theorem product_inner_of_common_parallel_section
    (g₀ g : SmoothRiemannianMetric I M)
    (h₀ : SmoothRiemannianMetric J N)
    (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hcomplete : ∀ x : M, ∃ gamma : ℝ → M,
      And (gamma 0 = x) (IsMIntegralCurve gamma X))
    (F : N × ℝ → M) (hF : ContMDiff (J.prod 𝓘(ℝ, ℝ)) I ∞ F)
    (hflow : ∀ y t, F (y, t) =
      DifferentialGeometry.Analysis.ODE.curveAt X hcomplete (F (y, 0)) t)
    (hvertical : ∀ y t r,
      mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (0, r) = r • X (F (y, t)))
    (hbase : ∀ y t (u v : TangentSpace J y) (r q : ℝ),
      g₀.inner (F (y, t))
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (u, r))
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (v, q)) = h₀.inner y u v + r * q)
    (hdual : ∀ x, ∀ v : TangentSpace I x,
      g.inner x (X x) v = g₀.inner x (X x) v)
    (hparallel : ∀ x, ∀ v : TangentSpace I x,
      (LeviCivita (I := I) g) X x v = 0)
    (y : N) (t : ℝ) (u v : TangentSpace J y) (r q : ℝ) :
    g.inner (F (y, t))
      (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (u, r))
      (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (v, q)) =
        g.inner (F (y, 0))
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, 0) (u, 0))
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, 0) (v, 0)) + r * q := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Phi : ℝ → M → M := fun a x =>
    DifferentialGeometry.Analysis.ODE.curveAt X hcomplete x a
  let Ft : ℝ → N → M := fun a z => F (z, a)
  have hFt (a : ℝ) : ContMDiff J I ∞ (Ft a) :=
    hF.comp (contMDiff_id.prodMk contMDiff_const)
  have hPhi (a : ℝ) : ContMDiff I I ∞ (Phi a) :=
    (DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_complete
      X X.contMDiff hcomplete).comp (contMDiff_const.prodMk contMDiff_id)
  have hFtDerivative (a : ℝ) (w : TangentSpace J y) :
      mfderiv J I (Ft a) y w =
        mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, a) (w, 0) := by
    have hc := mfderiv_comp (I := J) (I' := J.prod 𝓘(ℝ, ℝ)) (I'' := I)
      (f := fun z : N => (z, a)) (g := F) y
      ((hF (y, a)).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    change ((mfderiv J I (F ∘ fun z : N => (z, a)) y) w) = _
    have hprod := mfderiv_prodMk (I := J) (I' := J) (I'' := 𝓘(ℝ, ℝ))
      (f := fun z : N => z) (g := fun _ : N => a) (x := y)
      mdifferentiableAt_id mdifferentiableAt_const
    have hprodApply :
        mfderiv J (J.prod 𝓘(ℝ, ℝ)) (fun z : N => (z, a)) y w =
          (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, a) from (w, 0)) := by
      rw [hprod]
      change ((mfderiv J J id y) w,
        (mfderiv J 𝓘(ℝ, ℝ) (fun _ : N => a) y) w) = (w, 0)
      rw [mfderiv_id, mfderiv_const]
      rfl
    rw [hc]
    change (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, a))
      ((mfderiv J (J.prod 𝓘(ℝ, ℝ)) (fun z : N => (z, a)) y) w) = _
    rw [hprodApply]
  have hfun : Ft t = Phi t ∘ Ft 0 := by
    funext z
    exact hflow z t
  have hhorizontal :
      g.inner (F (y, t))
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (u, 0))
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (v, 0)) =
        g.inner (F (y, 0))
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, 0) (u, 0))
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, 0) (v, 0)) := by
    rw [← hFtDerivative t u, ← hFtDerivative t v,
      ← hFtDerivative 0 u, ← hFtDerivative 0 v]
    change g.inner (Ft t y) (mfderiv J I (Ft t) y u) (mfderiv J I (Ft t) y v) = _
    rw [hfun]
    have hc := mfderiv_comp (I := J) (I' := I) (I'' := I)
      (f := Ft 0) (g := Phi t) y
      ((hPhi t (Ft 0 y)).mdifferentiableAt (by simp))
      ((hFt 0 y).mdifferentiableAt (by simp))
    rw [hc]
    exact globalIntegralCurve_inner_eq_of_parallel_section g X hcomplete hparallel
      t (Ft 0 y) (mfderiv J I (Ft 0) y u) (mfderiv J I (Ft 0) y v)
  let D : TangentSpace J y × ℝ →L[ℝ] TangentSpace I (F (y, t)) :=
    mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t)
  have hvertical' (a : ℝ) : D (0, a) = a • X (F (y, t)) := hvertical y t a
  have hbase' (w z : TangentSpace J y) (a b : ℝ) :
      g₀.inner (F (y, t)) (D (w, a)) (D (z, b)) = h₀.inner y w z + a * b :=
    hbase y t w z a b
  have horth (w : TangentSpace J y) :
      g.inner (F (y, t)) (X (F (y, t)))
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (w, 0)) = 0 := by
    rw [hdual]
    have hb := hbase' 0 w 1 0
    rw [hvertical', one_smul] at hb
    change g₀.inner (F (y, t)) (X (F (y, t))) (D (w, 0)) = 0
    simpa using hb
  have horth' (w : TangentSpace J y) :
      g.inner (F (y, t))
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (w, 0)) (X (F (y, t))) = 0 := by
    rw [g.symm]
    exact horth w
  have hunit : g.inner (F (y, t)) (X (F (y, t))) (X (F (y, t))) = 1 := by
    rw [hdual]
    have hb := hbase' 0 0 1 1
    rw [hvertical', one_smul] at hb
    simpa using hb
  have hsplit (w : TangentSpace J y) (a : ℝ) :
      mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (w, a) =
        mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (w, 0) + a • X (F (y, t)) := by
    change D (w, a) = D (w, 0) + a • X (F (y, t))
    rw [show (w, a) = (w, (0 : ℝ)) + (0, a) by simp, map_add, hvertical']
  rw [hsplit u r, hsplit v q]
  simp only [map_add, add_apply, map_smul,
    smul_apply, smul_eq_mul, horth, horth', hunit, hhorizontal]
  ring


omit [J.Boundaryless] in
/-- A genuine initial global product along a complete common parallel field
extends to the same global product diffeomorphism for every metric in the
family. Only the initial metric is assumed to be a product. -/
theorem pullbackMetric_family_eq_product_of_common_parallel_section
    {A : Type*} (g : A → SmoothRiemannianMetric I M) (a₀ : A)
    (h₀ : SmoothRiemannianMetric J N) (Φ : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ, ℝ), I⟯ M)
    (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (hflow : ∀ y t, Φ (y,t) =
      DifferentialGeometry.Analysis.ODE.curveAt X hcomplete (Φ (y,0)) t)
    (hvertical : ∀ y t r, mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (y,t) (0,r) = r • X (Φ (y,t)))
    (hbase : Diffeomorph.pullbackMetricCross (g a₀) Φ = h₀.prod (euclideanMetric (E := ℝ)))
    (hparallel : ∀ a x, ∀ v : TangentSpace I x, (LeviCivita (g a)) X x v = 0)
    (hdual : ∀ a x, ∀ v : TangentSpace I x,
      (g a).inner x (X x) v = (g a₀).inner x (X x) v) :
    ∀ a, Diffeomorph.pullbackMetricCross (g a) Φ =
      ((Diffeomorph.pullbackMetricCross (g a) Φ).sliceFst 0).prod (euclideanMetric (E := ℝ)) := by
  have hb (y : N) (t : ℝ) (u v : TangentSpace J y) (r q : ℝ) :
      (g a₀).inner (Φ (y,t))
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (y,t) (u,r))
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (y,t) (v,q)) = h₀.inner y u v + r*q := by
    have he := congrArg (fun k : SmoothRiemannianMetric (J.prod 𝓘(ℝ, ℝ)) (N × ℝ) =>
      k.inner (y,t) (u,r) (v,q)) hbase
    have hr : (euclideanMetric (E := ℝ)).inner t r q = r*q :=
      (euclideanMetric_inner (E := ℝ) t r q).trans (by
        change q*r = r*q
        ring)
    calc
      _ = (Diffeomorph.pullbackMetricCross (g a₀) Φ).inner (y,t) (u,r) (v,q) :=
        (Diffeomorph.pullbackMetricCross_inner (g a₀) Φ (y,t) (u,r) (v,q)).symm
      _ = (h₀.prod (euclideanMetric (E := ℝ))).inner (y,t) (u,r) (v,q) := he
      _ = h₀.inner y u v + (euclideanMetric (E := ℝ)).inner t r q :=
        SmoothRiemannianMetric.prod_inner h₀ (euclideanMetric (E := ℝ)) (y,t) (u,r) (v,q)
      _ = h₀.inner y u v + r*q := congrArg (fun z : ℝ => h₀.inner y u v + z) hr
  intro a
  apply SmoothRiemannianMetric.ext_inner
  rintro ⟨y,t⟩ u v
  rw [Diffeomorph.pullbackMetricCross_inner,SmoothRiemannianMetric.prod_inner]
  have hs := (SmoothRiemannianMetric.sliceFst_inner
    (Diffeomorph.pullbackMetricCross (g a) Φ) 0 y u.1 v.1).trans
    (Diffeomorph.pullbackMetricCross_inner (g a) Φ (y,0) (u.1,0) (v.1,0))
  rw [hs]
  have hp := product_inner_of_common_parallel_section (g a₀) (g a) h₀ X hcomplete
    Φ Φ.contMDiff hflow hvertical hb (hdual a) (hparallel a) y t u.1 v.1 u.2 v.2
  convert hp using 1
  · congr 2
  · congr 1
    exact (euclideanMetric_inner (E := ℝ) t (show ℝ from u.2) (show ℝ from v.2)).trans
      (by change v.2*u.2 = u.2*v.2; ring)

end RicciFlow.VolumeDichotomy
