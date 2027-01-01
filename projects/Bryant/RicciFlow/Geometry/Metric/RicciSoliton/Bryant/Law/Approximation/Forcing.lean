/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.Stability

/-! # The drift forcing of a transported vector field

For a steady soliton, the drift vector Laplacian is the divergence of the Lie strain
minus half the differential of its trace, plus the bracket with the gradient of the
weight. We compute every term using the Levi-Civita derivatives of the given metric.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.TensorLieDeriv DifferentialGeometry.Integral.DivergenceTheorem
local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞

open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature.CovariantDerivative

/-- Differential of the Lie strain, expressed in terms of second derivatives of the
dual one-form on the same manifold. -/
theorem metricNabla_lieStrain_apply (g : SmoothRiemannianMetric I M) (U : Vec) (h : Field 2)
    (hh : ∀ x v w, h x (vec2 (I := I) v w) = lieDerivMetric g U x v w)
    (x : M) (u v w : TangentSpace I x) :
    let B := metricNabla0S g (metricNabla0S g (metricDualOneForm g U)) x
    metricNabla0S g h x (Fin.cons u (vec2 (I := I) v w)) =
      B (vec3 (I := I) u v w) + B (vec3 (I := I) u w v) := by
  let A := metricNabla0S g (metricDualOneForm g U)
  have he : h = A + transposeTwo A := by
    apply DFunLike.ext _ _ fun y => tensor0SSpace_ext (I := I) 2 y ?_
    intro vs
    have hc : vs = vec2 (I := I) (vs 0) (vs 1) := by funext i; fin_cases i <;> rfl
    rw [hc, hh, lieDerivMetric_eq_symm_metricNabla]
    change _ = (A y + transposeTwo A y) (vec2 (I := I) (vs 0) (vs 1))
    rw [Tensor0SSpace.add_apply, transposeTwo_apply]
  rw [he, metricNabla0S_add]
  change (metricNabla0S g A x + metricNabla0S g (transposeTwo A) x) _ = _
  rw [Tensor0SSpace.add_apply, transposeTwo, metricNabla_domDomCongr_apply]
  have hswap : vec2 (I := I) v w ∘ Equiv.swap 0 1 = vec2 (I := I) w v := by
    funext i; fin_cases i <;> rfl
  have hcons (a b : TangentSpace I x) : Fin.cons u (vec2 (I := I) a b) =
      vec3 (I := I) u a b := by funext i; fin_cases i <;> rfl
  rw [hswap, hcons, hcons]

/-- The full Bianchi combination on a Lie derivative gives the rough Laplacian
plus Ricci. The steady equation converts Ricci and the weight derivative into
the displayed Lie bracket. -/
theorem weightedVectorLaplacian_eq_div_strain_bracket [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric I M} {p : C^∞⟮I, M; ℝ⟯} (hs : gradientRicciSoliton g p 0)
    (U : Vec) (h : Field 2) (hh : ∀ x v w, h x (vec2 (I := I) v w) = lieDerivMetric g U x v w)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (z : TangentSpace I x) :
    let Dh := metricNabla0S g h x
    g.inner x (weightedVectorLaplacian g p U x) z =
      (∑ i : Fin n, (Dh (Fin.cons (e i) (vec2 (I := I) (e i) z)) -
        1 / 2 * Dh (Fin.cons z (vec2 (I := I) (e i) (e i))))) +
      g.inner x (VectorField.mlieBracket I U (gradG g p) x) z := by
  let α := metricDualOneForm g U
  let A := metricNabla0S g α
  let B (v w t : TangentSpace I x) := metricNabla0S g A x (vec3 (I := I) v w t)
  let D (v w t : TangentSpace I x) := metricNabla0S g h x (Fin.cons v (vec2 (I := I) w t))
  let G := gradG g p
  have hd (i) : D (e i) (e i) z - 1 / 2 * D z (e i) (e i) =
      B (e i) (e i) z + metricRm04StandardAt g x (e i) z (U x) (e i) := by
    have h₁ := metricNabla_lieStrain_apply g U h hh x (e i) (e i) z
    have h₂ := metricNabla_lieStrain_apply g U h hh x z (e i) (e i)
    have h₃ := metricNabla2_metricDual_comm g U x (e i) z (e i)
    rw [metricRm04_swap_last g x (e i) z (e i) (U x), neg_neg] at h₃
    change D (e i) (e i) z = B (e i) (e i) z + B (e i) z (e i) at h₁
    change D z (e i) (e i) = B z (e i) (e i) + B z (e i) (e i) at h₂
    change B (e i) z (e i) - B z (e i) (e i) = _ at h₃
    linarith only [h₁, h₂, h₃]
  have hsum := congrArg (fun t : Fin n → ℝ => ∑ i, t i) (funext hd)
  simp only [Finset.sum_add_distrib, sum_orthonormal_curvature_eq_ricci g x e he] at hsum
  have hmus := weightedRoughLaplacian_metricDualOneForm g p U x z
  rw [weightedRoughLaplacian0S_frame g p _ x e he] at hmus
  have htrace (u : TangentSpace I x) : metricTraceInput (I := I) u u (fun _ : Fin 1 => z) =
      vec3 (I := I) u u z := by funext i; fin_cases i <;> rfl
  have hcons : Fin.cons (G x) (fun _ : Fin 1 => z) = vec2 (I := I) (G x) z := by
    funext i; fin_cases i <;> rfl
  change (∑ i, metricNabla0S g A x (metricTraceInput (I := I) (e i) (e i) (fun _ => z))) -
    A x (Fin.cons (G x) (fun _ => z)) = _ at hmus
  simp_rw [htrace] at hmus
  rw [hcons, show A x (vec2 (I := I) (G x) z) = _ from metricNabla_metricDualOneForm g U x _ z]
    at hmus
  change (∑ i, B (e i) (e i) z) - g.inner x ((LeviCivita g) U x (G x)) z = _ at hmus
  have hbr := (CovariantDerivative.torsion_eq_zero_iff _).mp (LeviCivita_torsion_eq_zero g)
    (U.contMDiff.mdifferentiable (by simp) x) (G.contMDiff.mdifferentiable (by simp) x)
  change (LeviCivita g) G x (U x) - (LeviCivita g) U x (G x) =
    VectorField.mlieBracket I U G x at hbr
  change _ = (∑ i : Fin n, (D (e i) (e i) z - 1 / 2 * D z (e i) (e i))) +
    g.inner x (VectorField.mlieBracket I U G x) z
  rw [hsum, ← hbr, show (LeviCivita g) G x (U x) = _ from steady_cov_grad_eq_neg_ricEndo hs x _,
    map_sub, sub_apply, (g.inner x).map_neg]
  change _ = _ + (-(g.inner x (ricEndoRaisedFib g x (U x)) z) - _)
  rw [inner_ricEndoRaisedFib, ricciTensor_symm g x z (U x)]
  linarith only [hmus]

end BryantBlueprint
