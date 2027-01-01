/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Metric.KillingFlow
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Linearization of a smooth flow at a zero

The evaluation of the differential takes place in one fixed tangent space.
Use the covariant variation equation on a translated interval, then solve
the constant coefficient equation by differentiating a product.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.DeTurck
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.FixedPointFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
  {K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
  {Φ : ℝ → M ≃ₘ⟮I, I⟯ M} {o : M}

open CovariantDerivativeAlong

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
-- BEGIN READER fixes_zero
theorem fixes_zero (ode : ∀ x, IsMIntegralCurve (fun s => Φ s x) K)
    (start : Φ 0 = Diffeomorph.refl I M ∞) (zero : K o = 0) (t : ℝ) :
    Φ t o = o := by
  have hi : Φ 0 o = o := by rw [start]; rfl
  have same := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (K.contMDiff.of_le (by norm_num)) (ode o) (isMIntegralCurve_const zero) hi
  exact congrFun same t
-- END READER fixes_zero

-- BEGIN READER linear_solution
theorem linear_solution (A : E →L[ℝ] E) {X : ℝ → E}
    (eqn : ∀ s, HasDerivAt X (A (X s)) s) (t : ℝ) :
    X t = NormedSpace.exp (t • A) (X 0) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let f := fun s : ℝ => NormedSpace.exp ((t - s) • A) (X s)
  have df (s : ℝ) : HasDerivAt f 0 s := by
    have h := (hasDerivAt_exp_smul_const A (t - s)).scomp s
      ((hasDerivAt_id' s).const_sub t)
    have h' := h.clm_apply (eqn s)
    simpa [f, Function.comp_def, mul_apply_eq_comp] using h'
  have h := is_const_of_deriv_eq_zero (fun s => (df s).differentiableAt)
    (fun s => (df s).deriv) t 0
  simpa [f] using h
-- END READER linear_solution

/-- Regard the differential as an endomorphism using the fixed point equality. -/
def differential (f : M ≃ₘ⟮I, I⟯ M) (h : f o = o) :
    TangentSpace I o →L[ℝ] TangentSpace I o :=
  h ▸ mfderiv I I f o

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] in
private theorem differential_apply (f : M ≃ₘ⟮I, I⟯ M) (h : f o = o) (v : TangentSpace I o) :
    (differential f h v : E) = (mfderiv I I f o v : E) := by
  unfold differential
  generalize mfderiv I I f o = A
  generalize f o = p at *
  subst p
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
private theorem smooth_vector
    (smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (fix : ∀ s, Φ s o = o) (v : TangentSpace I o) (t : ℝ) :
    DifferentiableAt ℝ (fun s => (mfderiv I I (Φ s) o v : E)) t := by
  have h := ContMDiffAt.mfderiv_apply (I := I) (I' := I)
    (J := 𝓘(ℝ, ℝ)) (J' := 𝓘(ℝ, ℝ))
    (f := fun s : ℝ => (Φ s : M → M)) (g := fun _ => o)
    (g₁ := id) (g₂ := fun _ => (v : E)) (x₀ := t) (m := 1) (n := ∞)
    (smooth (t, o)) contMDiffAt_const contMDiffAt_id contMDiffAt_const (by norm_num)
  apply (contMDiffAt_iff_contDiffAt.mp
    (show ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 _ t from ?_)).differentiableAt (by norm_num)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  symm
  simp only [id_eq]
  rw [inTangentCoordinates_eq _ _ _ (mem_chart_source H o)
    (show Φ s o ∈ (chartAt H (Φ t o)).source by rw [fix, fix]; exact mem_chart_source _ _)]
  change (tangentBundleCore I M).coordChange (achart H (Φ s o)) (achart H (Φ t o))
    (Φ s o) (mfderiv I I (Φ s) o
      ((tangentBundleCore I M).coordChange (achart H o) (achart H o) o v)) = _
  rw [show (tangentBundleCore I M).coordChange (achart H o) (achart H o) o v = v from
    (tangentBundleCore I M).coordChange_self (achart H o) o (mem_chart_source H o) v]
  have target (w : E) : (tangentBundleCore I M).coordChange
      (achart H (Φ s o)) (achart H (Φ t o)) (Φ s o) w = w := by
    rw [fix, fix]
    exact (tangentBundleCore I M).coordChange_self (achart H o) o (mem_chart_source H o) w
  exact target _

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
private theorem along_constant (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} (at_o : ∀ s, γ s = o) (V : ∀ s, TangentSpace I (γ s))
    (t : ℝ) (diff : DifferentiableAt ℝ (fun s => (V s : E)) t) :
    (covDerivAlong g γ V t : E) = deriv (fun s => (V s : E)) t := by
  have h : γ = fun _ => o := funext at_o
  subst γ
  exact covDerivAlong_const g o V t diff

private theorem at_one (g : SmoothRiemannianMetric I M)
    (ode : ∀ x, IsMIntegralCurve (fun s => Φ s x) K)
    (smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (fix : ∀ s, Φ s o = o) (v : TangentSpace I o) :
    HasDerivAt (fun s => (mfderiv I I (Φ s) o v : E))
      ((LeviCivita g) K o (mfderiv I I (Φ 1) o v) : E) 1 := by
  have neg : ∀ x : M, ∀ s ∈ Set.Ioo (0 : ℝ) 2,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun t => Φ t x) (Set.Ici 0) s
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) s).toContinuousLinearMap.smulRight
          (-((-K) (Φ s x)))) := by
    intro x s _
    rw [show -((-K) (Φ s x)) = K (Φ s x) from neg_neg _]
    exact (ode x s).hasMFDerivWithinAt
  have h := Variation.flow_cov_variation g (fun _ => -K) 2 Φ neg smooth.contMDiffOn
    1 (by norm_num) o v
  have diff := smooth_vector smooth fix v 1
  have eq := along_constant g fix (fun s => mfderiv I I (Φ s) o v) 1 diff
  rw [h] at eq
  have minus (x : M) (w : TangentSpace I x) :
      -((LeviCivita g) (-K) x w) = (LeviCivita g) K x w := by
    have hc := (LeviCivita g).isCovariantDerivativeOnUniv.smul_const (-1 : ℝ)
      (K.mdifferentiable x) (Set.mem_univ x)
    change -((LeviCivita g) (-(⇑K)) x w) = _
    rw [← neg_one_smul ℝ (⇑K), hc, neg_one_smul, neg_apply, neg_neg]
  have point (w : E) :
      ((LeviCivita g) K (Φ 1 o) w : E) = ((LeviCivita g) K o w : E) := by
    rw [fix]
  have value : deriv (fun s => (mfderiv I I (Φ s) o v : E)) 1 =
      ((LeviCivita g) K o (mfderiv I I (Φ 1) o v) : E) :=
    eq.symm.trans ((minus (Φ 1 o) (mfderiv I I (Φ 1) o v)).trans (point _))
  exact value ▸ diff.hasDerivAt

-- BEGIN READER variational
theorem variational (g : SmoothRiemannianMetric I M)
    (ode : ∀ x, IsMIntegralCurve (fun s => Φ s x) K)
    (smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (fix : ∀ s, Φ s o = o) (v : TangentSpace I o) (t : ℝ) :
    HasDerivAt (fun s => (differential (Φ s) (fix s) v : E))
      ((LeviCivita g) K o (differential (Φ t) (fix t) v) : E) t := by
  let Ψ : ℝ → M ≃ₘ⟮I, I⟯ M := fun s => Φ (s + (t - 1))
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Ψ p.1 p.2) :=
    smooth.comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)
  have h := at_one g (Φ := Ψ) (K := K) (fun x => (ode x).comp_add (t - 1))
    hΨ (fun s => fix _) v
  rw [show (1 : ℝ) = t - (t - 1) by ring] at h
  have hb := h.scomp t ((hasDerivAt_id' t).sub_const (t - 1))
  have he (s : ℝ) : Ψ (s - (t - 1)) = Φ s := by
    dsimp only [Ψ]
    rw [sub_add_cancel]
  have fun_eq : (fun s : ℝ => (differential (Φ s) (fix s) v : E)) =
      (fun s => (mfderiv I I (Ψ s) o v : E)) ∘ (fun s => s - (t - 1)) := by
    funext s
    change _ = (mfderiv I I (Ψ (s - (t - 1))) o v : E)
    rw [he, differential_apply]
  rw [← fun_eq, he] at hb
  have val_eq : (1 : ℝ) • ((LeviCivita g) K o (mfderiv I I (Φ t) o v) : E) =
      ((LeviCivita g) K o (differential (Φ t) (fix t) v) : E) := by
    exact (one_smul ℝ ((LeviCivita g) K o (mfderiv I I (Φ t) o v) : E)).trans
      (congrArg (fun w : E => ((LeviCivita g) K o w : E))
        (differential_apply (Φ t) (fix t) v).symm)
  exact val_eq ▸ hb
-- END READER variational

-- BEGIN READER differential_eq_exp
theorem differential_eq_exp (g : SmoothRiemannianMetric I M)
    (ode : ∀ x, IsMIntegralCurve (fun s => Φ s x) K)
    (smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (start : Φ 0 = Diffeomorph.refl I M ∞) (zero : K o = 0) (t : ℝ) :
    differential (Φ t) (fixes_zero ode start zero t) =
      NormedSpace.exp (t • (LeviCivita g) K o) := by
  let fix := fixes_zero ode start zero
  ext v
  have h := linear_solution (tangentLinearMapToModel ((LeviCivita g) K o))
    (X := fun s => (differential (Φ s) (fix s) v : E))
    (variational g ode smooth fix v) t
  have init : (differential (Φ 0) (fix 0) v : E) = v := by
    rw [differential_apply, start]
    change mfderiv I I (id : M → M) o v = v
    rw [mfderiv_id]
    rfl
  rw [init] at h
  exact h
-- END READER differential_eq_exp

-- BEGIN READER isometries_at_zero
theorem isometries_at_zero [SigmaCompactSpace M] (complete : RiemannianMetricComplete g)
    (kill : lieDerivMetric g K = 0) (zero : K o = 0) :
    ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M,
      (∀ x, IsMIntegralCurve (fun s => Φ s x) K) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      Φ 0 = Diffeomorph.refl I M ∞ ∧
      (∀ s t, Φ (s + t) = (Φ s).trans (Φ t)) ∧
      (∀ t, (Φ t).symm = Φ (-t)) ∧
      (∀ t, Diffeomorph.pullbackMetric g (Φ t) = g) ∧
      ∀ t, ∃ h : Φ t o = o,
        differential (Φ t) h = NormedSpace.exp (t • (LeviCivita g) K o) := by
  obtain ⟨Φ, ode, smooth, start, add, inv, iso, _⟩ :=
    KillingFlow.isometric_flow complete kill
  exact ⟨Φ, ode, smooth, start, add, inv, iso, fun t =>
    ⟨fixes_zero ode start zero t, differential_eq_exp g ode smooth start zero t⟩⟩
-- END READER isometries_at_zero

end RicciFlow.Geometry.FixedPointFlow
