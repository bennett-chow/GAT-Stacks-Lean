import Continuation.SignatureScalarHessian.CotangentScalar

/-! The original cotangent connection, including its zero value at nondifferentiable fields. -/
noncomputable section

open Bundle Manifold Set FiberBundle
open scoped Manifold Topology ContDiff


namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

def cotangentCovAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) := by
  classical
  by_cases hθ : MDiffAtCotangent θ x
  · exact TensorialAt.mkHom₂
      (Φ := fun X Y => cotangentScalar (cov.toFun) θ x X Y)
      x
      (fun Y _hY => cotangentScalar_tensorialAt_X θ x Y)
      (fun X _hX => cotangentScalar_tensorialAt_Y cov.isCovariantDerivativeOnUniv hθ X)
  · exact 0

lemma cotangentCovAt_apply_of_diff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hθ : MDiffAtCotangent θ x)
    {X Y : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cotangentCovAt cov θ x (X x) (Y x) = cotangentScalar (cov.toFun) θ x X Y := by
  classical
  unfold cotangentCovAt
  rw [dite_eq_left hθ]
  exact TensorialAt.mkHom₂_apply _ _ hX hY

@[simp] lemma cotangentCovAt_of_not_diff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hθ : ¬ MDiffAtCotangent θ x) :
    cotangentCovAt cov θ x = 0 := by
  classical
  unfold cotangentCovAt
  rw [dite_eq_right hθ]

def cotangentCovFun
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    (Π x : M, TangentSpace I x →L[ℝ] ℝ) →
      (Π x : M, TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)) :=
  fun θ x => cotangentCovAt cov θ x

@[simp] lemma cotangentCovFun_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) :
    cotangentCovFun cov θ x = cotangentCovAt cov θ x := rfl

lemma cotangentCovFun_isCovariantDerivativeOn
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    IsCovariantDerivativeOn (V := (fun x : M => TangentSpace I x →L[ℝ] ℝ))
      (E →L[ℝ] ℝ)
      (cotangentCovFun cov) Set.univ where
  add {θ θ'} {x} hθ hθ' _hx := by
    classical
    have hθ_cot : MDiffAtCotangent θ x := hθ
    have hθ'_cot : MDiffAtCotangent θ' x := hθ'
    have hsum_θ : MDiffAtCotangent (θ + θ') x := mdifferentiableAt_add_section hθ hθ'
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro y
    set X : Π x : M, TangentSpace I x := FiberBundle.extend E v
    set Y : Π x : M, TangentSpace I x := FiberBundle.extend E y
    have hX : MDiffAt (T% X) x := mdifferentiableAt_extend ..
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
    have hXx : X x = v := by simp [X]
    have hYx : Y x = y := by simp [Y]
    change (cotangentCovFun cov (θ + θ') x) v y =
      ((cotangentCovFun cov θ x) + (cotangentCovFun cov θ' x)) v y
    rw [add_apply, add_apply]
    change cotangentCovFun cov (θ + θ') x v y =
      cotangentCovFun cov θ x v y + cotangentCovFun cov θ' x v y
    rw [show v = X x from hXx.symm, show y = Y x from hYx.symm]
    rw [cotangentCovFun_apply, cotangentCovFun_apply, cotangentCovFun_apply]
    rw [cotangentCovAt_apply_of_diff cov hsum_θ hX hY,
        cotangentCovAt_apply_of_diff cov hθ_cot hX hY,
        cotangentCovAt_apply_of_diff cov hθ'_cot hX hY]
    change mvfderiv (I := I) (fun b => (θ + θ') b (Y b)) x (X x) -
        (θ + θ') x (cov.toFun Y x (X x)) =
      (mvfderiv (I := I) (fun b => θ b (Y b)) x (X x) -
        θ x (cov.toFun Y x (X x))) +
      (mvfderiv (I := I) (fun b => θ' b (Y b)) x (X x) -
        θ' x (cov.toFun Y x (X x)))
    have hpair_θ : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => θ b (Y b)) x :=
      mdifferentiableAt_pairing hθ_cot hY
    have hpair_θ' : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => θ' b (Y b)) x :=
      mdifferentiableAt_pairing hθ'_cot hY
    have hpair_eq : (fun b : M => (θ + θ') b (Y b)) =
        (fun b : M => θ b (Y b)) + (fun b : M => θ' b (Y b)) := by
      funext b
      change (θ + θ') b (Y b) = θ b (Y b) + θ' b (Y b)
      have : (θ + θ') b = θ b + θ' b := rfl
      rw [this, add_apply]
    have hext_add : mvfderiv (I := I) (fun b => (θ + θ') b (Y b)) x =
        mvfderiv (I := I) (fun b => θ b (Y b)) x +
        mvfderiv (I := I) (fun b => θ' b (Y b)) x := by
      rw [hpair_eq, mvfderiv_add hpair_θ hpair_θ']
    rw [hext_add, add_apply]
    have h_omega_add : (θ + θ') x (cov.toFun Y x (X x)) =
        θ x (cov.toFun Y x (X x)) + θ' x (cov.toFun Y x (X x)) := by
      have : (θ + θ') x = θ x + θ' x := rfl
      rw [this, add_apply]
    rw [h_omega_add]
    ring
  leibniz {θ g x} hθ hg _hx := by
    classical
    have hθ' : MDiffAtCotangent θ x := hθ
    have hsum_θ : MDiffAtCotangent (g • θ) x := hg.smul_section hθ
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro y
    set X : Π x : M, TangentSpace I x := FiberBundle.extend E v
    set Y : Π x : M, TangentSpace I x := FiberBundle.extend E y
    have hX : MDiffAt (T% X) x := mdifferentiableAt_extend ..
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
    have hXx : X x = v := by simp [X]
    have hYx : Y x = y := by simp [Y]
    rw [show v = X x from hXx.symm, show y = Y x from hYx.symm]
    rw [cotangentCovFun_apply, cotangentCovFun_apply]
    rw [cotangentCovAt_apply_of_diff cov hsum_θ hX hY]
    rw [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply,
        add_apply, smul_apply,
        smul_apply]
    rw [cotangentCovAt_apply_of_diff cov hθ' hX hY]
    change mvfderiv (I := I) (fun b => (g • θ) b (Y b)) x (X x) -
        (g • θ) x (cov.toFun Y x (X x)) =
      g x • (mvfderiv (I := I) (fun b => θ b (Y b)) x (X x) -
        θ x (cov.toFun Y x (X x))) +
      mvfderiv (I := I) g x (X x) • θ x (Y x)
    set h : M → ℝ := fun b => θ b (Y b) with hh_def
    have hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x := mdifferentiableAt_pairing hθ' hY
    have hg' : MDifferentiableAt I 𝓘(ℝ, ℝ) g x := hg
    have hpair_eq : (fun b : M => (g • θ) b (Y b)) = (fun b : M => g b * h b) := by
      funext b
      have : (g • θ) b = g b • θ b := rfl
      rw [this, smul_apply, smul_eq_mul]
    rw [hpair_eq, mvfderiv_mul_apply hg' hh]
    have h_g_omega_apply : (g • θ) x (cov.toFun Y x (X x)) =
        g x • θ x (cov.toFun Y x (X x)) := by
      have : (g • θ) x = g x • θ x := rfl
      rw [this, smul_apply]
    rw [h_g_omega_apply]
    have hhx : h x = θ x (Y x) := rfl
    rw [hhx]
    simp only [smul_eq_mul]
    ring

def cotangentCov
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    CovariantDerivative I (E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] ℝ) where
  toFun := cotangentCovFun cov
  isCovariantDerivativeOnUniv := cotangentCovFun_isCovariantDerivativeOn cov

@[simp] lemma cotangentCov_toFun
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    (cotangentCov cov).toFun = cotangentCovFun cov := rfl

theorem cotangentCov_dualPairing
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hθ : MDiffAtCotangent θ x)
    {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    mvfderiv (I := I) (fun b => θ b (Y b)) x v =
      ((cotangentCov cov).toFun θ x v) (Y x) + θ x (cov.toFun Y x v) := by
  classical
  set X : Π x : M, TangentSpace I x := FiberBundle.extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend ..
  have hXx : X x = v := by simp [X]
  rw [show v = X x from hXx.symm]
  rw [cotangentCov_toFun, cotangentCovFun_apply,
      cotangentCovAt_apply_of_diff cov hθ hX hY]
  change mvfderiv (I := I) (fun b => θ b (Y b)) x (X x) =
      cotangentScalar (cov.toFun) θ x X Y + θ x (cov.toFun Y x (X x))
  unfold cotangentScalar
  ring


end Connection
end Geometry
end DifferentialGeometry
