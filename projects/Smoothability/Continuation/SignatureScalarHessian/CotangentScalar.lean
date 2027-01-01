import Continuation.SignatureNormalDensityJets.All

/-! Original cotangent pairing and tensorial scalar construction. -/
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

private local instance cotangentFiberBundle :
    FiberBundle (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ) :=
  inferInstance

private local instance cotangentVectorBundle :
    VectorBundle ℝ (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ) :=
  inferInstance

def MDiffAtCotangent
    (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) : Prop :=
  MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
    (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) b (θ b)) x

def cotangentScalar
    (cov : (Π x : M, TangentSpace I x) →
      (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x))
    (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M)
    (X Y : Π x : M, TangentSpace I x) : ℝ :=
  mvfderiv (I := I) (fun b => θ b (Y b)) x (X x) - θ x (cov Y x (X x))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma cotangentScalar_def
    (cov : (Π x : M, TangentSpace I x) →
      (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x))
    (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M)
    (X Y : Π x : M, TangentSpace I x) :
    cotangentScalar cov θ x X Y =
      mvfderiv (I := I) (fun b => θ b (Y b)) x (X x) - θ x (cov Y x (X x)) := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma mvfderiv_mul_apply
    {p q : M → ℝ} {x : M}
    (hp : MDifferentiableAt I 𝓘(ℝ, ℝ) p x) (hq : MDifferentiableAt I 𝓘(ℝ, ℝ) q x)
    (v : TangentSpace I x) :
    mvfderiv (I := I) (fun b => p b * q b) x v =
      p x * mvfderiv (I := I) q x v + q x * mvfderiv (I := I) p x v := by
  let mp : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) p x
  let mq : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) q x
  let mpq : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) (fun b : M => p b * q b) x
  have hLeib : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun b : M => p b * q b) x
      (p x • mq + q x • mp) := hp.hasMFDerivAt.mul hq.hasMFDerivAt
  have hmf : mpq = p x • mq + q x • mp := hLeib.mfderiv
  have hmf_v : mpq v = p x • mq v + q x • mp v := by
    have := congrArg (fun (L : TangentSpace I x →L[ℝ] ℝ) => L v) hmf
    simpa [add_apply, smul_apply] using this
  change mpq v = p x * mq v + q x * mp v
  rw [hmf_v]
  rw [smul_eq_mul, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
lemma mdifferentiableAt_pairing
    {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {Y : Π x : M, TangentSpace I x} {x : M}
    (hθ : MDiffAtCotangent θ x) (hY : MDiffAt (T% Y) x) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => θ b (Y b)) x := by
  have h : MDifferentiableAt I (I.prod 𝓘(ℝ, ℝ))
      (fun m => TotalSpace.mk' ℝ (E := fun _ : M => ℝ) m (θ m (Y m))) x :=
    MDifferentiableAt.clm_bundle_apply
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun _ : M => ℝ)
      (b := fun b : M => b)
      (ϕ := fun b => θ b) (v := fun b => Y b) hθ hY
  rw [mdifferentiableAt_totalSpace] at h
  exact h.2

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

omit [FiniteDimensional ℝ E] in
lemma cotangentScalar_tensorialAt_X
    (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (x : M) (Y : Π x : M, TangentSpace I x)
    :
    TensorialAt I E (cotangentScalar cov θ x · Y) x where
  smul {f X} _hf _hX := by
    classical
    unfold cotangentScalar
    have hfX : (f • X) x = f x • X x := rfl
    rw [hfX]
    rw [(mvfderiv (I := I) (fun b => θ b (Y b)) x).map_smul,
        ContinuousLinearMap.map_smul, map_smul]
    rw [smul_sub]
  add {X X'} _hX _hX' := by
    classical
    unfold cotangentScalar
    have hXX' : (X + X') x = X x + X' x := rfl
    rw [hXX', map_add, ContinuousLinearMap.map_add, map_add]
    abel

omit [FiniteDimensional ℝ E] in
lemma cotangentScalar_tensorialAt_Y
    (covOn : IsCovariantDerivativeOn (V := (TangentSpace I : M → Type _)) E
      (cov : (Π x : M, TangentSpace I x) →
        (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x))
      Set.univ)
    {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hθ : MDiffAtCotangent θ x)
    (X : Π x : M, TangentSpace I x)
    :
    TensorialAt I E (cotangentScalar cov θ x X ·) x where
  smul {g Y} hg hY := by
    classical
    set h : M → ℝ := fun b => θ b (Y b) with hh_def
    have hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x := mdifferentiableAt_pairing hθ hY
    have hg' : MDifferentiableAt I 𝓘(ℝ, ℝ) g x := hg
    have hfun : (fun b : M => θ b ((g • Y) b)) = (fun b : M => g b * h b) := by
      funext b
      have : (g • Y) b = g b • Y b := rfl
      rw [this, ContinuousLinearMap.map_smul, smul_eq_mul]
    change mvfderiv (I := I) (fun b => θ b ((g • Y) b)) x (X x) -
        θ x (cov (g • Y) x (X x)) =
      g x • (mvfderiv (I := I) h x (X x) - θ x (cov Y x (X x)))
    rw [hfun, mvfderiv_mul_apply hg' hh, covOn.leibniz hY hg (Set.mem_univ x)]
    rw [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]
    have hhx : h x = θ x (Y x) := rfl
    rw [hhx]
    change g x * mvfderiv (I := I) h x (X x) +
        θ x (Y x) * mvfderiv (I := I) g x (X x) -
        (g x • θ x (cov Y x (X x)) + θ x (mvfderiv (I := I) g x (X x) • Y x)) =
      g x • (mvfderiv (I := I) h x (X x) - θ x (cov Y x (X x)))
    rw [θ x |>.map_smul]
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  add {Y Y'} hY hY' := by
    classical
    change mvfderiv (I := I) (fun b => θ b ((Y + Y') b)) x (X x) -
        θ x (cov (Y + Y') x (X x)) =
      (mvfderiv (I := I) (fun b => θ b (Y b)) x (X x) - θ x (cov Y x (X x))) +
      (mvfderiv (I := I) (fun b => θ b (Y' b)) x (X x) - θ x (cov Y' x (X x)))
    have hadd_fun : (fun b : M => θ b ((Y + Y') b)) =
        (fun b : M => θ b (Y b)) + (fun b : M => θ b (Y' b)) := by
      funext b
      change θ b ((Y + Y') b) = θ b (Y b) + θ b (Y' b)
      have : (Y + Y') b = Y b + Y' b := rfl
      rw [this, ContinuousLinearMap.map_add]
    have h1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => θ b (Y b)) x :=
      mdifferentiableAt_pairing hθ hY
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => θ b (Y' b)) x :=
      mdifferentiableAt_pairing hθ hY'
    have hext_add : mvfderiv (I := I) (fun b => θ b ((Y + Y') b)) x =
        mvfderiv (I := I) (fun b => θ b (Y b)) x +
        mvfderiv (I := I) (fun b => θ b (Y' b)) x := by
      rw [hadd_fun, mvfderiv_add h1 h2]
    rw [hext_add, add_apply,
        covOn.add hY hY' (Set.mem_univ x), add_apply,
        ContinuousLinearMap.map_add]
    abel


end Connection
end Geometry
end DifferentialGeometry
