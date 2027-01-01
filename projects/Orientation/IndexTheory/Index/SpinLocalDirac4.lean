import IndexTheory.Index.SpinWeitzenbock4

/-!
# Local chiral Dirac operator structure

The actual local operator obeys a scalar Leibniz rule and reverses chirality.
Its principal symbol comes from the previously constructed Clifford-algebra
representation. The determinant curvature of an imaginary-valued connection
is proved imaginary by differentiation. No global bundle or Fredholm operator
is asserted by these local results.
-/

namespace IndexTheory.Index.Spin4

noncomputable section
open DifferentialGeometry.Geometry.Connection Filter
open scoped Matrix ComplexConjugate Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every infinitesimal spin-c connection coefficient preserves chirality. -/
theorem spinCMatrix_chirality (u : SpinCCoefficients) :
    chirality * spinCMatrix u = spinCMatrix u * chirality := by
  simp [spinCMatrix, spinLift, mul_add, add_mul,
    chirality_commutes_twoFormClifford]

theorem spinConnection_chirality (a : V → V →L[ℝ] SpinCCoefficients)
    (x X : V) (ψ : SpinorFiber) :
    spinConnection a x X (fiberChirality ψ) =
      fiberChirality (spinConnection a x X ψ) := by
  have h := congrArg (fun A : SpinMatrix => matrixAction A ψ)
    (spinCMatrix_chirality (a x X))
  simp only [matrixAction_mul, ContinuousLinearMap.comp_apply] at h
  exact h.symm

theorem fderiv_fiberChirality {s : V → SpinorFiber} {x : V}
    (hs : DifferentiableAt ℝ s x) (X : V) :
    fderiv ℝ (fun y => fiberChirality (s y)) x X =
      fiberChirality (fderiv ℝ s x X) := by
  have h := (matrixAction chirality).hasFDerivAt.comp x hs.hasFDerivAt
  change fderiv ℝ (matrixAction chirality ∘ s) x X = _
  rw [h.fderiv]
  rfl

/-- Covariant differentiation preserves the two actual chirality eigenspaces.
-/
theorem connectionFormCovDeriv_chirality
    (a : V → V →L[ℝ] SpinCCoefficients) {s : V → SpinorFiber} {x : V}
    (hs : DifferentiableAt ℝ s x) (X : V) :
    connectionFormCovDeriv (spinConnection a) (fun y => fiberChirality (s y)) X x =
      fiberChirality (connectionFormCovDeriv (spinConnection a) s X x) := by
  simp only [connectionFormCovDeriv, fderiv_fiberChirality hs,
    spinConnection_chirality, map_add]

theorem matrixAction_clifford_chirality (i : Fin 4) (ψ : SpinorFiber) :
    matrixAction (clifford i) (fiberChirality ψ) =
      -fiberChirality (matrixAction (clifford i) ψ) := by
  have h := congrArg (fun A : SpinMatrix => matrixAction A ψ) (chirality_anticomm i)
  simp only [matrixAction_mul, ContinuousLinearMap.comp_apply, matrixAction_apply,
    map_neg, LinearMap.neg_apply] at h
  simpa only [neg_neg, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    matrixAction_apply, fiberChirality] using congrArg Neg.neg h.symm

/-- The actual local Dirac expression interchanges the two chiralities. -/
theorem localFrameDirac_chirality (a : V → V →L[ℝ] SpinCCoefficients)
    (e : V → Fin 4 → V) {s : V → SpinorFiber} {x : V}
    (hs : DifferentiableAt ℝ s x) :
    localFrameDirac (spinConnection a) e (fun y => fiberChirality (s y)) x =
      -fiberChirality (localFrameDirac (spinConnection a) e s x) := by
  simp only [localFrameDirac, connectionFormCovDeriv_chirality a hs,
    matrixAction_clifford_chirality, Finset.sum_neg_distrib, map_sum]

/-- Scalar Leibniz rule for the spin connection, including complex functions.
-/
theorem connectionFormCovDeriv_smul (a : V → V →L[ℝ] SpinCCoefficients)
    {f : V → ℂ} {s : V → SpinorFiber} {x : V}
    (hf : DifferentiableAt ℝ f x) (hs : DifferentiableAt ℝ s x) (X : V) :
    connectionFormCovDeriv (spinConnection a) (fun y => f y • s y) X x =
      f x • connectionFormCovDeriv (spinConnection a) s X x +
        (fderiv ℝ f x X) • s x := by
  rw [connectionFormCovDeriv, fderiv_fun_smul hf hs]
  change f x • fderiv ℝ s x X + (fderiv ℝ f x X) • s x +
    matrixAction (spinCMatrix (a x X)) (f x • s x) = _
  rw [matrixAction_smul_spinor]
  simp only [connectionFormCovDeriv, smul_add]
  change _ = _ + f x • matrixAction (spinCMatrix (a x X)) (s x) + _
  abel

/-- The local Dirac principal symbol is Clifford multiplication by the
derivative covector, in the same moving frame as the local operator. -/
theorem localFrameDirac_leibniz (a : V → V →L[ℝ] SpinCCoefficients)
    (e : V → Fin 4 → V) {f : V → ℂ} {s : V → SpinorFiber} {x : V}
    (hf : DifferentiableAt ℝ f x) (hs : DifferentiableAt ℝ s x) :
    localFrameDirac (spinConnection a) e (fun y => f y • s y) x =
      f x • localFrameDirac (spinConnection a) e s x +
        matrixAction (symbolComplex (fun i => fderiv ℝ f x (e x i))) (s x) := by
  simp only [localFrameDirac, connectionFormCovDeriv_smul a hf hs,
    map_add, matrixAction_smul_spinor, Finset.sum_add_distrib,
    Finset.smul_sum, matrixAction_symbolComplex]

/-- Differentiating an imaginary-valued line connection preserves its
imaginary-valuedness in every derivative and tangent slot. -/
theorem fderiv_determinant_imaginary
    {α : V → V →L[ℝ] ℂ} {x : V} (hα : DifferentiableAt ℝ α x)
    (hunit : ∀ᶠ y in 𝓝 x, ∀ Z, star (α y Z) = -α y Z) (X Y : V) :
    star (fderiv ℝ α x X Y) = -fderiv ℝ α x X Y := by
  have heq : (fun y => star (α y Y)) =ᶠ[𝓝 x] (fun y => -α y Y) :=
    hunit.mono fun y hy => hy Y
  have hd := hα.hasFDerivAt.clm_apply (hasFDerivAt_const Y x)
  have hsame := (hd.star.congr_of_eventuallyEq heq.symm).unique hd.neg
  have hh := congrArg (fun L : V →L[ℝ] ℂ => L X) hsame
  simpa only [ContinuousLinearMap.comp_apply, add_apply, zero_apply,
    map_zero, zero_add, ContinuousLinearMap.flip_apply, neg_apply,
    ContinuousLinearEquiv.coe_coe, starL'_apply] using hh

/-- The determinant curvature of a unitary local connection is imaginary.
-/
theorem determinantCurvatureCoordinates_imaginary
    {α : V → V →L[ℝ] ℂ} {x : V} (hα : DifferentiableAt ℝ α x)
    (hunit : ∀ᶠ y in 𝓝 x, ∀ Z, star (α y Z) = -α y Z)
    (e : V → Fin 4 → V) (p : Fin 6) :
    star (determinantCurvatureCoordinates α e x p) =
      -determinantCurvatureCoordinates α e x p := by
  simp only [determinantCurvatureCoordinates, star_sub,
    fderiv_determinant_imaginary hα hunit, neg_sub_neg]
  abel

/-- The actual determinant-curvature producer supplies Hermiticity of the
Lichnerowicz potential; it is not an additional curvature reality assumption.
-/
theorem diracPotential_determinantCurvature_hermitian
    {α : V → V →L[ℝ] ℂ} {x : V} (hα : DifferentiableAt ℝ α x)
    (hunit : ∀ᶠ y in 𝓝 x, ∀ Z, star (α y Z) = -α y Z)
    (e : V → Fin 4 → V) (r : ℝ) :
    (diracPotential r (determinantCurvatureCoordinates α e x))ᴴ =
      diracPotential r (determinantCurvatureCoordinates α e x) :=
  diracPotential_hermitian r _ (determinantCurvatureCoordinates_imaginary hα hunit e)

/-- The local expression depends only on the section germ at the point. -/
theorem localFrameDirac_congr_of_eventuallyEq
    (B : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber) (e : V → Fin 4 → V)
    {s t : V → SpinorFiber} {x : V} (hst : s =ᶠ[𝓝 x] t) :
    localFrameDirac B e s x = localFrameDirac B e t x := by
  simp only [localFrameDirac, connectionFormCovDeriv, hst.fderiv_eq, hst.self_of_nhds]

/-- A positive section germ is sent to the genuine negative chirality fiber.
-/
theorem localFrameDirac_mem_negative (a : V → V →L[ℝ] SpinCCoefficients)
    (e : V → Fin 4 → V) {s : V → SpinorFiber} {x : V}
    (hs : DifferentiableAt ℝ s x) (hpos : ∀ᶠ y in 𝓝 x, s y ∈ positiveSpinors) :
    localFrameDirac (spinConnection a) e s x ∈ negativeSpinors := by
  have heq : (fun y => fiberChirality (s y)) =ᶠ[𝓝 x] s :=
    hpos.mono fun y hy => by
      simpa only [positiveSpinors, Module.End.mem_eigenspace_iff, one_smul] using hy
  have hd := localFrameDirac_chirality a e hs
  rw [localFrameDirac_congr_of_eventuallyEq _ _ heq] at hd
  rw [negativeSpinors, Module.End.mem_eigenspace_iff]
  simpa using congrArg Neg.neg hd.symm

/-- A negative section germ is sent to the genuine positive chirality fiber.
-/
theorem localFrameDirac_mem_positive (a : V → V →L[ℝ] SpinCCoefficients)
    (e : V → Fin 4 → V) {s : V → SpinorFiber} {x : V}
    (hs : DifferentiableAt ℝ s x) (hneg : ∀ᶠ y in 𝓝 x, s y ∈ negativeSpinors) :
    localFrameDirac (spinConnection a) e s x ∈ positiveSpinors := by
  have heq : (fun y => fiberChirality (s y)) =ᶠ[𝓝 x] (fun y => -s y) :=
    hneg.mono fun y hy => by
      simpa only [negativeSpinors, Module.End.mem_eigenspace_iff, neg_one_smul] using hy
  have hd := localFrameDirac_chirality a e hs
  rw [localFrameDirac_congr_of_eventuallyEq _ _ heq] at hd
  have hn : localFrameDirac (spinConnection a) e (fun y => -s y) x =
      -localFrameDirac (spinConnection a) e s x := by
    simp only [localFrameDirac, connectionFormCovDeriv, fderiv_fun_neg,
      neg_apply, map_neg, ← neg_add, Finset.sum_neg_distrib]
  rw [hn] at hd
  rw [positiveSpinors, Module.End.mem_eigenspace_iff]
  simpa using (neg_inj.mp hd).symm

/-- Real covector coordinates in a four-frame, regarded as a Euclidean
Clifford vector. -/
def frameCovector (e : Module.Basis (Fin 4) ℝ V) (ξ : V →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun i => ξ (e i))

theorem frameCovector_ne_zero (e : Module.Basis (Fin 4) ℝ V)
    {ξ : V →L[ℝ] ℝ} (hξ : ξ ≠ 0) : frameCovector e ξ ≠ 0 := by
  intro hv
  have hz (i : Fin 4) : ξ (e i) = 0 := by
    have hh := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) hv
    simpa only [frameCovector, WithLp.toLp_ofLp, PiLp.zero_apply] using hh
  apply hξ
  ext v
  change ξ v = 0
  calc
    ξ v = ξ (∑ i, e.repr v i • e i) := congrArg ξ (e.sum_repr v).symm
    _ = 0 := by
      rw [map_sum]
      simp only [map_smul, hz, smul_zero, Finset.sum_const_zero]

/-- Principal Clifford symbol for a real covector in a local four-frame. -/
def frameCliffordSymbol (e : Module.Basis (Fin 4) ℝ V) (ξ : V →L[ℝ] ℝ) :
    Module.End ℂ SpinorFiber :=
  fiberSymbol (frameCovector e ξ)

theorem frameCliffordSymbol_isUnit (e : Module.Basis (Fin 4) ℝ V)
    {ξ : V →L[ℝ] ℝ} (hξ : ξ ≠ 0) : IsUnit (frameCliffordSymbol e ξ) :=
  fiberSymbol_isUnit (frameCovector_ne_zero e hξ)

/-- Actual chiral ellipticity in any four-frame: a nonzero real covector
induces a complex-linear isomorphism between the rank-two eigenspaces. -/
def frameChiralSymbolEquiv (e : Module.Basis (Fin 4) ℝ V)
    (ξ : V →L[ℝ] ℝ) (hξ : ξ ≠ 0) : positiveSpinors ≃ₗ[ℂ] negativeSpinors :=
  chiralSymbolEquiv (frameCovector e ξ) (frameCovector_ne_zero e hξ)

/-- The principal symbol just proved invertible is the symbol of the actual
local operator, as witnessed by its real scalar Leibniz rule. -/
theorem localFrameDirac_leibniz_real
    (a : V → V →L[ℝ] SpinCCoefficients) (e : V → Fin 4 → V)
    (b : Module.Basis (Fin 4) ℝ V) {f : V → ℝ} {s : V → SpinorFiber} {x : V}
    (he : ∀ i, e x i = b i)
    (hf : DifferentiableAt ℝ f x) (hs : DifferentiableAt ℝ s x) :
    localFrameDirac (spinConnection a) e (fun y => f y • s y) x =
      f x • localFrameDirac (spinConnection a) e s x +
        frameCliffordSymbol b (fderiv ℝ f x) (s x) := by
  have hfc := Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have hfc' : DifferentiableAt ℝ (fun y => (f y : ℂ)) x := hfc.differentiableAt
  have hfun : (fun y => f y • s y) = (fun y => (f y : ℂ) • s y) := by
    funext y
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) (f y) (s y)
  rw [hfun, RCLike.real_smul_eq_coe_smul (K := ℂ),
    localFrameDirac_leibniz a e hfc' hs]
  congr 1
  have hcoord (i : Fin 4) : fderiv ℝ (fun y => (f y : ℂ)) x (e x i) =
      (fderiv ℝ f x (b i) : ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ f) x (e x i) = _
    rw [hfc.fderiv, he]
    rfl
  simp only [hcoord]
  rw [frameCliffordSymbol, fiberSymbol_eq]
  rfl

end
end IndexTheory.Index.Spin4
