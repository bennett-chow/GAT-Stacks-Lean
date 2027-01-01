import Continuation.DiracGaugeTransform.GaugeTransform
import Continuation.DiracGaugeTrace.ScalarSource

/-! Actual scalar-germ differentiation with the same real and complex connection form. -/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Connection
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem scalar_germ_first
    {A : V → V →L[ℝ] E →L[ℝ] E} {D : V → V →L[ℝ] E →L[ℂ] E}
    {q : V → ℝ} {s : V → E} {x : V} (u : E)
    (hq : DifferentiableAt ℝ q x) (hs : s =ᶠ[𝓝 x] fun y => q y • u)
    (hD : ∀ X : V, (D x X).restrictScalars ℝ = A x X) (X : V) :
    connectionFormCovDeriv A s X x =
      ((fderiv ℝ q x X) • ContinuousLinearMap.id ℂ E + q x • D x X) u := by
  rw [connectionFormCovDeriv, hs.fderiv_eq, fderiv_smul_const hq u, hs.self_of_nhds,
    ← hD X]
  simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul]
  rfl

/-- The second connection derivative of a scalar germ is the action of its actual
complex coefficient matrix. The varying field is differentiated as part of that coefficient. -/
theorem connectionFormCovDeriv_scalar_germ_twice
    {A : V → V →L[ℝ] E →L[ℝ] E} {D : V → V →L[ℝ] E →L[ℂ] E}
    {q : V → ℝ} {Y : V → V} {s : V → E} {x : V} (u : E)
    (hq : ContDiffAt ℝ 2 q x) (hD : DifferentiableAt ℝ D x)
    (hY : DifferentiableAt ℝ Y x) (hs : s =ᶠ[𝓝 x] fun y => q y • u)
    (hreal : ∀ᶠ y in 𝓝 x, ∀ X : V, (D y X).restrictScalars ℝ = A y X) (X : V) :
    let U := fun y => (fderiv ℝ q y (Y y)) • ContinuousLinearMap.id ℂ E + q y • D y (Y y)
    connectionFormCovDeriv A (fun y => connectionFormCovDeriv A s (Y y) y) X x =
      (fderiv ℝ U x X + (D x X).comp (U x)) u := by
  dsimp only
  let U := fun y => (fderiv ℝ q y (Y y)) • ContinuousLinearMap.id ℂ E + q y • D y (Y y)
  have hq₁ : ContDiffAt ℝ 1 q x := hq.of_le (by norm_num)
  have hfirst : (fun y => connectionFormCovDeriv A s (Y y) y) =ᶠ[𝓝 x]
      fun y => U y u := by
    filter_upwards [hq₁.eventually (by norm_num), hs.eventually_nhds, hreal]
      with y hqy hsy hry
    exact scalar_germ_first u (hqy.differentiableAt (by norm_num)) hsy hry (Y y)
  have hq' : DifferentiableAt ℝ (fderiv ℝ q) x :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hU : DifferentiableAt ℝ U x :=
    ((hq'.clm_apply hY).smul (differentiableAt_const (c := ContinuousLinearMap.id ℂ E))).add
      ((hq.differentiableAt (by norm_num)).smul (hD.clm_apply hY))
  let ev : (E →L[ℂ] E) →L[ℝ] E :=
    ((ContinuousLinearMap.apply ℂ E u) : (E →L[ℂ] E) →L[ℂ] E).restrictScalars ℝ
  have hd : fderiv ℝ (fun y => U y u) x X = fderiv ℝ U x X u := by
    exact congrArg (fun T : V →L[ℝ] E => T X) (ev.hasFDerivAt.comp x hU.hasFDerivAt).fderiv
  have hv : connectionFormCovDeriv A s (Y x) x = U x u := hfirst.self_of_nhds
  rw [connectionFormCovDeriv, hfirst.fderiv_eq, hd, hv,
    ← hreal.self_of_nhds X]
  rfl


/-- For a scalar germ, a connection operator with a finite frame trace, arbitrary
first-order correction, and scalar potential retains only the quadratic connection term
under any continuous trace functional annihilating the identity and connection one-form. -/
theorem trace_scalar_germ_connection_operator
    {ι : Type*} [Fintype ι]
    (ℓ : (E →L[ℂ] E) →L[ℝ] ℂ) (hId : ℓ (ContinuousLinearMap.id ℂ E) = 0)
    {A : V → V →L[ℝ] E →L[ℝ] E} {D : V → V →L[ℝ] E →L[ℂ] E}
    {q : V → ℝ} {Y : ι → V → V} {s : E → V → E} {x : V}
    (hq : ContDiffAt ℝ 2 q x) (hD : DifferentiableAt ℝ D x)
    (hY : ∀ i, DifferentiableAt ℝ (Y i) x)
    (hs : ∀ u : E, s u =ᶠ[𝓝 x] fun y => q y • u)
    (hreal : ∀ᶠ y in 𝓝 x, ∀ X : V, (D y X).restrictScalars ℝ = A y X)
    (htrace : ∀ᶠ y in 𝓝 x, ∀ X : V, ℓ (D y X) = 0)
    (C : ι → V) (k : ℝ) (T : E →L[ℂ] E)
    (hT : ∀ u : E, T u =
      (∑ i, (connectionFormCovDeriv A
        (fun y => connectionFormCovDeriv A (s u) (Y i y) y) (Y i x) x -
          connectionFormCovDeriv A (s u) (C i) x)) - k • s u x) :
    ℓ T = q x • ∑ i, ℓ ((D x (Y i x)).comp (D x (Y i x))) := by
  classical
  let U := fun i y => (fderiv ℝ q y (Y i y)) • ContinuousLinearMap.id ℂ E + q y • D y (Y i y)
  have hOp : T = (∑ i, (fderiv ℝ (U i) x (Y i x) + (D x (Y i x)).comp (U i x) -
      ((fderiv ℝ q x (C i)) • ContinuousLinearMap.id ℂ E + q x • D x (C i)))) -
        (k * q x) • ContinuousLinearMap.id ℂ E := by
    apply ContinuousLinearMap.ext
    intro u
    rw [hT]
    simp only [sum_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    apply congrArg₂ (· - ·)
    · apply Finset.sum_congr rfl
      intro i _
      rw [connectionFormCovDeriv_scalar_germ_twice u hq hD (hY i) (hs u) hreal,
        scalar_germ_first u (hq.differentiableAt (by norm_num)) (hs u) hreal.self_of_nhds]
    · rw [(hs u).self_of_nhds, smul_smul]
  rw [hOp, map_sub, map_sum, map_smul, hId, smul_zero, sub_zero, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sub]
  have hcorr : ℓ ((fderiv ℝ q x (C i)) • ContinuousLinearMap.id ℂ E + q x • D x (C i)) = 0 := by
    rw [map_add, map_smul, map_smul, hId, htrace.self_of_nhds, smul_zero, smul_zero, add_zero]
  rw [hcorr, sub_zero]
  exact ContinuousLinearMap.scalar_oneForm_second_trace ℓ hId hD hq (hY i) htrace (Y i x)

end DifferentialGeometry.Geometry.Connection
