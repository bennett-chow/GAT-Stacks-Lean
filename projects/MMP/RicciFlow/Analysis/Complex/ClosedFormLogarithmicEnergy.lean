/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.LocalLogarithmicEnergy
import DifferentialGeometry.Tensor.Exterior.Leibniz
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.QuadraticDiscriminant

/-!
Native smooth closed-form weighted Green identities and logarithmic energy.
The wedge, exterior derivative and complex orientation are the actual native ones.
-/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Topology
namespace DifferentialGeometry.ComplexDifferential.ClosedForm

/-- The complex-oriented real frame, in the order e₀, Je₀, e₁, Je₁, ... . -/
def realFrame (n k : ℕ) (hk : k = 2 * (n + 1)) (j : Fin k) : Model (n + 1) :=
  let i : Fin (n + 1) := ⟨j.val / 2, by omega⟩
  if j.val % 2 = 0 then basisVector (n + 1) i
  else complexJ (n + 1) (basisVector (n + 1) i)

/-- Literal evaluation of a native top form in the fixed complex orientation. -/
def topCoeff {n k : ℕ} (hk : k = 2 * (n + 1)) (α : RealForm (n + 1) k) : ℝ :=
  α (realFrame n k hk)

/-- The actual real differential as a native alternating one-form. -/
def realD {n : ℕ} (u : Model (n + 1) → ℝ) (x : Model (n + 1)) : RealForm (n + 1) 1 :=
  ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ) (0 : Fin 1)
    (fderiv ℝ u x)

/-- Actual wedge evaluation against a real degree-2n form. -/
def weightedTrace {n : ℕ} (T : RealForm (n + 1) (2 * n))
    (α : RealForm (n + 1) 2) : ℝ := topCoeff (by omega) (α ∧[ℝ] T)

/-- The dual positive cone of real J-invariant semipositive two-forms.
J-invariance of T records its bidimension (1,1); no Green/energy conclusion is a field. -/
def PositiveWeight {n : ℕ} (T : RealForm (n + 1) (2 * n)) : Prop :=
  T.compContinuousLinearMap (complexJ (n + 1)) = T ∧
  ∀ α : RealForm (n + 1) 2,
    α.compContinuousLinearMap (complexJ (n + 1)) = α →
    (∀ v, 0 ≤ α ![v, complexJ (n + 1) v]) → 0 ≤ weightedTrace T α

/-- A bilinear covector pairing obtained by native wedge, with the factor 2 fixed. -/
def weightedPair {n : ℕ} (T : RealForm (n + 1) (2 * n))
    (p q : Model (n + 1) →L[ℝ] ℝ) : ℝ :=
  2 * weightedTrace T
    ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ) (0 : Fin 1) p) ∧[ℝ]
      dCMap (n + 1) q)

/-- The actual covector energy against the native variable form. -/
def weightedEnergy {n : ℕ} (T : Model (n + 1) → RealForm (n + 1) (2 * n))
    (u : Model (n + 1) → ℝ) (x : Model (n + 1)) : ℝ :=
  weightedPair (T x) (fderiv ℝ u x) (fderiv ℝ u x)

/-- The native bilinear gradient pairing against the variable form. -/
def weightedCross {n : ℕ} (T : Model (n + 1) → RealForm (n + 1) (2 * n))
    (u v : Model (n + 1) → ℝ) (x : Model (n + 1)) : ℝ :=
  weightedPair (T x) (fderiv ℝ u x) (fderiv ℝ v x)

/-- The positive logarithmic curvature-remainder mass against the form. -/
def positiveMass {n : ℕ} (T : Model (n + 1) → RealForm (n + 1) (2 * n))
    (χ : Model (n + 1) → ℝ) (f : Model (n + 1) → ℂ)
    (ψ : Model (n + 1) → ℝ) (ε : ℝ) (x : Model (n + 1)) : ℝ :=
  χ x ^ 2 * |logPotential f ψ ε x| * weightedTrace (T x) (regularizedCurvature f ψ ε x)

/-- The absolute smooth-curvature mass against the form. -/
def curvatureMass {n : ℕ} (T : Model (n + 1) → RealForm (n + 1) (2 * n))
    (χ : Model (n + 1) → ℝ) (f : Model (n + 1) → ℂ)
    (ψ : Model (n + 1) → ℝ) (ε : ℝ) (x : Model (n + 1)) : ℝ :=
  χ x ^ 2 * |logPotential f ψ ε x| * |weightedTrace (T x) (ddC ψ x)|

/-- The cutoff covector energy weighted by the squared logarithm. -/
def cutoffMass {n : ℕ} (T : Model (n + 1) → RealForm (n + 1) (2 * n))
    (χ : Model (n + 1) → ℝ) (f : Model (n + 1) → ℂ)
    (ψ : Model (n + 1) → ℝ) (ε : ℝ) (x : Model (n + 1)) : ℝ :=
  logPotential f ψ ε x ^ 2 * weightedEnergy T χ x


private theorem local_contDiff_of_tsupport {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {u : Model n → F} (hu : ContDiffOn ℝ ∞ u Ω)
    (hs : tsupport u ⊆ Ω) : ContDiff ℝ ∞ u := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport u
  · exact hu.contDiffAt (hΩ.mem_nhds (hs hx))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hx)

private theorem integral_fderiv_compact {n : ℕ} {u : Model n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (v : Model n) :
    Integrable (fun x => fderiv ℝ u x v) ∧ (∫ x, fderiv ℝ u x v) = 0 := by
  have hd : ContDiff ℝ ∞ (fun x => fderiv ℝ u x v) :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hi : Integrable (fun x => fderiv ℝ u x v) :=
    hd.continuous.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  refine ⟨hi, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : Model n => (1 : ℝ)) (g := u) (v := v)
    (by simp)
    (by simpa using hi) (by simpa using hu.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hu.differentiable (by simp) x)
  simpa using h

/-- Compact Euclidean Stokes for an actual native form, with only local smoothness. -/
theorem compact_stokes {n : ℕ} {Ω : Set (Model (n + 1))} (hΩ : IsOpen Ω)
    {β : Model (n + 1) → RealForm (n + 1) (2 * n + 1)}
    (hβ : ContDiffOn ℝ ∞ β Ω) (hc : HasCompactSupport β) (hs : tsupport β ⊆ Ω) :
    Integrable (fun x => topCoeff (by omega) (_root_.extDeriv β x)) ∧
    (∫ x, topCoeff (by omega) (_root_.extDeriv β x)) = 0 := by
  have hbg : ContDiff ℝ ∞ β := local_contDiff_of_tsupport hΩ hβ hs
  let v : Fin (2 * n + 1 + 1) → Model (n + 1) := realFrame n _ (by omega)
  let c (j : Fin (2 * n + 1 + 1)) (x : Model (n + 1)) := β x (j.removeNth v)
  have hcS (j : Fin (2 * n + 1 + 1)) : ContDiff ℝ ∞ (c j) :=
    (ContinuousAlternatingMap.apply ℝ (Model (n + 1)) ℝ (j.removeNth v)).contDiff.comp hbg
  have hcC (j : Fin (2 * n + 1 + 1)) : HasCompactSupport (c j) := by
    change HasCompactSupport ((fun α : RealForm (n + 1) (2 * n + 1) =>
      α (j.removeNth v)) ∘ β)
    exact hc.comp_left (by simp)
  have hi (j : Fin (2 * n + 1 + 1)) := integral_fderiv_compact (hcS j) (hcC j) (v j)
  have he (x : Model (n + 1)) : topCoeff (by omega) (_root_.extDeriv β x) =
      ∑ j, (-1 : ℝ) ^ j.val * fderiv ℝ (c j) x (v j) := by
    rw [topCoeff, extDeriv_apply (hbg.differentiable (by simp) x)]
    simp [c, v]
  have his (j : Fin (2 * n + 1 + 1)) :
      Integrable (fun x => (-1 : ℝ) ^ j.val * fderiv ℝ (c j) x (v j)) :=
    (hi j).1.const_mul _
  constructor
  · simp_rw [he]
    exact integrable_finsetSum _ (fun j _ => his j)
  · simp_rw [he]
    rw [integral_finsetSum _ (fun j _ => his j)]
    simp_rw [integral_const_mul, fun j => (hi j).2, mul_zero]
    simp

private theorem det_complexJ (n : ℕ) : LinearMap.det (complexJ n).toLinearMap = 1 := by
  let J := (complexJ n).toLinearMap
  have hJ2 : J.comp J = -LinearMap.id := by
    ext x : 1
    exact complexJ_complexJ n x
  have hJ4 : (J.comp J).comp (J.comp J) = LinearMap.id := by
    rw [hJ2]
    ext x : 1
    simp
  have hd4 := congrArg LinearMap.det hJ4
  have he4 : LinearMap.det J ^ 4 = 1 := by
    simpa only [LinearMap.det_comp, LinearMap.det_id, pow_succ, pow_zero, mul_one,
      mul_assoc, one_mul] using hd4
  let K : Model n →ₗ[ℝ] Model n := LinearMap.id + J
  have hK2 : K.comp K = (2 : ℝ) • J := by
    ext x : 1
    change x + J x + J (x + J x) = (2 : ℝ) • J x
    rw [map_add, show J (J x) = -x from complexJ_complexJ n x]
    simp only [two_smul]
    abel
  have hdK := congrArg LinearMap.det hK2
  rw [LinearMap.det_comp, LinearMap.det_smul] at hdK
  have hnonneg : 0 ≤ LinearMap.det J := by
    have hp : 0 < (2 : ℝ) ^ Module.finrank ℝ (Model n) := by positivity
    exact nonneg_of_mul_nonneg_right (hdK ▸ mul_self_nonneg (LinearMap.det K)) hp
  exact (pow_eq_one_iff_of_nonneg hnonneg (by decide : (4 : ℕ) ≠ 0)).mp he4

private theorem topCoeff_comp_complexJ {n k : ℕ} (hk : k = 2 * (n + 1))
    (α : RealForm (n + 1) k) :
    topCoeff hk (α.compContinuousLinearMap (complexJ (n + 1))) = topCoeff hk α := by
  classical
  have hd : Module.finrank ℝ (Model (n + 1)) = k := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    omega
  let b : Module.Basis (Fin k) ℝ (Model (n + 1)) :=
    (Module.finBasis ℝ (Model (n + 1))).reindex (finCongr hd)
  have he (v : Fin k → Model (n + 1)) : α v = α b * b.det v := by
    have h := DFunLike.congr_fun (α.toAlternatingMap.eq_smul_basis_det b) v
    simpa using h
  change α ((complexJ (n + 1)) ∘ realFrame n k hk) = α (realFrame n k hk)
  calc
    _ = α b * b.det ((complexJ (n + 1)).toLinearMap ∘ realFrame n k hk) := he _
    _ = α b * b.det (realFrame n k hk) := by
      rw [b.det_comp, det_complexJ, one_mul]
    _ = _ := (he _).symm

private theorem wedge_one_apply {n : ℕ} (α β : RealForm n 1) (u v : Model n) :
    (α ∧[ℝ] β) ![u, v] = α ![u] * β ![v] - α ![v] * β ![u] := by
  classical
  have hp : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply, hp]
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [Finset.sum_insert (by simpa using hn :
    (1 : Equiv.Perm (Fin 2)) ∉
      ({Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2)))), Finset.sum_singleton]
  simp only [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe]
  simp only [Nat.factorial_one, mul_one, Nat.cast_one, inv_one, Nat.reduceAdd,
    Equiv.Perm.sign_one, Equiv.Perm.coe_one, id_eq, one_smul, Fin.isValue,
    Equiv.Perm.sign_swap', zero_ne_one, ↓reduceIte, Units.neg_smul, smul_eq_mul, one_mul]
  change tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) ![u, v] -
    tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) (![u, v] ∘ Equiv.swap 0 1) = _
  rw [tensorProductMap_apply, tensorProductMap_apply]
  have h0 : ![u, v] ∘ Fin.castAdd 1 = ![u] := by ext i; fin_cases i; rfl
  have h1 : ![u, v] ∘ Fin.natAdd 1 = ![v] := by ext i; fin_cases i; rfl
  have h2 : (![u, v] ∘ Equiv.swap 0 1) ∘ Fin.castAdd 1 = ![v] := by
    ext i; fin_cases i; simp
  have h3 : (![u, v] ∘ Equiv.swap 0 1) ∘ Fin.natAdd 1 = ![u] := by
    ext i; fin_cases i; simp
  rw [h0, h1, h2, h3]
  rfl

/-- Pullback by the complex structure preserves top-degree wedge evaluation. -/
theorem weightedTrace_comp_complexJ {n : ℕ} {T : RealForm (n + 1) (2 * n)}
    (hT : T.compContinuousLinearMap (complexJ (n + 1)) = T)
    (α : RealForm (n + 1) 2) :
    weightedTrace T (α.compContinuousLinearMap (complexJ (n + 1))) = weightedTrace T α := by
  have h := topCoeff_comp_complexJ (n := n) (by omega) (α ∧[ℝ] T)
  rw [DifferentialGeometry.DifferentialForm.wedge_product_compContinuousLinearMap, hT] at h
  exact h

private theorem dCMap_eval {n : ℕ} (p : Model n →L[ℝ] ℝ) (v : Fin 1 → Model n) :
    dCMap n p v = -p (complexJ n (v 0)) / 2 := by
  simp [dCMap, ofSubsingletonLIE, ContinuousLinearMap.compL, ContinuousLinearMap.flip]
  ring

private theorem pair_form_apply {n : ℕ} (p q : Model n →L[ℝ] ℝ) (u v : Model n) :
    ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) p) ∧[ℝ]
      dCMap n q) ![u, v] = (-p u * q (complexJ n v) + p v * q (complexJ n u)) / 2 := by
  rw [wedge_one_apply]
  have he (w : Model n) :
      (ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) p) ![w] = p w := rfl
  rw [he, he, dCMap_eval, dCMap_eval]
  simp only [Matrix.cons_val_zero]
  ring

private theorem pair_form_compJ {n : ℕ} (p q : Model n →L[ℝ] ℝ) :
    ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) p) ∧[ℝ]
      dCMap n q).compContinuousLinearMap (complexJ n) =
    ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) q) ∧[ℝ]
      dCMap n p) := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, compContinuousLinearMap_apply]
  have hj : ((complexJ n) ∘ ![v 0, v 1]) =
      ![complexJ n (v 0), complexJ n (v 1)] := by ext i; fin_cases i <;> rfl
  rw [hj]
  change ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) p) ∧[ℝ]
    dCMap n q) ![complexJ n (v 0), complexJ n (v 1)] = _
  rw [pair_form_apply, pair_form_apply, complexJ_complexJ, complexJ_complexJ]
  simp only [map_neg]
  ring

/-- The actual wedge pairing is symmetric for a J-invariant weight. -/
theorem weightedPair_symm {n : ℕ} {T : RealForm (n + 1) (2 * n)}
    (hT : T.compContinuousLinearMap (complexJ (n + 1)) = T)
    (p q : Model (n + 1) →L[ℝ] ℝ) : weightedPair T p q = weightedPair T q p := by
  unfold weightedPair
  rw [← pair_form_compJ, weightedTrace_comp_complexJ hT]

/-- Semipositivity of the native form weight yields nonnegative covector energy. -/
theorem weightedPair_nonneg {n : ℕ} {T : RealForm (n + 1) (2 * n)}
    (hT : PositiveWeight T) (p : Model (n + 1) →L[ℝ] ℝ) : 0 ≤ weightedPair T p p := by
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  apply hT.2 _ (pair_form_compJ p p)
  intro v
  rw [pair_form_apply, complexJ_complexJ, map_neg]
  nlinarith [sq_nonneg (p v), sq_nonneg (p (complexJ (n + 1) v))]

/-- Linearity in the traced two-form. -/
theorem weightedTrace_add {n : ℕ} (T : RealForm (n + 1) (2 * n))
    (α β : RealForm (n + 1) 2) :
    weightedTrace T (α + β) = weightedTrace T α + weightedTrace T β := by
  simp [weightedTrace, topCoeff, add_wedge]

/-- Homogeneity in the traced two-form. -/
theorem weightedTrace_smul {n : ℕ} (T : RealForm (n + 1) (2 * n))
    (a : ℝ) (α : RealForm (n + 1) 2) :
    weightedTrace T (a • α) = a * weightedTrace T α := by
  simp [weightedTrace, topCoeff, smul_wedge]

/-- Additivity in the first covector. -/
theorem weightedPair_add_left {n : ℕ} (T : RealForm (n + 1) (2 * n))
    (p q r : Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (p + q) r = weightedPair T p r + weightedPair T q r := by
  simp [weightedPair, map_add, add_wedge, weightedTrace_add, mul_add]

/-- Homogeneity in the first covector. -/
theorem weightedPair_smul_left {n : ℕ} (T : RealForm (n + 1) (2 * n))
    (a : ℝ) (p q : Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (a • p) q = a * weightedPair T p q := by
  simp [weightedPair, map_smul, smul_wedge, weightedTrace_smul, mul_left_comm]

/-- Additivity in the second covector. -/
theorem weightedPair_add_right {n : ℕ} (T : RealForm (n + 1) (2 * n))
    (p q r : Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T p (q + r) = weightedPair T p q + weightedPair T p r := by
  simp [weightedPair, map_add, wedge_add, weightedTrace_add, mul_add]

/-- Homogeneity in the second covector. -/
theorem weightedPair_smul_right {n : ℕ} (T : RealForm (n + 1) (2 * n))
    (a : ℝ) (p q : Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T p (a • q) = a * weightedPair T p q := by
  simp [weightedPair, map_smul, wedge_smul, weightedTrace_smul, mul_left_comm]

/-- Cauchy–Schwarz for the actual, possibly degenerate positive wedge pairing. -/
theorem weightedPair_sq_le {n : ℕ} {T : RealForm (n + 1) (2 * n)}
    (hT : PositiveWeight T) (p q : Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T p q ^ 2 ≤ weightedPair T p p * weightedPair T q q := by
  have h (t : ℝ) : 0 ≤ weightedPair T q q * (t * t) +
      (2 * weightedPair T p q) * t + weightedPair T p p := by
    have h := weightedPair_nonneg hT (p + t • q)
    rw [weightedPair_add_left, weightedPair_add_right, weightedPair_smul_right,
      weightedPair_smul_left, weightedPair_add_right, weightedPair_smul_right,
      weightedPair_symm hT.1 q p] at h
    nlinarith
  have hdisc := discrim_le_zero h
  unfold discrim at hdisc
  nlinarith

private theorem compact_stokes_degree {n k : ℕ} (hk : k + 1 = 2 * (n + 1))
    {Ω : Set (Model (n + 1))} (hΩ : IsOpen Ω)
    {β : Model (n + 1) → RealForm (n + 1) k}
    (hβ : ContDiffOn ℝ ∞ β Ω) (hc : HasCompactSupport β) (hs : tsupport β ⊆ Ω) :
    Integrable (fun x => topCoeff hk (_root_.extDeriv β x)) ∧
    (∫ x, topCoeff hk (_root_.extDeriv β x)) = 0 := by
  have h : k = 2 * n + 1 := by omega
  subst k
  exact compact_stokes hΩ hβ hc hs

private theorem topCoeff_reindex {n k l : ℕ} (h : k = l)
    (hl : l = 2 * (n + 1)) (α : RealForm (n + 1) k) :
    topCoeff hl (domDomCongr (finCongr h) α) = topCoeff (h.trans hl) α := by
  subst l
  rfl

private theorem extDeriv_smul_one {n : ℕ} {a : Model n → ℝ}
    {η : Model n → RealForm n 1} {x : Model n}
    (ha : DifferentiableAt ℝ a x) (hη : DifferentiableAt ℝ η x) :
    _root_.extDeriv (fun y => a y • η y) x =
      ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1)
        (fderiv ℝ a x)) ∧[ℝ] η x) + a x • _root_.extDeriv η x := by
  have hr (p : Model n →L[ℝ] ℝ) (α : RealForm n 1) :
      alternatizeUncurryFin (p.smulRight α) =
      (ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) p) ∧[ℝ] α := by
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, alternatizeUncurryFin_apply, wedge_one_apply]
    have he (w : Model n) :
        (ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) p) ![w] = p w := rfl
    rw [he, he]
    have hr1 : Fin.removeNth (1 : Fin 2) ![v 0, v 1] = ![v 0] := by
      ext i; fin_cases i; rfl
    simp [hr1, sub_eq_add_neg]
  rw [_root_.extDeriv, fderiv_fun_smul ha hη, alternatizeUncurryFin_add,
    alternatizeUncurryFin_smul, hr]
  exact add_comm _ _

private theorem closed_wedge_derivative {n : ℕ}
    {η : Model (n + 1) → RealForm (n + 1) 1}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)} {x : Model (n + 1)}
    (hη : DifferentiableAt ℝ η x) (hT : DifferentiableAt ℝ T x)
    (hc : _root_.extDeriv T x = 0) :
    topCoeff (by omega) (_root_.extDeriv (fun y => η y ∧[ℝ] T y) x) =
      weightedTrace (T x) (_root_.extDeriv η x) := by
  have h := _root_.DifferentialForm.extDeriv_wedge_at η T hη hT
  rw [hc] at h
  have hh := congrArg (topCoeff (n := n) (by omega)) h
  simpa only [Fin.finAddFlipAssoc, ← wedge_productL_apply, _root_.map_zero, smul_zero,
    add_zero, topCoeff_reindex, weightedTrace] using hh

private theorem contDiffOn_wedge {n k l : ℕ} {Ω : Set (Model n)}
    {a : Model n → RealForm n k} {b : Model n → RealForm n l}
    (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω) :
    ContDiffOn ℝ ∞ (fun x => a x ∧[ℝ] b x) Ω :=
  (isBoundedBilinearMap_wedgeProduct (ContinuousLinearMap.mul ℝ ℝ)).contDiff
    |>.comp₂_contDiffOn ha hb

private theorem local_fderiv_contDiff {n : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {u : Model n → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) :
    ContDiffOn ℝ ∞ (fderiv ℝ u) Ω := by
  intro x hx
  exact ((hu.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (by simp)).contDiffWithinAt

private theorem contDiffOn_weightedTrace {n : ℕ} {Ω : Set (Model (n + 1))}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    {α : Model (n + 1) → RealForm (n + 1) 2}
    (hT : ContDiffOn ℝ ∞ T Ω) (hα : ContDiffOn ℝ ∞ α Ω) :
    ContDiffOn ℝ ∞ (fun x => weightedTrace (T x) (α x)) Ω :=
  (ContinuousAlternatingMap.apply ℝ (Model (n + 1)) ℝ
    (realFrame n _ (by omega))).contDiff.comp_contDiffOn (contDiffOn_wedge hα hT)

private theorem contDiffOn_weightedPair {n : ℕ} {Ω : Set (Model (n + 1))}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    {p q : Model (n + 1) → (Model (n + 1) →L[ℝ] ℝ)}
    (hT : ContDiffOn ℝ ∞ T Ω) (hp : ContDiffOn ℝ ∞ p Ω)
    (hq : ContDiffOn ℝ ∞ q Ω) :
    ContDiffOn ℝ ∞ (fun x => weightedPair (T x) (p x) (q x)) Ω := by
  apply contDiffOn_const.mul
  apply contDiffOn_weightedTrace hT
  apply contDiffOn_wedge
  · exact (ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearMap.contDiff.comp_contDiffOn hp
  · exact (dCMap (n + 1)).contDiff.comp_contDiffOn hq

private theorem local_continuous_of_tsupport {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {u : Model n → ℝ} (hu : ContinuousOn u Ω)
    (hs : tsupport u ⊆ Ω) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport u
  · exact (hu x (hs hx)).continuousAt (hΩ.mem_nhds (hs hx))
  · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hx).symm

private theorem compact_mul_integrable {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {χ u : Model n → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (hu : ContinuousOn u Ω) :
    Integrable (fun x => χ x * u x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact local_continuous_of_tsupport hΩ (hχ.continuousOn.mul hu)
      (tsupport_mul_subset_left.trans hs)
  · exact hc.mul_right

private theorem weighted_green_integrand {n : ℕ} {Ω : Set (Model (n + 1))}
    (hΩ : IsOpen Ω) {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    (hT : ContDiffOn ℝ ∞ T Ω) (hdT : ∀ x ∈ Ω, _root_.extDeriv T x = 0)
    {u χ : Model (n + 1) → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hχ : ContDiff ℝ ∞ χ) {x : Model (n + 1)} (hx : x ∈ Ω) :
    topCoeff (by omega) (_root_.extDeriv
      (fun y => ((χ y ^ 2 * u y) • dC u y) ∧[ℝ] T y) x) =
      χ x ^ 2 * weightedEnergy T u x / 2 +
      χ x * u x * weightedCross T χ u x +
      χ x ^ 2 * u x * weightedTrace (T x) (ddC u x) := by
  have huA := hu.contDiffAt (hΩ.mem_nhds hx)
  have hdA := (contDiffOn_dC hΩ hu).contDiffAt (hΩ.mem_nhds hx)
  have haA : ContDiffAt ℝ ∞ (fun y => χ y ^ 2 * u y) x :=
    (hχ.contDiffAt.pow 2).mul huA
  have hη : DifferentiableAt ℝ (fun y => (χ y ^ 2 * u y) • dC u y) x :=
    (haA.smul hdA).differentiableAt (by simp)
  rw [closed_wedge_derivative hη
      ((hT.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)) (hdT x hx),
    extDeriv_smul_one (haA.differentiableAt (by simp)) (hdA.differentiableAt (by simp)),
    ← ddC_eq_extDeriv huA, weightedTrace_add, weightedTrace_smul]
  have hpow : DifferentiableAt ℝ (fun y => χ y ^ 2) x :=
    (hχ.differentiable (by simp) x).pow 2
  have hda : fderiv ℝ (fun y => χ y ^ 2 * u y) x =
      (2 * χ x * u x) • fderiv ℝ χ x + χ x ^ 2 • fderiv ℝ u x := by
    rw [fderiv_fun_mul hpow (huA.differentiableAt (by simp)),
      fderiv_fun_pow 2 (hχ.differentiable (by simp) x)]
    simp only [Nat.reduceSub, pow_one, smul_smul]
    module
  have he : weightedTrace (T x)
      ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ) (0 : Fin 1)
        (fderiv ℝ (fun y => χ y ^ 2 * u y) x)) ∧[ℝ] dC u x) =
      weightedPair (T x) (fderiv ℝ (fun y => χ y ^ 2 * u y) x) (fderiv ℝ u x) / 2 := by
    unfold weightedPair dC
    ring
  rw [he, hda, weightedPair_add_left, weightedPair_smul_left, weightedPair_smul_left]
  unfold weightedEnergy weightedCross
  ring

/-- Green's identity for a genuinely variable closed weight, with compact local cutoff. -/
theorem weighted_green {n : ℕ} {Ω : Set (Model (n + 1))} (hΩ : IsOpen Ω)
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    (hT : ContDiffOn ℝ ∞ T Ω) (hdT : ∀ x ∈ Ω, _root_.extDeriv T x = 0)
    {u χ : Model (n + 1) → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    Integrable (fun x => χ x ^ 2 * weightedEnergy T u x) ∧
    Integrable (fun x => χ x * u x * weightedCross T χ u x) ∧
    Integrable (fun x => χ x ^ 2 * u x * weightedTrace (T x) (ddC u x)) ∧
    (∫ x, χ x ^ 2 * weightedEnergy T u x) =
      -2 * (∫ x, χ x * u x * weightedCross T χ u x) -
      2 * (∫ x, χ x ^ 2 * u x * weightedTrace (T x) (ddC u x)) := by
  have hdu := local_fderiv_contDiff hΩ hu
  have hdχ := (hχ.fderiv_right (m := ∞) (by simp)).contDiffOn (s := Ω)
  have hE := (contDiffOn_weightedPair hT hdu hdu).continuousOn
  have hC := (contDiffOn_weightedPair hT hdχ hdu).continuousOn
  have hR := (contDiffOn_weightedTrace hT (contDiffOn_ddC hΩ hu)).continuousOn
  have hiE : Integrable (fun x => χ x ^ 2 * weightedEnergy T u x) := by
    convert compact_mul_integrable hΩ hχ.continuous hc hs
      (hχ.continuous.continuousOn.mul hE) using 1
    ext x
    simp only [weightedEnergy, Pi.mul_apply]
    ring
  have hiC : Integrable (fun x => χ x * u x * weightedCross T χ u x) := by
    convert compact_mul_integrable hΩ hχ.continuous hc hs (hu.continuousOn.mul hC) using 1
    ext x
    simp only [weightedCross, Pi.mul_apply]
    ring
  have hiR : Integrable (fun x => χ x ^ 2 * u x * weightedTrace (T x) (ddC u x)) := by
    convert compact_mul_integrable hΩ hχ.continuous hc hs
      ((hχ.continuous.continuousOn.mul hu.continuousOn).mul hR) using 1
    ext x
    simp only [Pi.mul_apply]
    ring
  refine ⟨hiE, hiC, hiR, ?_⟩
  let β : Model (n + 1) → RealForm (n + 1) (1 + 2 * n) :=
    fun x => ((χ x ^ 2 * u x) • dC u x) ∧[ℝ] T x
  have hβ : ContDiffOn ℝ ∞ β Ω :=
    contDiffOn_wedge (((hχ.contDiffOn.pow 2).mul hu).smul (contDiffOn_dC hΩ hu)) hT
  have hsβ : tsupport β ⊆ tsupport χ := by
    apply closure_mono
    intro x hx
    contrapose! hx
    simp only [Function.mem_support, not_not] at hx ⊢
    simp [β, hx, ← wedge_productL_apply]
  have hcβ : HasCompactSupport β := hc.of_isClosed_subset (isClosed_tsupport _) hsβ
  have hS := compact_stokes_degree (by omega) hΩ hβ hcβ (hsβ.trans hs)
  have he (x : Model (n + 1)) : topCoeff (by omega) (_root_.extDeriv β x) =
      χ x ^ 2 * weightedEnergy T u x / 2 + χ x * u x * weightedCross T χ u x +
      χ x ^ 2 * u x * weightedTrace (T x) (ddC u x) := by
    by_cases hx : x ∈ Ω
    · exact weighted_green_integrand hΩ hT hdT hu hχ hx
    · have hxχ : x ∉ tsupport χ := fun h => hx (hs h)
      have hxβ : x ∉ tsupport β := fun h => hxχ (hsβ h)
      have hz := (notMem_tsupport_iff_eventuallyEq.mp hxβ).extDeriv_eq
      rw [hz]
      have hz0 : alternatizeUncurryFin (0 : Model (n + 1) →L[ℝ]
          RealForm (n + 1) (1 + 2 * n)) = 0 :=
        (alternatizeUncurryFinCLM ℝ (Model (n + 1)) ℝ).map_zero
      simp [image_eq_zero_of_notMem_tsupport hxχ, _root_.extDeriv, topCoeff, hz0]
  simp_rw [he] at hS
  have hiSum : Integrable (fun x => χ x ^ 2 * weightedEnergy T u x / 2 +
      χ x * u x * weightedCross T χ u x) := (hiE.div_const 2).add hiC
  rw [integral_add hiSum hiR,
    integral_add (hiE.div_const 2) hiC, integral_div] at hS
  linarith [hS.2]

/-- The weighted pairing vanishes on the zero first covector. -/
@[simp] theorem weightedPair_zero_left {n : ℕ} (T : RealForm (n + 1) (2 * n))
    (p : Model (n + 1) →L[ℝ] ℝ) : weightedPair T 0 p = 0 := by
  simpa only [zero_smul, zero_mul] using weightedPair_smul_left T 0 p p

/-- The weighted pairing vanishes on the zero second covector. -/
@[simp] theorem weightedPair_zero_right {n : ℕ} (T : RealForm (n + 1) (2 * n))
    (p : Model (n + 1) →L[ℝ] ℝ) : weightedPair T p 0 = 0 := by
  simp [weightedPair, weightedTrace, topCoeff, ← wedge_productL_apply]

private theorem weightedEnergy_tsupport_subset {n : ℕ}
    (T : Model (n + 1) → RealForm (n + 1) (2 * n)) (u : Model (n + 1) → ℝ) :
    tsupport (weightedEnergy T u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have hd := fderiv_of_notMem_tsupport ℝ hn
  exact hx (by simp [weightedEnergy, hd])

private theorem trace_logPotential {n : ℕ} (T : RealForm (n + 1) (2 * n))
    (f : Model (n + 1) → ℂ) (ψ : Model (n + 1) → ℝ) (ε : ℝ) (x : Model (n + 1)) :
    weightedTrace T (ddC (logPotential f ψ ε) x) =
      -weightedTrace T (regularizedCurvature f ψ ε x) +
      (weightedNorm f ψ x / (weightedNorm f ψ x + ε)) * weightedTrace T (ddC ψ x) := by
  have he : logPotential f ψ ε = (-1 : ℝ) • (fun x => Real.log (weightedNorm f ψ x + ε)) := by
    ext x
    simp [logPotential]
  rw [he, ddC_smul, weightedTrace_smul, regularizedCurvature, weightedTrace_add,
    weightedTrace_smul]
  ring

/-- The genuine holomorphic regularized curvature is nonnegative against a positive weight. -/
theorem weightedTrace_regularizedCurvature_nonneg {n : ℕ} {Ω : Set (Model (n + 1))}
    (hΩ : IsOpen Ω) {T : RealForm (n + 1) (2 * n)} (hT : PositiveWeight T)
    {f : Model (n + 1) → ℂ} {ψ : Model (n + 1) → ℝ}
    (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) {ε : ℝ} (hε : 0 < ε)
    {x : Model (n + 1)} (hx : x ∈ Ω) :
    0 ≤ weightedTrace T (regularizedCurvature f ψ ε x) := by
  apply hT.2
  · ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, compContinuousLinearMap_apply]
    have hj : (complexJ (n + 1)) ∘ ![v 0, v 1] =
        ![complexJ (n + 1) (v 0), complexJ (n + 1) (v 1)] := by
      ext i; fin_cases i <;> rfl
    rw [hj]
    exact regularizedCurvature_complexJ hΩ hf hψ hε hx _ _
  · exact fun v => regularizedCurvature_nonneg hΩ hf hψ hε hx v

private theorem weighted_cross_young {n : ℕ} {T : RealForm (n + 1) (2 * n)}
    (hT : PositiveWeight T) (a b : ℝ) (p q : Model (n + 1) →L[ℝ] ℝ) :
    -2 * (a * b * weightedPair T p q) ≤
      a ^ 2 * weightedPair T q q / 2 + 2 * b ^ 2 * weightedPair T p p := by
  have h := weightedPair_nonneg hT (a • q + (2 * b) • p)
  simp only [weightedPair_add_left, weightedPair_add_right, weightedPair_smul_left,
    weightedPair_smul_right] at h
  rw [weightedPair_symm hT.1 q p] at h
  nlinarith

private theorem regularized_mass_integrable {n : ℕ} {Ω : Set (Model (n + 1))}
    (hΩ : IsOpen Ω)
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)} (hT : ContDiffOn ℝ ∞ T Ω)
    {f : Model (n + 1) → ℂ} {ψ χ : Model (n + 1) → ℝ}
    (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    Integrable (positiveMass T χ f ψ ε) ∧ Integrable (curvatureMass T χ f ψ ε) ∧
    Integrable (cutoffMass T χ f ψ ε) ∧
    Integrable (fun x => χ x ^ 2 * logPotential f ψ ε x *
      weightedTrace (T x) (regularizedCurvature f ψ ε x)) ∧
    Integrable (fun x => χ x ^ 2 * logPotential f ψ ε x *
      (weightedNorm f ψ x / (weightedNorm f ψ x + ε)) * weightedTrace (T x) (ddC ψ x)) := by
  have hℓ := (contDiffOn_logPotential hf hψ hε).continuousOn
  have hP := (contDiffOn_weightedTrace hT
    (contDiffOn_regularizedCurvature hΩ hf hψ hε)).continuousOn
  have hR := (contDiffOn_weightedTrace hT (contDiffOn_ddC hΩ hψ)).continuousOn
  have hr := (contDiffOn_weightedNorm hf hψ).continuousOn
  have hq : ContinuousOn (fun x => weightedNorm f ψ x / (weightedNorm f ψ x + ε)) Ω :=
    hr.div (hr.add continuousOn_const) fun x _ =>
      (add_pos_of_nonneg_of_pos (weightedNorm_nonneg f ψ x) hε).ne'
  have hP0 : Integrable (positiveMass T χ f ψ ε) := by
    convert compact_mul_integrable hΩ hχ.continuous hc hs
      ((hχ.continuous.continuousOn.mul hℓ.abs).mul hP) using 1
    ext x
    dsimp [positiveMass]
    ring
  have hR0 : Integrable (curvatureMass T χ f ψ ε) := by
    convert compact_mul_integrable hΩ hχ.continuous hc hs
      ((hχ.continuous.continuousOn.mul hℓ.abs).mul hR.abs) using 1
    ext x
    dsimp [curvatureMass]
    ring
  have hC0 : Integrable (cutoffMass T χ f ψ ε) := by
    have hEχon : ContinuousOn (weightedEnergy T χ) Ω :=
      (contDiffOn_weightedPair hT (hχ.fderiv_right (m := ∞) (by simp)).contDiffOn
        (hχ.fderiv_right (m := ∞) (by simp)).contDiffOn).continuousOn
    have hsE := weightedEnergy_tsupport_subset T χ
    have hEχ : Continuous (weightedEnergy T χ) :=
      local_continuous_of_tsupport hΩ hEχon (hsE.trans hs)
    have hcE := hc.of_isClosed_subset (isClosed_tsupport _) hsE
    convert compact_mul_integrable hΩ hEχ hcE (hsE.trans hs)
      (hℓ.pow 2) using 1
    ext x
    dsimp [cutoffMass]
    ring
  refine ⟨hP0, hR0, hC0, ?_, ?_⟩
  · convert compact_mul_integrable hΩ hχ.continuous hc hs
      ((hχ.continuous.continuousOn.mul hℓ).mul hP) using 1
    ext x
    dsimp
    ring
  · convert compact_mul_integrable hΩ hχ.continuous hc hs
      (((hχ.continuous.continuousOn.mul hℓ).mul hq).mul hR) using 1
    ext x
    dsimp
    ring


private theorem neg_mul_fraction_le (u v q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    -(u * q * v) ≤ |u| * |v| := by
  calc
    _ ≤ |u * q * v| := neg_le_abs _
    _ = |u| * q * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg hq0]
    _ ≤ |u| * 1 * |v| := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq1 (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by ring

/-- Exact local logarithmic identity and the coefficient-four weighted-mass estimate. -/
theorem regularized_energy {n : ℕ} {Ω : Set (Model (n + 1))} (hΩ : IsOpen Ω)
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    (hT : ContDiffOn ℝ ∞ T Ω) (hdT : ∀ x ∈ Ω, _root_.extDeriv T x = 0)
    (hpT : ∀ x ∈ Ω, PositiveWeight (T x))
    {f : Model (n + 1) → ℂ} {ψ χ : Model (n + 1) → ℝ} (hf : ContDiffOn ℂ ∞ f Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    (∀ x ∈ Ω, 0 ≤ weightedTrace (T x) (regularizedCurvature f ψ ε x)) ∧
    Integrable (fun x => χ x ^ 2 * weightedEnergy T (logPotential f ψ ε) x) ∧
    Integrable (positiveMass T χ f ψ ε) ∧ Integrable (curvatureMass T χ f ψ ε) ∧
    Integrable (cutoffMass T χ f ψ ε) ∧
    Integrable (fun x => χ x ^ 2 * logPotential f ψ ε x *
      weightedTrace (T x) (regularizedCurvature f ψ ε x)) ∧
    Integrable (fun x => χ x ^ 2 * logPotential f ψ ε x *
      (weightedNorm f ψ x / (weightedNorm f ψ x + ε)) * weightedTrace (T x) (ddC ψ x)) ∧
    Integrable (fun x => χ x * logPotential f ψ ε x *
      weightedCross T χ (logPotential f ψ ε) x) ∧
    (∫ x, χ x ^ 2 * weightedEnergy T (logPotential f ψ ε) x) =
      2 * (∫ x, χ x ^ 2 * logPotential f ψ ε x *
        weightedTrace (T x) (regularizedCurvature f ψ ε x)) -
      2 * (∫ x, χ x ^ 2 * logPotential f ψ ε x *
        (weightedNorm f ψ x / (weightedNorm f ψ x + ε)) * weightedTrace (T x) (ddC ψ x)) -
      2 * (∫ x, χ x * logPotential f ψ ε x *
        weightedCross T χ (logPotential f ψ ε) x) ∧
    (∫ x, χ x ^ 2 * weightedEnergy T (logPotential f ψ ε) x) ≤
      4 * ((∫ x, positiveMass T χ f ψ ε x) + (∫ x, curvatureMass T χ f ψ ε x) +
        (∫ x, cutoffMass T χ f ψ ε x)) := by
  have hG := weighted_green hΩ hT hdT (contDiffOn_logPotential hf hψ hε) hχ hc hs
  obtain ⟨hP, hR, hC, hPi, hRi⟩ := regularized_mass_integrable hΩ hT hf hψ hχ hc hs hε
  have hpos (x : Model (n + 1)) (hx : x ∈ Ω) :=
    weightedTrace_regularizedCurvature_nonneg hΩ (hpT x hx) hf hψ hε hx
  have htrace : (fun x => χ x ^ 2 * logPotential f ψ ε x *
      weightedTrace (T x) (ddC (logPotential f ψ ε) x)) =
      fun x => -(χ x ^ 2 * logPotential f ψ ε x *
        weightedTrace (T x) (regularizedCurvature f ψ ε x)) +
        χ x ^ 2 * logPotential f ψ ε x *
          (weightedNorm f ψ x / (weightedNorm f ψ x + ε)) * weightedTrace (T x) (ddC ψ x) := by
    funext x
    rw [trace_logPotential]
    ring
  have heq := hG.2.2.2
  have hPiNeg : Integrable (fun x => -(χ x ^ 2 * logPotential f ψ ε x *
      weightedTrace (T x) (regularizedCurvature f ψ ε x))) := hPi.neg
  rw [htrace, integral_add hPiNeg hRi, integral_neg] at heq
  have hid : (∫ x, χ x ^ 2 * weightedEnergy T (logPotential f ψ ε) x) =
      2 * (∫ x, χ x ^ 2 * logPotential f ψ ε x *
        weightedTrace (T x) (regularizedCurvature f ψ ε x)) -
      2 * (∫ x, χ x ^ 2 * logPotential f ψ ε x *
        (weightedNorm f ψ x / (weightedNorm f ψ x + ε)) * weightedTrace (T x) (ddC ψ x)) -
      2 * (∫ x, χ x * logPotential f ψ ε x *
        weightedCross T χ (logPotential f ψ ε) x) := by linarith
  refine ⟨hpos, hG.1, hP, hR, hC, hPi, hRi, hG.2.1, hid, ?_⟩
  have hpbound := integral_mono hPi hP (fun x => by
    by_cases hx : x ∈ tsupport χ
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)) (hpos x (hs hx))
    · simp [positiveMass, image_eq_zero_of_notMem_tsupport hx])
  have hrbound := integral_mono hRi.neg hR (fun x => by
    have hr0 := weightedNorm_nonneg f ψ x
    have hd0 : 0 < weightedNorm f ψ x + ε := add_pos_of_nonneg_of_pos hr0 hε
    have hq0 : 0 ≤ weightedNorm f ψ x / (weightedNorm f ψ x + ε) := div_nonneg hr0 hd0.le
    have hq1 : weightedNorm f ψ x / (weightedNorm f ψ x + ε) ≤ 1 :=
      (div_le_one hd0).mpr (by linarith)
    have hh := mul_le_mul_of_nonneg_left
      (neg_mul_fraction_le (logPotential f ψ ε x) (weightedTrace (T x) (ddC ψ x)) _ hq0 hq1)
      (sq_nonneg (χ x))
    dsimp [curvatureMass]
    nlinarith only [hh])
  have hsumI : Integrable (fun x => χ x ^ 2 * weightedEnergy T (logPotential f ψ ε) x / 2 +
      2 * cutoffMass T χ f ψ ε x) := (hG.1.div_const 2).add (hC.const_mul 2)
  have hcross := integral_mono (hG.2.1.const_mul (-2)) hsumI (fun x => by
    by_cases hx : x ∈ tsupport χ
    · simpa only [weightedCross, weightedEnergy, cutoffMass, mul_assoc] using
        weighted_cross_young (hpT x (hs hx)) (χ x) (logPotential f ψ ε x)
          (fderiv ℝ χ x) (fderiv ℝ (logPotential f ψ ε) x)
    · simp [image_eq_zero_of_notMem_tsupport hx, cutoffMass, weightedEnergy,
        fderiv_of_notMem_tsupport ℝ hx])
  rw [integral_const_mul, integral_add (hG.1.div_const 2) (hC.const_mul 2),
    integral_div, integral_const_mul] at hcross
  change (∫ x, -(χ x ^ 2 * logPotential f ψ ε x *
    (weightedNorm f ψ x / (weightedNorm f ψ x + ε)) * weightedTrace (T x) (ddC ψ x))) ≤ _ at hrbound
  rw [integral_neg] at hrbound
  linarith


private theorem nonneg_fatou {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {f : α → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f μ) (hFn : ∀ k, Integrable (F k) μ)
    (hn : ∀ k x, 0 ≤ F k x) (hfn : ∀ x, 0 ≤ f x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 (f x)))
    (hb : ∀ k, (∫ x, F k x ∂μ) ≤ C) : Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have hFatou := lintegral_liminf_le' (μ := μ) (u := (atTop : Filter ℕ))
    (f := fun k x => ENNReal.ofReal (F k x))
    (fun k => (hFn k).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have he : (fun x => liminf (fun k => ENNReal.ofReal (F k x)) atTop) =ᵐ[μ]
      fun x => ENNReal.ofReal (f x) := by
    filter_upwards [ht] with x hx
    exact (ENNReal.continuous_ofReal.tendsto (f x) |>.comp hx).liminf_eq
  rw [lintegral_congr_ae he] at hFatou
  have hbd : ∀ k, (∫⁻ x, ENNReal.ofReal (F k x) ∂μ) ≤ ENNReal.ofReal C := by
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal (hFn k) (ae_of_all _ (hn k))]
    exact ENNReal.ofReal_le_ofReal (hb k)
  have hlim : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C :=
    hFatou.trans (liminf_le_of_frequently_le' (Frequently.of_forall hbd))
  have hfi : Integrable f μ := ⟨hf, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hfn)).mpr
    (hlim.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi, ?_⟩
  have hC : 0 ≤ C := (integral_nonneg (hn 0)).trans (hb 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hfn)] at hlim
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hlim



private theorem continuous_weightedPair {n : ℕ} (T : RealForm (n + 1) (2 * n)) :
    Continuous (fun z : (Model (n + 1) →L[ℝ] ℝ) × (Model (n + 1) →L[ℝ] ℝ) =>
      weightedPair T z.1 z.2) := by
  let O : (Model (n + 1) →L[ℝ] ℝ) →L[ℝ] RealForm (n + 1) 1 :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearMap
  let W₁ : RealForm (n + 1) 1 →L[ℝ] RealForm (n + 1) 1 →L[ℝ] RealForm (n + 1) 2 :=
    wedgeProductL (ContinuousLinearMap.mul ℝ ℝ)
  let W₂ : RealForm (n + 1) 2 →L[ℝ] RealForm (n + 1) (2 * n) →L[ℝ]
      RealForm (n + 1) (2 + 2 * n) := wedgeProductL (ContinuousLinearMap.mul ℝ ℝ)
  have hα : Continuous (fun z : (Model (n + 1) →L[ℝ] ℝ) × (Model (n + 1) →L[ℝ] ℝ) =>
      W₁ (O z.1) (dCMap (n + 1) z.2)) :=
    (W₁.continuous.comp (O.continuous.comp continuous_fst)).clm_apply
      ((dCMap (n + 1)).continuous.comp continuous_snd)
  have hw : Continuous (fun z : (Model (n + 1) →L[ℝ] ℝ) × (Model (n + 1) →L[ℝ] ℝ) =>
      W₂ (W₁ (O z.1) (dCMap (n + 1) z.2)) T) :=
    (W₂.continuous.comp hα).clm_apply continuous_const
  exact continuous_const.mul ((ContinuousAlternatingMap.apply ℝ (Model (n + 1)) ℝ
    (realFrame n _ (by omega))).continuous.comp hw)

private theorem tendsto_fderiv_logPotential {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {f : Model n → ℂ} {ψ : Model n → ℝ}
    (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {x : Model n} (hx : x ∈ Ω) (hfx : f x ≠ 0) :
    Tendsto (fun ε : ℝ => fderiv ℝ (logPotential f ψ ε) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (logLimit f ψ) x)) := by
  have hg := tendsto_gradient_logPotential hΩ hf hψ hx hfx
  have h := (InnerProductSpace.toDual ℝ (Model n)).continuous.tendsto
    (gradient (logLimit f ψ) x) |>.comp hg
  simpa only [gradient, Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using h

private theorem tendsto_weightedEnergy {n : ℕ} {Ω : Set (Model (n + 1))}
    (hΩ : IsOpen Ω) (T : Model (n + 1) → RealForm (n + 1) (2 * n))
    {f : Model (n + 1) → ℂ} {ψ : Model (n + 1) → ℝ}
    (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {x : Model (n + 1)} (hx : x ∈ Ω) (hfx : f x ≠ 0) :
    Tendsto (fun ε : ℝ => weightedEnergy T (logPotential f ψ ε) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (weightedEnergy T (logLimit f ψ) x)) := by
  have hd := tendsto_fderiv_logPotential hΩ hf hψ hx hfx
  have hpair : Tendsto (fun ε : ℝ =>
      (fderiv ℝ (logPotential f ψ ε) x, fderiv ℝ (logPotential f ψ ε) x))
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (logLimit f ψ) x, fderiv ℝ (logLimit f ψ) x)) :=
    hd.prodMk_nhds hd
  change Tendsto (fun ε : ℝ => weightedPair (T x)
    (fderiv ℝ (logPotential f ψ ε) x) (fderiv ℝ (logPotential f ψ ε) x)) _
    (𝓝 (weightedPair (T x) (fderiv ℝ (logLimit f ψ) x) (fderiv ℝ (logLimit f ψ) x)))
  have hh := ((continuous_weightedPair (T x)).tendsto
    (fderiv ℝ (logLimit f ψ) x, fderiv ℝ (logLimit f ψ) x)).comp hpair
  simpa only [Function.comp_def] using hh

/-- Uniform actual form masses control the original log's weighted energy, without ellipticity. -/
theorem uniform_energy {n : ℕ} {Ω : Set (Model (n + 1))} (hΩ : IsOpen Ω)
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    (hT : ContDiffOn ℝ ∞ T Ω) (hdT : ∀ x ∈ Ω, _root_.extDeriv T x = 0)
    (hpT : ∀ x ∈ Ω, PositiveWeight (T x))
    {f : Model (n + 1) → ℂ} {ψ χ : Model (n + 1) → ℝ} (hf : ContDiffOn ℂ ∞ f Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    {ε₀ C₁ C₂ C₃ : ℝ} (hε₀ : 0 < ε₀) (_hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂) (_hC₃ : 0 ≤ C₃)
    (hm : ∀ ε ∈ Ioc 0 ε₀, (∫ x, positiveMass T χ f ψ ε x) ≤ C₁ ∧
      (∫ x, curvatureMass T χ f ψ ε x) ≤ C₂ ∧ (∫ x, cutoffMass T χ f ψ ε x) ≤ C₃) :
    (∀ ε ∈ Ioc 0 ε₀,
      (∫ x, χ x ^ 2 * weightedEnergy T (logPotential f ψ ε) x) ≤ 4 * (C₁ + C₂ + C₃)) ∧
    MemLp (fun x => χ x * Real.sqrt (weightedEnergy T (logLimit f ψ) x)) 2
      (volume.restrict (Ω ∩ {x | f x ≠ 0})) ∧
    Integrable (fun x => χ x ^ 2 * weightedEnergy T (logLimit f ψ) x)
      (volume.restrict (Ω ∩ {x | f x ≠ 0})) ∧
    (∫ x in Ω ∩ {x | f x ≠ 0}, χ x ^ 2 * weightedEnergy T (logLimit f ψ) x) ≤
      4 * (C₁ + C₂ + C₃) := by
  have hReg (ε : ℝ) (hε : 0 < ε) := regularized_energy hΩ hT hdT hpT hf hψ hχ hc hs hε
  have hb (ε : ℝ) (hε : ε ∈ Ioc 0 ε₀) :
      (∫ x, χ x ^ 2 * weightedEnergy T (logPotential f ψ ε) x) ≤ 4 * (C₁ + C₂ + C₃) := by
    have h := (hReg ε hε.1).2.2.2.2.2.2.2.2.2
    obtain ⟨h1, h2, h3⟩ := hm ε hε
    linarith
  refine ⟨hb, ?_⟩
  let U : Set (Model (n + 1)) := Ω ∩ {x | f x ≠ 0}
  have hU : IsOpen U := hf.continuousOn.isOpen_inter_preimage hΩ isClosed_singleton.isOpen_compl
  have hℓ : ContDiffOn ℝ ∞ (logLimit f ψ) U :=
    (((contDiffOn_weightedNorm hf hψ).mono inter_subset_left).log
      (fun x hx => mt (weightedNorm_eq_zero f ψ x).mp hx.2)).neg
  have hE0 : ContinuousOn (weightedEnergy T (logLimit f ψ)) U :=
    (contDiffOn_weightedPair (hT.mono inter_subset_left)
      (local_fderiv_contDiff hU hℓ) (local_fderiv_contDiff hU hℓ)).continuousOn
  have hL : ContinuousOn (fun x => χ x * Real.sqrt (weightedEnergy T (logLimit f ψ) x)) U :=
    hχ.continuous.continuousOn.mul hE0.sqrt
  have hE : ContinuousOn (fun x => χ x ^ 2 * weightedEnergy T (logLimit f ψ) x) U :=
    (hχ.continuous.continuousOn.pow 2).mul hE0
  let σ (k : ℕ) : ℝ := ε₀ / ((k : ℝ) + 1)
  have hσ (k : ℕ) : σ k ∈ Ioc 0 ε₀ := by
    constructor
    · dsimp [σ]; positivity
    · dsimp [σ]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hσlim : Tendsto σ atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [σ, div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact Eventually.of_forall (fun k => (hσ k).1)
  have hF (k : ℕ) : Integrable
      (fun x => χ x ^ 2 * weightedEnergy T (logPotential f ψ (σ k)) x) (volume.restrict U) :=
    (hReg (σ k) (hσ k).1).2.1.mono_measure Measure.restrict_le_self
  have hnn (v : Model (n + 1) → ℝ) (x : Model (n + 1)) :
      0 ≤ χ x ^ 2 * weightedEnergy T v x := by
    by_cases hx : x ∈ tsupport χ
    · exact mul_nonneg (sq_nonneg _) (weightedPair_nonneg (hpT x (hs hx)) _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hFt : ∀ᵐ x ∂volume.restrict U,
      Tendsto (fun k => χ x ^ 2 * weightedEnergy T (logPotential f ψ (σ k)) x)
        atTop (𝓝 (χ x ^ 2 * weightedEnergy T (logLimit f ψ) x)) := by
    filter_upwards [self_mem_ae_restrict hU.measurableSet] with x hx
    exact tendsto_const_nhds.mul ((tendsto_weightedEnergy hΩ T hf hψ hx.1 hx.2).comp hσlim)
  have hFb (k : ℕ) : (∫ x in U, χ x ^ 2 * weightedEnergy T (logPotential f ψ (σ k)) x) ≤
      4 * (C₁ + C₂ + C₃) := by
    exact (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (hnn _)) (hReg (σ k) (hσ k).1).2.1).trans (hb (σ k) (hσ k))
  obtain ⟨hEi, hEb⟩ := nonneg_fatou (hE.aestronglyMeasurable hU.measurableSet) hF
    (fun k => hnn _) (hnn _) hFt hFb
  refine ⟨(memLp_two_iff_integrable_sq_norm (hL.aestronglyMeasurable hU.measurableSet)).mpr ?_,
    hEi, hEb⟩
  apply hEi.congr
  filter_upwards [self_mem_ae_restrict hU.measurableSet] with x hx
  have hn : 0 ≤ weightedEnergy T (logLimit f ψ) x := weightedPair_nonneg (hpT x hx.1) _
  simp [Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hn]

end DifferentialGeometry.ComplexDifferential.ClosedForm
