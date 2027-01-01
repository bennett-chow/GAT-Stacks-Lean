/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.CovariantJetConvergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.JetAlgebra
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.InverseGram

/-! # The covariant Hessian estimate in moving Euclidean charts

The coordinate formula for a covariant derivative and the bounded inverse metric
convert two ordinary jets into two covariant derivatives with a uniform constant.
-/

noncomputable section
open Filter Set Manifold
open scoped Topology Manifold ContDiff InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Riemannian
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "Metric₄" => SmoothRiemannianMetric I₄ Cart
local notation "Cov" => Tensor0SField (I := I₄) (M := Cart) ∞
local notation "e₄" => EuclideanSpace.basisFun (Fin 4) ℝ
local notation "ML" => ContinuousMultilinearMap ℝ
variable {ι : Type*} {L : Filter ι} {p : ι → Cart}

/-- Ordinary jets of the metric and tensor bound all mixed ordinary/covariant
jets up to the given combined order. -/
theorem modelCovComponent_of_coordinateJets {r : ℕ} (g : ι → Metric₄) (A : ι → Cov r)
    (k n : ℕ) (hG : MovingJetBound L p (n + k) (fun i => euclideanGram (g i)))
    (hI : MovingJetBound L p 0 (fun i x => (euclideanGram (g i) x).inverse))
    (hA : ∀ v : Fin r → Cart, MovingJetBound L p (n + k) (fun i x => A i x v))
    (v : Fin (r + k) → Cart) :
    MovingJetBound L p n (fun i => modelCovComponent (g i) (A i) k v) := by
  let G := fun i => euclideanGram (g i)
  have hgi : ∀ᶠ i in L, ContDiffAt ℝ ∞ (G i) (p i) ∧ (G i (p i)).IsInvertible :=
    .of_forall fun i => ⟨(contDiff_metric_inner (g i)).contDiffAt,euclideanGram_invertible ..⟩
  induction k generalizing n with
  | zero => exact hA v
  | succ k ih =>
    let w := v 0
    let vs : Fin (r+k) → Cart := Fin.tail v
    have hv : Fin.cons w vs = v := Fin.cons_self_tail _
    let U (slots : Fin (r+k) → Cart) i := modelCovComponent (g i) (A i) k slots
    have hU (slots : Fin (r+k) → Cart) : MovingJetBound L p (n+1) (U slots) :=
      ih (n+1) (hG.mono (by omega)) (fun v => (hA v).mono (by omega)) slots
    have hsU (slots : Fin (r+k) → Cart) : ∀ᶠ i in L, ContDiffAt ℝ ∞ (U slots i) (p i) :=
      .of_forall fun i => modelCovComponent_smooth (g i) (A i) k slots (p i)
    let q := fun (j : Fin (r+k)) (a : Fin 4) i =>
      (innerSL ℝ (e₄ a)) ∘ coordinateConnection (G i) w (vs j)
    let V (j : Fin (r+k)) (a : Fin 4) i := U (Function.update vs j (e₄ a)) i
    have hsΓ (j : Fin (r+k)) := hgi.mono fun i hi => coordinateConnection_smooth hi.1 hi.2 w (vs j)
    have hΓ (j : Fin (r+k)) := movingJet_coordinateConnection (n := n) (hG.mono (by omega))
      ((hG.mono (by omega : n ≤ n + (k+1))).inverseGram hgi hI) hgi w (vs j)
    have hq (j a) := (hΓ j).clm (innerSL ℝ (e₄ a)) (hsΓ j)
    have hsq (j a) : ∀ᶠ i in L, ContDiffAt ℝ ∞ (q j a i) (p i) :=
      (hsΓ j).mono fun i hi => (innerSL ℝ (e₄ a)).contDiff.contDiffAt.comp _ hi
    have ht (j a) : MovingJetBound L p n (fun i x => q j a i x * V j a i x) :=
      (hq j a).bilinear ((hU _).mono (Nat.le_succ n)) (ContinuousLinearMap.mul ℝ ℝ)
        ((hsq j a).and (hsU _))
    have hst (j a) : ∀ᶠ i in L, ContDiffAt ℝ ∞ (fun x => q j a i x * V j a i x) (p i) :=
      ((hsq j a).and (hsU _)).mono fun i hi => hi.1.mul hi.2
    have hsum (j) := MovingJetBound.sum Finset.univ (fun a _ => hst j a) (fun a _ => ht j a)
    have hss (j) : ∀ᶠ i in L, ContDiffAt ℝ ∞ (fun x => ∑ a, q j a i x * V j a i x) (p i) :=
      (eventually_all.mpr (hst j)).mono fun i hi => ContDiffAt.sum fun a _ => hi a
    let S i x := ∑ j, ∑ a, q j a i x * V j a i x
    have hS : MovingJetBound L p n S := MovingJetBound.sum Finset.univ
      (fun j _ => hss j) (fun j _ => hsum j)
    have hsS : ∀ᶠ i in L, ContDiffAt ℝ ∞ (S i) (p i) :=
      (eventually_all.mpr hss).mono fun i hi => ContDiffAt.sum fun j _ => hi j
    let T := ContinuousLinearMap.apply ℝ ℝ w
    have hsD := (hsU vs).mono fun i hi => hi.fderiv_right (m := ∞) le_rfl
    have hD := (hU vs).fderiv.clm T hsD
    let neg := -(ContinuousLinearMap.id ℝ ℝ)
    have hneg := hS.clm neg hsS
    rw [← hv]
    apply (hD.add hneg ((hsD.mono fun i hi => T.contDiff.contDiffAt.comp _ hi).and
      (hsS.mono fun i hi => neg.contDiff.contDiffAt.comp _ hi))).congr
    exact .of_forall fun i => .of_forall fun x => (modelCovComponent_succ (g i) (A i) k w vs x).symm

private theorem bounded_multilinear_of_components {s : ℕ} {T : ι → ML (fun _ : Fin s => Cart) ℝ}
    (h : ∀ σ : Fin s → Fin 4, ∃ b : ℝ, ∀ᶠ i in L, ‖T i (fun j => e₄ (σ j))‖ ≤ b) :
    ∃ b ≥ 0, ∀ᶠ i in L, ‖T i‖ ≤ b := by
  choose b hb using h
  let e := DifferentialGeometry.Tensor.Multilinear.continuousMultilinearMapBasis (e₄).toBasis s
  refine ⟨∑ σ, |b σ| * ‖e σ‖,Finset.sum_nonneg (fun _ _ => by positivity),?_⟩
  filter_upwards [eventually_all.mpr hb] with i hi
  calc ‖T i‖ = ‖∑ σ, e.repr (T i) σ • e σ‖ := congrArg norm (e.sum_repr (T i)).symm
       _ ≤ _ := norm_sum_le _ _
       _ ≤ _ := Finset.sum_le_sum fun σ _ => by
         rw [norm_smul,continuousMultilinearMap_basis_repr]
         exact mul_le_mul_of_nonneg_right ((hi σ).trans (le_abs_self _)) (norm_nonneg _)

private theorem hessian_norm_le (g : Metric₄) (A : Cov 2) (x : Cart) {J : ℝ} (hJ : 0 ≤ J)
    (hg : ∀ v : Cart, ‖v‖ ^ 2 ≤ J * euclideanGram g x v v) :
    √(normSq0S g x 4 (iterCov g 2 A 2 x)) ≤ 16 * ‖iterCov g 2 A 2 x‖ * (√J)^4 := by
  obtain ⟨b,hb⟩ := exists_orthonormal_basis g x
  have hnorm (i) : ‖b i‖ ≤ √J := by
    have h := hg (b i)
    have hunit : euclideanGram g x (b i) (b i) = 1 := by
      change g.inner x (b i) (b i) = 1
      simpa using hb i i
    rw [hunit,mul_one] at h
    exact (Real.le_sqrt (norm_nonneg _) hJ).mpr h
  let A₂ := iterCov g 2 A 2 x
  have h := sqrt_normSq0S_le_card_of_component_bound g x 4 b
    (metricInverseInBasis_of_orthonormal g b hb) A₂ (‖A₂‖ * (√J)^4) (by positivity) (fun s => ?_)
  · have hcard : Fintype.card (Fin 4 → Fin (Module.finrank ℝ Cart)) = 256 := by
      norm_num [Fintype.card_fun,Cart,Euc]
    change √(normSq0S g x 4 A₂) ≤ √(Fintype.card (Fin 4 → Fin (Module.finrank ℝ Cart)) : ℝ) *
      (‖A₂‖ * (√J)^4) at h
    rw [hcard] at h
    norm_num at h
    change √(inner0S g x 4 A₂ A₂) ≤ 16 * ‖A₂‖ * (√J)^4
    simpa only [mul_assoc] using h
  · rw [component0S_apply,← Real.norm_eq_abs]
    apply (A₂.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun j : Fin 4 => ‖b (s j)‖)
      (g := fun _ => √J) (fun _ _ => norm_nonneg _) (fun j _ => hnorm (s j))

private structure HessianSample (J D : ℝ) where
  metric : Metric₄
  tensor : Cov 2
  x : Cart
  form : Cart → CartesianBilinear
  smooth : ContDiffAt ℝ ∞ form x
  agree : ∀ᶠ z in 𝓝 x, ∀ v w : Cart, tensor z (vec2 (I := I₄) v w) = form z v w
  coercive : ∀ v : Cart, ‖v‖ ^ 2 ≤ J * euclideanGram metric x v v
  metricJets : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (euclideanGram metric) x‖ ≤ D
  formJets : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j form x‖ ≤ 1

private theorem unit_hessian_bound (J D : ℝ) (hJ : 0 ≤ J) :
    ∃ K ≥ 0, ∀ q : HessianSample J D, covariantJetSize q.metric q.tensor 2 q.x ≤ K := by
  let P := HessianSample J D
  let F := (⊤ : Filter P)
  let p (q : P) := q.x
  let g (q : P) := q.metric
  let A (q : P) := q.tensor
  have hG : MovingJetBound F p 2 (fun q => euclideanGram (g q)) :=
    ⟨max 1 D,le_max_left ..,.of_forall fun q j hj => (q.metricJets j hj).trans (le_max_right ..)⟩
  have hI : MovingJetBound F p 0 (fun q x => (euclideanGram (g q) x).inverse) :=
    MovingJetBound.zero_iff.mpr ⟨J,.of_forall fun q => norm_inverseGram_le _ hJ q.coercive⟩
  have hF : MovingJetBound F p 2 (fun q => q.form) :=
    ⟨1,le_rfl,.of_forall fun q => q.formJets⟩
  have hs : ∀ᶠ q : P in F, ContDiffAt ℝ ∞ q.form q.x := .of_forall fun q => q.smooth
  have hA (v : Fin 2 → Cart) : MovingJetBound F p 2 (fun q x => A q x v) := by
    let T := (ContinuousLinearMap.apply ℝ ℝ (v 1)).comp
      (ContinuousLinearMap.apply ℝ CartesianCovector (v 0))
    apply (hF.clm T hs).congr
    refine .of_forall fun q => q.agree.mono fun z hz => ?_
    have hv : vec2 (I := I₄) (x := z) (v 0) (v 1) = v :=
      funext fun j => by fin_cases j <;> rfl
    exact (hz (v 0) (v 1)).symm.trans (congrArg (A q z) hv)
  let T (q : P) : ML (fun _ : Fin 4 => Cart) ℝ := iterCov (g q) 2 (A q) 2 (p q)
  have he (σ : Fin 4 → Fin 4) : ∃ b : ℝ, ∀ᶠ q : P in F, ‖T q (fun j => e₄ (σ j))‖ ≤ b :=
    by
      have h := modelCovComponent_of_coordinateJets g A 2 0 hG hI hA (fun j => e₄ (σ j))
      exact (MovingJetBound.zero_iff (p := p) (u := fun i =>
        modelCovComponent (g i) (A i) 2 (fun j => e₄ (σ j)))).mp h
  obtain ⟨b,hb,ht⟩ := bounded_multilinear_of_components he
  have hval : ∀ q : P, ‖T q‖ ≤ b := eventually_top.mp ht
  refine ⟨16 * b * (√J)^4,by positivity,fun q => ?_⟩
  apply (hessian_norm_le q.metric q.tensor q.x hJ q.coercive).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hval q) (by norm_num))
    (by positivity)

/-- Uniform second covariant derivative bound in a Cartesian metric germ. A single
constant works for every tensor and base point with the indicated ellipticity and
metric jet bounds. The tensor amplitude enters linearly even as it tends to zero. -/
theorem exists_covariant_hessian_bound (J D : ℝ) (hJ : 0 ≤ J) :
    ∃ K ≥ 0, ∀ (g : Metric₄) (A : Cov 2) (x : Cart) (H : Cart → CartesianBilinear),
      ContDiffAt ℝ ∞ H x →
      (∀ᶠ z in 𝓝 x, ∀ v w : Cart, A z (vec2 (I := I₄) v w) = H z v w) →
      (∀ v : Cart, ‖v‖ ^ 2 ≤ J * euclideanGram g x v v) →
      (∀ j ≤ 2, ‖iteratedFDeriv ℝ j (euclideanGram g) x‖ ≤ D) →
      ∀ b > 0, (∀ j ≤ 2, ‖iteratedFDeriv ℝ j H x‖ ≤ b) →
      √(normSq0S g x 4 (iterCov g 2 A 2 x)) ≤ K*b := by
  obtain ⟨K,hK,h⟩ := unit_hessian_bound J D hJ
  refine ⟨K,hK,?_⟩
  intro g A x H hs he hc hg b hb hH
  let Q : HessianSample J D := {
    metric := g, tensor := b⁻¹ • A, x := x, form := b⁻¹ • H
    smooth := hs.const_smul (b⁻¹)
    agree := he.mono fun z hz v w => congrArg (fun a : ℝ => b⁻¹ * a) (hz v w)
    coercive := hc, metricJets := hg
    formJets := fun j hj => by
      rw [iteratedFDeriv_const_smul_apply (hs.of_le (by simp)),norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hb)]
      exact (mul_le_mul_of_nonneg_left (hH j hj) (inv_nonneg.mpr hb.le)).trans_eq
        (inv_mul_cancel₀ hb.ne') }
  have hq := h Q
  change covariantJetSize g (b⁻¹ • A) 2 x ≤ K at hq
  rw [covariantJetSize_smul,abs_of_pos (inv_pos.mpr hb),← div_eq_inv_mul] at hq
  exact (div_le_iff₀ hb).mp hq

end BryantLaw
