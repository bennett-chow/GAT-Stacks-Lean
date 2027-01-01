/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatHessianJointSmoothThird
import RicciFlow.Bamler.Structure.StdParabolicInteriorOrderThree
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.SolutionHeatEquation

/-!
# The evolution of `|∇³u|²` under Ricci flow, reduced to the tensor evolution of `∇³u`

Let `(g_t)` be a Ricci flow, `u` a solution of the heat equation and `T = ∇³u`. At a point,
in a `g_t`-orthonormal basis,

`(∂_t - Δ) |T|² = Q(Ric; T, T) + 2 ⟨∂_t T - ΔT, T⟩ - 2 |∇T|²`,

where `Q(Ric; T, T) = 2 Σ_slots Ric * T * T` comes from `∂_t g⁻¹ = 2 Ric`, `∂_t T` is the time
derivative of the components of `T` at fixed vectors, and `ΔT` is the rough Laplacian. The term
`Q` is at most `6 n⁵ |Rm| |T|²`. If `|∂_t T - ΔT| ≤ C₀ (|Rm| |T| + |∇Rm| |∇²u|)`
(`ThirdTensorEvolutionStatement`), then

`□ |∇³u|² ≤ -2 |∇⁴u|² + (6 n⁵ + 2 C₀) (|Rm| |∇³u|² + |∇Rm| |∇²u| |∇³u|)`.

The tensor statement is the order-three Lichnerowicz computation: under Ricci flow
`(∂_t - Δ_L) ∇²u = 0`, and differentiating once,
`(∂_t - Δ) ∇∇²u = Rm * ∇∇²u + ∇Rm * ∇²u` (the `∂_t Γ = ∇Ric * g⁻¹` terms and the commutator
`[∇, Δ]` contribute only these two shapes; no `∇²Rm * ∇u` term arises).

## Main results

* `thirdCovTensor g f`: the tensor field `∇³f`, `0` if `f` is not smooth.
* `ThirdTensorEvolutionOn`, `ThirdTensorEvolutionStatement`: the tensor evolution of `∇³u`
  (a statement, not proved here).
* `thirdEvolutionOn_of_tensor`: the tensor evolution implies `ThirdEvolutionOn` with constant
  `thirdEvConst n C₀ = 6 n⁵ + 2 C₀`.
* `thirdOrderHeat_of_tensorEvolution`: `ThirdOrderHeatStatement` from the tensor statement and
  the proved joint smoothness `thirdJointSmooth`.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.HeatGradient
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.StdParabolic

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open scoped Classical in
/-- The tensor field `∇³f = ∇(∇²f)` of the Levi-Civita connection of `g`, and `0` if `f` is not
smooth. -/
def thirdCovTensor (g : SmoothRiemannianMetric I M) (f : M → ℝ) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 3 :=
  if hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f then
    covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf)
  else 0

theorem thirdCovTensor_of_smooth (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    thirdCovTensor g f = covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf) := by
  simp only [thirdCovTensor, hf, dite_true]

/-- `|∇³f|² = |thirdCovTensor g f|²` for every `f`. -/
theorem hess3NormSq_eq_thirdCovTensor (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    hess3NormSq g f x = normSq0S g x 3 (thirdCovTensor g f x) := by
  by_cases hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f
  · rw [hess3NormSq_eq g hf x, thirdCovTensor_of_smooth g hf]
  · simp only [hess3NormSq, thirdCovTensor, hf, dite_false]
    exact (((tensor0SMetricData (I := I) g x 3).inner_self_eq_zero_iff 0).2 rfl).symm

end Defs

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- **The tensor evolution of `∇³u` with constant `C₀`** on a manifold `M` modelled by `I`: for
every Ricci flow, every solution `u` of the heat equation, every time `t` regular for both and
every `x`, the components of `T_s = ∇³_{g_s} u_s` at `x` have a time derivative `Ṫ` at `t`, and
for every `g_t`-orthonormal basis of `T_x M`
`|Ṫ - ΔT| ≤ C₀ (|Rm| |∇³u| + |∇Rm| |∇²u|)`, with `ΔT` the trace of `∇²T` over its first two
slots. -/
def ThirdTensorEvolutionOn (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (C₀ : ℝ) : Prop :=
  ∀ (D : RealTimeInterval) (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
    ∀ (Du : RealTimeInterval) (u : ℝ → M → ℝ), IsHeatOn Du (flowG S) u →
      ∀ t : ℝ, t ∈ D.regular → t ∈ Du.regular → ∀ x : M,
        ∃ Tdot : Tensor0SSpace 3 I x,
          (∀ v : Fin 3 → TangentSpace I x,
            HasDerivAt (fun s => thirdCovTensor (S.base.metric s) (u s) x v) (Tdot v) t) ∧
          ∀ b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x),
            (∀ i j, (S.base.metric t).inner x (b i) (b j) = if i = j then (1 : ℝ) else 0) →
            Real.sqrt (normSq0S (S.base.metric t) x 3
                (Tdot - metricTrace0S2TensorInBasis b identityInvMetric
                  (covStep (S.base.metric t) 4 (covStep (S.base.metric t) 3
                    (thirdCovTensor (S.base.metric t) (u t))) x))) ≤
              C₀ * (curvDerivNorm 0 (S.base.metric t) x *
                  Real.sqrt (hess3NormSq (S.base.metric t) (u t) x) +
                curvDerivNorm 1 (S.base.metric t) x *
                  Real.sqrt (hessNormSq (S.base.metric t) (u t) x))

end Predicates

/-- The evolution constant `6 n⁵ + 2 C₀` of `|∇³u|²`. -/
def thirdEvConst (n : ℕ) (C₀ : ℝ) : ℝ := 6 * (n : ℝ) ^ 5 + 2 * C₀

theorem thirdEvConst_nonneg (n : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : 0 ≤ thirdEvConst n C₀ := by
  unfold thirdEvConst
  positivity

/-- **The metric-variation term in an orthonormal basis:** if `|ric p q| ≤ Rb`, then
`|Q(ric; c, c)| ≤ 2 #(Fin s → Idx) (s #Idx Rb) |c|²`. -/
theorem abs_metricVariationContract_identity_le {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {s : ℕ} (ric : Idx → Idx → ℝ) (c : (Fin s → Idx) → ℝ) {Rb : ℝ} (hRb : 0 ≤ Rb)
    (hR : ∀ p q, |ric p q| ≤ Rb) :
    |metricVariationContract (identityInvMetric (Idx := Idx)) ric c c| ≤
      2 * (Fintype.card (Fin s → Idx) : ℝ) * ((s : ℝ) * (Fintype.card Idx : ℝ) * Rb) *
        compNormSqMulti c := by
  rw [metricVariationContract_identityInvMetric]
  set a := Real.sqrt (compNormSqMulti c) with ha
  have hcn : 0 ≤ compNormSqMulti c := compNormSqMulti_nonneg c
  have haa : a * a = compNormSqMulti c := Real.mul_self_sqrt hcn
  have hK : 0 ≤ (s : ℝ) * (Fintype.card Idx : ℝ) * Rb := by positivity
  have hsum : |∑ I0 : Fin s → Idx, c I0 * covariantEndomorphismActionArray ric c I0| ≤
      ∑ _I0 : Fin s → Idx, a * ((s : ℝ) * (Fintype.card Idx : ℝ) * Rb * a) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I0 _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (abs_le_sqrt_compNormSqMulti c I0)
      (abs_covariantEndomorphismActionArray_le ric c Rb hRb hR I0) (abs_nonneg _)
      (Real.sqrt_nonneg _)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |∑ I0 : Fin s → Idx, c I0 * covariantEndomorphismActionArray ric c I0|
      ≤ 2 * ((Fintype.card (Fin s → Idx) : ℝ) *
          (a * ((s : ℝ) * (Fintype.card Idx : ℝ) * Rb * a))) := by gcongr
    _ = _ := by rw [← haa]; ring

section Assembly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- **The tensor evolution of `∇³u` gives the evolution inequality of `|∇³u|²`**, with constant
`6 n⁵ + 2 C₀`. -/
theorem thirdEvolutionOn_of_tensor {C₀ : ℝ} (hT : ThirdTensorEvolutionOn I M C₀) :
    ThirdEvolutionOn I M (thirdEvConst (Module.finrank ℝ E) C₀) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  intro D S hS Du u hu T₀ t hT₀ ht htD htu x
  obtain ⟨Tdot, hTd, hres⟩ := hT D S hS Du u hu t htD htu x
  let Idx := Fin (Module.finrank ℝ (TangentSpace I x))
  obtain ⟨b, horth⟩ := exists_orthonormal_basis (S.base.metric t) x
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := hu.sliceSmooth t (Du.regular_subset htu)
  -- realizations of the covariant derivatives
  have hreal : ∀ (s : ℕ) (B : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s),
      TotalNabla0SRealizes s (S.family.connection t) B (covStep (S.base.metric t) s B) := by
    intro s B X y slots
    rw [covStep_apply]
    exact totalNabla0SFun_apply_section s (metricCov (S.base.metric t)) X B y slots
  have hmc := solution_isMetricCompatible (I := I) S t
  -- inverse metrics in the basis
  let gInv : ℝ → Idx → Idx → ℝ := fun r => basisInvMetric (S.base.metric r) x b
  have hinv : ∀ r, MetricInverseInBasis (S.base.metric r) x b (gInv r) :=
    fun r => basisInvMetric_isInverse (S.base.metric r) x b
  have hinvId : MetricInverseInBasis (S.base.metric t) x b (identityInvMetric (Idx := Idx)) :=
    metricInverseInBasis_identity_of_orthonormal (S.base.metric t) b horth
  have hgInv : gInv t = identityInvMetric (Idx := Idx) :=
    MetricInverseInBasis.unique (S.base.metric t) x b _ _ (hinv t) hinvId
  let ric : Idx → Idx → ℝ := fun i j => S.ricciAt t x (vec2 (I := I) (b i) (b j))
  have hgInvDt : ∀ i j : Idx,
      HasDerivWithinAt (fun r : ℝ => gInv r i j)
        (2 * (∑ p : Idx, ∑ q : Idx, gInv t i p * gInv t j q * ric p q)) univ t := by
    intro i j
    let gdot : Idx → Idx → ℝ := fun p q => (-2 : ℝ) * ric p q
    have hraw : HasDerivAt (fun r : ℝ => gInv r i j)
        (-(∑ p : Idx, ∑ q : Idx, gInv t i p * gdot p q * gInv t q j)) t := by
      simpa only [gInv] using
        hasDerivAt_basisInvMetric (I := I) (fun r => S.base.metric r) gdot b
          (fun p q => by
            change HasDerivAt
              (fun r => (S.family.metric r).inner x (b p) (b q))
              ((-2 : ℝ) * S.ricciAt t x (vec2 (I := I) (b p) (b q))) t
            exact metricDerivAt (I := I) S hS ⟨t, htD⟩ x (b p) (b q)) i j
    have hterm : (∑ p : Idx, ∑ q : Idx, gInv t i p * gdot p q * gInv t q j) =
        ∑ p : Idx, ∑ q : Idx, (-2 : ℝ) * (gInv t i p * gInv t j q * ric p q) := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      simp only [gInv]
      rw [basisInvMetric_symm (I := I) (S.base.metric t) x b q j]
      dsimp only [gdot]
      ring
    apply (hraw.congr_deriv ?_).hasDerivWithinAt
    rw [hterm]
    simp only [← Finset.mul_sum]
    ring
  -- the time derivative of `|T|²`
  have hTc : ∀ I0 : Fin 3 → Idx,
      HasDerivWithinAt
        (fun r : ℝ => tensor0SComponent (I := I)
          (thirdCovTensor (S.base.metric r) (u r) x) (fun i => b i) I0)
        (tensor0SComponent (I := I) Tdot (fun i => b i) I0) univ t := by
    intro I0
    simp only [tensor0SComponent_apply]
    exact (hTd _).hasDerivWithinAt
  have hdt := hasDerivWithinAt_normSq0S_of_metric_variation (I := I) (s := 3) (x := x)
    (u := univ) (t := t) (g := fun r => S.base.metric r) (gInv := gInv)
    (gInvDt := fun i j => 2 * (∑ p : Idx, ∑ q : Idx, gInv t i p * gInv t j q * ric p q))
    (ric := ric) (T := fun r => thirdCovTensor (S.base.metric r) (u r) x)
    (Tdt := fun I0 => tensor0SComponent (I := I) Tdot (fun i => b i) I0) (Tdot := Tdot)
    (basis := b) hinv hgInvDt hTc (fun I0 => rfl) (fun i j => rfl)
  have hfun : (fun s => hess3NormSq (S.base.metric s) (u s) x) =
      fun r => normSq0S (S.base.metric r) x 3 (thirdCovTensor (S.base.metric r) (u r) x) :=
    funext fun s => hess3NormSq_eq_thirdCovTensor _ _ x
  have hd := hdt.hasDerivAt univ_mem
  rw [← hfun] at hd
  -- the Laplacian of `|T|²`
  set F : M → ℝ := fun y => normSq0S (S.base.metric t) y 3
    (thirdCovTensor (S.base.metric t) (u t) y) with hFdef
  have hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F :=
    DifferentialGeometry.Tensor.RSTensor.normSq0S_smooth (S.base.metric t)
      (thirdCovTensor (S.base.metric t) (u t))
  have hFeq : hess3NormSq (S.base.metric t) (u t) = F :=
    funext fun y => hess3NormSq_eq_thirdCovTensor _ _ y
  let X : Idx → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    fun i => (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x (b i)).choose
  have hfields : SmoothBasisFieldsAt (I := I) b X := fun i =>
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x (b i)).choose_spec
  have hdu : DuFieldRealizes (I := I) F (duSec (I := I) F hF) := duSec_realizes (I := I) F hF
  have hHess := hessianSec_realizesAt (I := I) (S.family.connection t)
    (connSmoothInf (I := I) S t) F hF x
  have hlapReal := scalarLap_smooth (I := I) (S.family.connection t)
    (connSmoothInf (I := I) S t) (S.base.metric t) hmc (x := x) F hF
  have hlapBasis := ScalarLaplacianRealizesTraceAt.toInBasis (I := I) (S.family.connection t)
    (S.base.metric t) b (identityInvMetric (Idx := Idx)) hinvId F _ hlapReal
  have hlap : laplacianAt (flowG S) t F x =
      metricTrace0S2InBasis (I := I) b (identityInvMetric (Idx := Idx))
        (hessianSec (I := I) (S.family.connection t) (connSmoothInf (I := I) S t) F hF x)
        Fin.elim0 := by
    with_unfolding_all exact hlapBasis
  have hsplit := tensorNormBochnerSplit_mc (I := I) (s := 3) (S.family.connection t)
    (S.base.metric t) hmc b (identityInvMetric (Idx := Idx)) hinvId X hfields
    (thirdCovTensor (S.base.metric t) (u t))
    (covStep (S.base.metric t) 3 (thirdCovTensor (S.base.metric t) (u t)))
    (covStep (S.base.metric t) 4
      (covStep (S.base.metric t) 3 (thirdCovTensor (S.base.metric t) (u t))))
    (hreal 3 _) (hreal 4 _) (duSec (I := I) F hF)
    (fun y => hessianSec (I := I) (S.family.connection t) (connSmoothInf (I := I) S t) F hF y)
    hdu hHess
  -- rewrite the parabolic operator
  rw [parabolicOperatorWithDrift_eq, heatOperatorWithDrift_zero_drift, heatOperator_eq_laplacianAt,
    hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hT₀) t ht), hFeq, hlap, hsplit]
  have h4 : hess4NormSq (S.base.metric t) (u t) x = normSq0S (S.base.metric t) x (3 + 1)
      (covStep (S.base.metric t) 3 (thirdCovTensor (S.base.metric t) (u t)) x) := by
    rw [hess4NormSq_eq _ hf, thirdCovTensor_of_smooth _ hf]
  rw [h4, hgInv, ← hFeq]
  -- the metric-variation term
  have e3 := hess3NormSq_eq_thirdCovTensor (S.base.metric t) (u t) x
  have hcn : compNormSqMulti (fun I0 : Fin 3 → Idx => tensor0SComponent (I := I)
      (thirdCovTensor (S.base.metric t) (u t) x) (fun i => b i) I0) =
      hess3NormSq (S.base.metric t) (u t) x := by
    rw [e3]
    simpa only [tensor0SComponent_apply] using
      compNormSqMulti_orthoBasis_eq_normSq0S (S.base.metric t) b horth
        (thirdCovTensor (S.base.metric t) (u t) x)
  have hR0 : curvDerivNorm 0 (S.base.metric t) x =
      Real.sqrt (normSq0S (S.base.metric t) x 4 (metricRm04At (S.base.metric t) x)) := by
    change Real.sqrt (normSq0S (S.base.metric t) x 4 (metricRm04 (S.base.metric t) x)) = _
    rw [metricRm04_apply]
  have hcard : (Fintype.card Idx : ℝ) = (Module.finrank ℝ E : ℝ) := by
    rw [Fintype.card_fin]
    rfl
  have hRic : ∀ p q : Idx, |ric p q| ≤
      (Module.finrank ℝ E : ℝ) * curvDerivNorm 0 (S.base.metric t) x := by
    intro p q
    have h := metricRicciComp_le (I := I) (g := S.base.metric t) b horth p q
    rw [hR0, ← hcard]
    exact h
  have hRn : 0 ≤ curvDerivNorm 0 (S.base.metric t) x := Real.sqrt_nonneg _
  have hP := abs_metricVariationContract_identity_le ric
    (fun I0 : Fin 3 → Idx => tensor0SComponent (I := I)
      (thirdCovTensor (S.base.metric t) (u t) x) (fun i => b i) I0)
    (Rb := (Module.finrank ℝ E : ℝ) * curvDerivNorm 0 (S.base.metric t) x)
    (by positivity) hRic
  rw [hcn, Fintype.card_fun, Nat.cast_pow, hcard, Fintype.card_fin] at hP
  -- the reaction term
  have hQ := abs_inner0S_le (S.base.metric t) x 3
    (Tdot - metricTrace0S2TensorInBasis (I := I) b (identityInvMetric (Idx := Idx))
      (covStep (S.base.metric t) 4
        (covStep (S.base.metric t) 3 (thirdCovTensor (S.base.metric t) (u t))) x))
    (thirdCovTensor (S.base.metric t) (u t) x)
  rw [← e3] at hQ
  have hres' := hres b horth
  rw [inner0S_sub_left] at hQ
  set a := Real.sqrt (hess3NormSq (S.base.metric t) (u t) x) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have haa : a * a = hess3NormSq (S.base.metric t) (u t) x :=
    Real.mul_self_sqrt (hess3NormSq_nonneg _ _ _)
  have hQ' := hQ.trans (mul_le_mul_of_nonneg_right hres' ha0)
  set R := curvDerivNorm 0 (S.base.metric t) x with hR
  set R1 := curvDerivNorm 1 (S.base.metric t) x with hR1
  set hh := Real.sqrt (hessNormSq (S.base.metric t) (u t) x) with hhh
  have hR1n : 0 ≤ R1 := Real.sqrt_nonneg _
  have hhn : 0 ≤ hh := Real.sqrt_nonneg _
  have hextra : 0 ≤ 6 * (Module.finrank ℝ E : ℝ) ^ 5 * (R1 * hh * a) := by positivity
  rw [← haa] at hP ⊢
  unfold thirdEvConst
  have hl1 := le_abs_self (metricVariationContract (identityInvMetric (Idx := Idx)) ric
    (fun I0 : Fin 3 → Idx => tensor0SComponent (I := I)
      (thirdCovTensor (S.base.metric t) (u t) x) (fun i => b i) I0)
    (fun J0 : Fin 3 → Idx => tensor0SComponent (I := I)
      (thirdCovTensor (S.base.metric t) (u t) x) (fun i => b i) J0))
  have hl2 := le_abs_self (inner0S (S.base.metric t) x 3 Tdot
      (thirdCovTensor (S.base.metric t) (u t) x) -
    inner0S (S.base.metric t) x 3
      (metricTrace0S2TensorInBasis (I := I) b (identityInvMetric (Idx := Idx))
        (covStep (S.base.metric t) 4
          (covStep (S.base.metric t) 3 (thirdCovTensor (S.base.metric t) (u t))) x))
      (thirdCovTensor (S.base.metric t) (u t) x))
  simp only [Nat.cast_ofNat] at hP
  linarith [hP, hQ', hextra, hl1, hl2]

end Assembly

universe u uE

/-- **Child (tensor evolution of `∇³u`).** In every dimension `n` there is `C₀ ≥ 0` such that on
every manifold modelled on an `n`-dimensional inner product space, for every Ricci flow and every
solution `u` of the heat equation, `|∂_t ∇³u - Δ ∇³u| ≤ C₀ (|Rm| |∇³u| + |∇Rm| |∇²u|)` at the
times regular for both (`ThirdTensorEvolutionOn`). -/
def ThirdTensorEvolutionStatement : Prop :=
  ∀ n : ℕ, ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
        [T2Space M] [SigmaCompactSpace M], ThirdTensorEvolutionOn 𝓘(ℝ, E) M C₀

/-- **The order-three child `ThirdOrderHeatStatement`** from the tensor evolution of `∇³u`, with
the proved joint smoothness `thirdJointSmooth`. -/
theorem thirdOrderHeat_of_tensorEvolution (h : ThirdTensorEvolutionStatement.{u, uE}) :
    ThirdOrderHeatStatement.{u, uE} := by
  intro n
  obtain ⟨C₀, hC₀, hn⟩ := h n
  refine ⟨thirdEvConst n C₀, thirdEvConst_nonneg n hC₀, ?_⟩
  intro E _ _ _ hE M _ _ _ _ _
  refine ⟨thirdJointSmooth E M, ?_⟩
  have h3 := thirdEvolutionOn_of_tensor (hn E hE M)
  rwa [hE] at h3

end Bamler.StdParabolic
