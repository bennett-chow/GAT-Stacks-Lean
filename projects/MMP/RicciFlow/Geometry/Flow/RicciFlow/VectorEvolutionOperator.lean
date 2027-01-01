/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorEnergyBound
import RicciFlow.Geometry.Flow.RicciFlow.VectorMassUniqueness
import Mathlib.Topology.ContinuousMap.Compact

/-! # Bounded linear evolution on the original vector L2 carrier -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
private lemma norm_le_from_square {X : Type*} [SeminormedAddCommGroup X]
    (x y : X) {a : ℝ} (ha : 0 ≤ a) (h : ‖x‖ ^ 2 ≤ a * ‖y‖ ^ 2) :
    ‖x‖ ≤ (a + 1) * ‖y‖ := by
  have hc : a ≤ (a + 1) ^ 2 := by nlinarith only [sq_nonneg a, ha]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private lemma native_selection_linear
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    let j := TensorH1ComplToTensorL2 q 1 0
    let J := vectorL2FamilyMass q g hb
    ∀ (W : TensorL2 1 0 q → timeL2 (TensorH1Compl q 1 0) T)
      (p : TensorL2 1 0 q → timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T)
      (v : TensorL2 1 0 q → Icc (0 : ℝ) T → TensorL2 1 0 q),
      (∀ u, (p u).toFun =ᵐ[ν] (fun t => m (pt t) (W u t))) →
      (∀ u, (p u).deriv =ᵐ[ν] (fun t => f (pt t) (W u t))) →
      (∀ u, (p u).initial = (innerSL ℝ u).comp j) →
      (∀ u t z, J t (v u t) (j z) = (p u).toFun t z) →
      (∀ u, Continuous (v u)) →
      (∀ u w, v (u + w) = v u + v w) ∧ (∀ (a : ℝ) u, v (a • u) = a • v u) := by
  intro q g ν pt m f j J W p v hp hd hp0 hvp hc
  have hadd (u w : TensorL2 1 0 q) : v (u + w) = v u + v w := by
    have hm : (p u + p w).toFun =ᵐ[ν] (fun t => m (pt t) ((W u + W w) t)) := by
      filter_upwards [hp u, hp w, Lp.coeFn_add (W u) (W w),
        ae_restrict_mem measurableSet_Icc] with t hu hw hsum ht
      rw [timeH1.toFun_add _ _ ht, hu, hw, hsum, Pi.add_apply, map_add]
    have hf : (p u + p w).deriv =ᵐ[ν] (fun t => f (pt t) ((W u + W w) t)) := by
      rw [timeH1.deriv_add]
      filter_upwards [hd u, hd w, Lp.coeFn_add (p u).deriv (p w).deriv,
        Lp.coeFn_add (W u) (W w)] with t hu hw hpadd hsum
      rw [hpadd, Pi.add_apply, hu, hw, hsum, Pi.add_apply, map_add]
    have hi : (p (u + w)).initial = (p u + p w).initial := by
      rw [timeH1.initial_add, hp0, hp0, hp0]
      ext z
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, add_apply, inner_add_left]
    have hmV (t : Icc (0 : ℝ) T) (z : TensorH1Compl q 1 0) :
        J t ((v u + v w) t) (j z) = (p u + p w).toFun t z := by
      rw [timeH1.toFun_add _ _ t.property]
      simp only [Pi.add_apply, map_add, add_apply]
      exact congrArg₂ (· + ·) (hvp u t z) (hvp w t z)
    exact native_vector_mass_trace_unique S hS hT hKR hKS hreg hb hA hR hSc
      (W (u + w)) (W u + W w) (p (u + w)) (p u + p w)
      (hp (u + w)) hm (hd (u + w)) hf hi (v (u + w)) (v u + v w)
      (hc (u + w)) ((hc u).add (hc w)) (hvp (u + w)) hmV
  have hsmul (a : ℝ) (u : TensorL2 1 0 q) : v (a • u) = a • v u := by
    have hm : (a • p u).toFun =ᵐ[ν] (fun t => m (pt t) ((a • W u) t)) := by
      filter_upwards [hp u, Lp.coeFn_smul a (W u),
        ae_restrict_mem measurableSet_Icc] with t hu hsm ht
      rw [timeH1.toFun_smul _ _ ht, hu, hsm, Pi.smul_apply, map_smul]
    have hf : (a • p u).deriv =ᵐ[ν] (fun t => f (pt t) ((a • W u) t)) := by
      rw [timeH1.deriv_smul]
      filter_upwards [hd u, Lp.coeFn_smul a (p u).deriv,
        Lp.coeFn_smul a (W u)] with t hu hps hsm
      rw [hps, Pi.smul_apply, hu, hsm, Pi.smul_apply, map_smul]
    have hi : (p (a • u)).initial = (a • p u).initial := by
      rw [timeH1.initial_smul, hp0, hp0]
      ext z
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_apply,
        real_inner_smul_left, smul_eq_mul]
    have hmV (t : Icc (0 : ℝ) T) (z : TensorH1Compl q 1 0) :
        J t ((a • v u) t) (j z) = (a • p u).toFun t z := by
      rw [timeH1.toFun_smul _ _ t.property]
      simp only [Pi.smul_apply, map_smul, smul_apply]
      exact congrArg (fun x : ℝ => a • x) (hvp u t z)
    exact native_vector_mass_trace_unique S hS hT hKR hKS hreg hb hA hR hSc
      (W (a • u)) (a • W u) (p (a • u)) (a • p u)
      (hp (a • u)) hm (hd (a • u)) hf hi (v (a • u)) (a • v u)
      (hc (a • u)) ((hc u).const_smul a) (hvp (a • u)) hmV
  exact ⟨hadd, hsmul⟩

theorem exists_native_vector_evolution
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    let j := TensorH1ComplToTensorL2 q 1 0
    let F := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hb t t.property)
    let e := vectorMetricFamilyEnergy q g hb hA
    ∃ P : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
      ∃ A : ℝ, 1 ≤ A ∧ ∀ u : TensorL2 1 0 q,
      ∃ W : timeL2 (TensorH1Compl q 1 0) T, ‖W‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
        ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
          p.toFun =ᵐ[ν] (fun t => m (pt t) (W t)) ∧
          p.deriv =ᵐ[ν] (fun t => f (pt t) (W t)) ∧
          p.initial = (innerSL ℝ u).comp j ∧
          (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (W t)) ∧
          (∀ t z, vectorL2FamilyMass q g hb t ((P u) t) (j z) = p.toFun t z) ∧
          (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
          Integrable (fun t => e (pt t) (W t) (W t)) ν ∧
          (∀ t : Icc (0 : ℝ) T,
              ‖F t ((P u) t)‖ ^ 2 + 2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (W r) (W r)) ≤
                ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ)))
 := by
  classical
  intro q g ν pt m f j F e
  let J := vectorL2FamilyMass q g hb
  obtain ⟨A, hA1, hw⟩ := exists_native_vector_energy_bound S hS hT hKR hKS
    hreg hb hA hR hSc
  choose W hW p hp hd hp0 v hva hvp hc hv0 hId hbound using hw
  let V (u : TensorL2 1 0 q) : C(Icc (0 : ℝ) T, TensorL2 1 0 q) := ⟨v u, hc u⟩
  obtain ⟨hadd, hsmul⟩ := native_selection_linear S hS hT hKR hKS hreg hb hA hR hSc
    W p v hp hd hp0 hvp hc
  let Vlin : TensorL2 1 0 q →ₗ[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q) := {
    toFun := V
    map_add' := fun u w => by ext t; exact congrFun (hadd u w) t
    map_smul' := fun a u => by ext t; exact congrFun (hsmul a u) t }
  obtain ⟨L, hL, hbd⟩ := vectorL2FamilyMass_bounds q g hb hR hSc hKR hKS
  let Bop := L * Real.exp (KS * T) + 1
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hBop : 0 ≤ Bop := by dsimp only [Bop]; positivity
  have hN (u : TensorL2 1 0 q) (t : Icc (0 : ℝ) T) : ‖v u t‖ ≤ Bop * ‖u‖ := by
    have he (r : ℝ) : 0 ≤ e (pt r) (W u r) (W u r) :=
      (vectorH1Energy_self (g (pt r))
        (vectorH1MetricEquiv q (g (pt r)) (hb _ (pt r).property) (hA _ (pt r).property)
          (W u r))).1
    have hn := intervalIntegral.integral_nonneg_of_ae t.property.1 (ae_of_all volume he)
    have hbnd := hbound u t
    have hpE : ‖F t (v u t)‖ ^ 2 ≤ ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ)) := by
      nlinarith only [hn, hbnd]
    have hco := (hbd t (v u t) (v u t)).2.2.1
    change L⁻¹ * ‖v u t‖ ^ 2 ≤ ⟪F t (v u t), F t (v u t)⟫_ℝ at hco
    rw [real_inner_self_eq_norm_sq] at hco
    have hco' := mul_le_mul_of_nonneg_left hco hLp.le
    rw [← mul_assoc, mul_inv_cancel₀ hLp.ne', one_mul] at hco'
    have hexp : Real.exp (KS * (t : ℝ)) ≤ Real.exp (KS * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hKS)
    have hsq : ‖v u t‖ ^ 2 ≤ (L * Real.exp (KS * T)) * ‖u‖ ^ 2 := by
      calc
        _ ≤ L * ‖F t (v u t)‖ ^ 2 := hco'
        _ ≤ L * (‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) :=
          mul_le_mul_of_nonneg_left hpE hLp.le
        _ ≤ L * (‖u‖ ^ 2 * Real.exp (KS * T)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (sq_nonneg _)) hLp.le
        _ = _ := by ring
    exact norm_le_from_square _ _ (mul_nonneg hLp.le (Real.exp_pos _).le) hsq
  have hNV (u : TensorL2 1 0 q) : ‖Vlin u‖ ≤ Bop * ‖u‖ :=
    ((Vlin u).norm_le (mul_nonneg hBop (norm_nonneg _))).mpr (hN u)
  let P := Vlin.mkContinuous Bop hNV
  refine ⟨P, A, hA1, fun u => ?_⟩
  exact ⟨W u, hW u, p u, hp u, hd u, hp0 u, hva u, hvp u, hv0 u, hId u, hbound u⟩

end DifferentialGeometry.PDE.RicciFlow
