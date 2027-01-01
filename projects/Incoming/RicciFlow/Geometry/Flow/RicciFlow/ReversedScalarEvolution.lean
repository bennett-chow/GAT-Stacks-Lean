/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarUniqueness
import Mathlib.Topology.ContinuousMap.Compact

/-! # Coherent bounded scalar physical and H1 evolution -/
noncomputable section
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
namespace DifferentialGeometry.PDE.RicciFlow

private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

private lemma scalar_mass_coercivity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (f : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
    (Real.sqrt (C ^ Module.finrank ℝ E))⁻¹ * ‖f‖ ^ 2 ≤
      scalarL2MetricFamilyMass q g hb t f f := by
  have hC : 0 < C := zero_lt_one.trans_le (hb t t.property).1
  have hV : 0 < Real.sqrt (C ^ Module.finrank ℝ E) := Real.sqrt_pos.2 (pow_pos hC _)
  have hμ : riemannianVolumeMeasure I M q ≤
      ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) •
        riemannianVolumeMeasure I M (g t) :=
    volumeMeasure_le (g t) q hC
      (fun x v => ((metricUniformEquivalentOn_symm (hb t t.property)).2 x (mem_univ x) v).2)
  have hf := (scalarL2MetricFamilyMass_pair q g hb t f f).1
  have hh := integral_mono_measure hμ (ae_of_all _ fun x => mul_self_nonneg (f x))
    (hf.smul_measure ENNReal.ofReal_ne_top)
  have hn : (∫ x, f x * f x ∂riemannianVolumeMeasure I M q) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    rfl
  rw [hn, integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul,
    ← (scalarL2MetricFamilyMass_pair q g hb t f f).2] at hh
  exact (inv_mul_le_iff₀ hV).2 hh

private lemma norm_le_from_square {X : Type*} [SeminormedAddCommGroup X]
    (x y : X) {a : ℝ} (ha : 0 ≤ a) (h : ‖x‖ ^ 2 ≤ a * ‖y‖ ^ 2) :
    ‖x‖ ≤ (a + 1) * ‖y‖ := by
  have hc : a ≤ (a + 1) ^ 2 := by nlinarith only [sq_nonneg a, ha]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

private lemma physical_norm_bound
    {L : Type*} [SeminormedAddCommGroup L]
    (x u : L) {a k T t mass : ℝ} (ha : 0 < a) (hk : 0 ≤ k)
    (ht : 0 ≤ t) (htT : t ≤ T) (d : ℝ → ℝ) (hd : ∀ r, 0 ≤ d r)
    (hco : a⁻¹ * ‖x‖ ^ 2 ≤ mass)
    (hbound : mass + 2 * (∫ r in (0 : ℝ)..t, d r) ≤ ‖u‖ ^ 2 * Real.exp (k * t)) :
    ‖x‖ ≤ (a * Real.exp (k * T) + 1) * ‖u‖ := by
  have hn := intervalIntegral.integral_nonneg_of_ae ht (ae_of_all volume hd)
  have hm : mass ≤ ‖u‖ ^ 2 * Real.exp (k * t) := by linarith
  have hh := mul_le_mul_of_nonneg_left hco ha.le
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hh
  have he : Real.exp (k * t) ≤ Real.exp (k * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hk)
  have hs : ‖x‖ ^ 2 ≤ (a * Real.exp (k * T)) * ‖u‖ ^ 2 := by
    calc
      _ ≤ a * mass := hh
      _ ≤ a * (‖u‖ ^ 2 * Real.exp (k * t)) := mul_le_mul_of_nonneg_left hm ha.le
      _ ≤ a * (‖u‖ ^ 2 * Real.exp (k * T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg _)) ha.le
      _ = _ := by ring
  exact norm_le_from_square _ _ (mul_nonneg ha.le (Real.exp_pos _).le) hs

private lemma native_selection_linear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let f := fun t => -scalarMetricFamilyEnergy q g hb t
    let j := scalarH1ToL2 q
    let J := scalarL2MetricFamilyMass q g hb
    ∀ (W : Lp ℝ 2 (riemannianVolumeMeasure I M q) → timeL2 (TensorH1Compl q 0 0) T)
      (p : Lp ℝ 2 (riemannianVolumeMeasure I M q) → timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T)
      (v : Lp ℝ 2 (riemannianVolumeMeasure I M q)
        → Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      (∀ u, (p u).toFun =ᵐ[ν] (fun t => m (pt t) (W u t))) →
      (∀ u, (p u).deriv =ᵐ[ν] (fun t => f (pt t) (W u t))) →
      (∀ u, (p u).initial = (innerSL ℝ u).comp j) →
      (∀ u t z, J t (v u t) (j z) = (p u).toFun t z) →
      (∀ u, Continuous (v u)) →
      (∀ u w, v (u + w) = v u + v w) ∧ (∀ (a : ℝ) u, v (a • u) = a • v u) := by
  intro q g ν pt m f j J W p v hp hd hp0 hvp hc
  have hadd (u w : Lp ℝ 2 (riemannianVolumeMeasure I M q)) : v (u + w) = v u + v w := by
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
    have hmV (t : Icc (0 : ℝ) T) (z : TensorH1Compl q 0 0) :
        J t ((v u + v w) t) (j z) = (p u + p w).toFun t z := by
      rw [timeH1.toFun_add _ _ t.property]
      simp only [Pi.add_apply, map_add, add_apply]
      exact congrArg₂ (· + ·) (hvp u t z) (hvp w t z)
    exact native_reversed_scalar_mass_trace_unique S hS hT hKS hreg hb hSc
      (W (u + w)) (W u + W w) (p (u + w)) (p u + p w)
      (hp (u + w)) hm (hd (u + w)) hf hi (v (u + w)) (v u + v w)
      (hc (u + w)) ((hc u).add (hc w)) (hvp (u + w)) hmV
  have hsmul (a : ℝ) (u : Lp ℝ 2 (riemannianVolumeMeasure I M q)) : v (a • u) = a • v u := by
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
    have hmV (t : Icc (0 : ℝ) T) (z : TensorH1Compl q 0 0) :
        J t ((a • v u) t) (j z) = (a • p u).toFun t z := by
      rw [timeH1.toFun_smul _ _ t.property]
      simp only [Pi.smul_apply, map_smul, smul_apply]
      exact congrArg (fun x : ℝ => a • x) (hvp u t z)
    exact native_reversed_scalar_mass_trace_unique S hS hT hKS hreg hb hSc
      (W (a • u)) (a • W u) (p (a • u)) (a • p u)
      (hp (a • u)) hm (hd (a • u)) hf hi (v (a • u)) (a • v u)
      (hc (a • u)) ((hc u).const_smul a) (hvp (a • u)) hmV
  exact ⟨hadd, hsmul⟩

private lemma native_selection_data
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let f := fun t => -scalarMetricFamilyEnergy q g hb t
    let j := scalarH1ToL2 q
    let e := scalarMetricFamilyEnergy q g hb
    ∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
      ∃ W : timeL2 (TensorH1Compl q 0 0) T, ‖W‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
        ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
          p.toFun =ᵐ[ν] (fun t => m (pt t) (W t)) ∧
          p.deriv =ᵐ[ν] (fun t => f (pt t) (W t)) ∧
          p.initial = (innerSL ℝ u).comp j ∧
          ∃ v : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M q),
            (fun t => v (pt t)) =ᵐ[ν] (fun t => j (W t)) ∧
            (∀ t z, scalarL2MetricFamilyMass q g hb t (v t) (j z) = p.toFun t z) ∧
            Continuous v ∧ v ⟨0, le_rfl, hT.le⟩ = u ∧
            Integrable (fun t => e (pt t) (W t) (W t)) ν ∧
            (∀ t : Icc (0 : ℝ) T,
              scalarL2MetricFamilyMass q g hb t (v t) (v t) +
                2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (W r) (W r)) ≤
                ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) := by
  intro q g ν pt m f j e
  let A0 := (Real.sqrt (C ^ Module.finrank ℝ E) * C) * (T + 1 / 2) * Real.exp (KS * T)
  refine ⟨max 1 A0, le_max_left _ _, fun u => ?_⟩
  obtain ⟨W, hW, _hweak, p, hp, hd, hp0, _hIE, _hIR, _EE, _hAC, _hEC, _hEA, _hE0,
    _hn, _hED, _hFTC, _hTest, _hUnique, v, hva, hvp, _hvc, _hvw, _hve, hv0,
    _hvt, _hvtr, _hvu, hc, _heq, hId, hbound⟩ :=
    exists_native_reversed_scalar_continuous_energy S hS hT hKS hreg hb hSc u
  have hWa : ‖W‖ ^ 2 ≤ A0 * ‖u‖ ^ 2 := by
    calc
      _ ≤ _ := hW
      _ = _ := by ring
  exact ⟨W, hWa.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)),
    p, hp, hd, hp0, v, hva, hvp, hc, hv0, hId, hbound⟩

/-- Coherent bounded linear scalar physical and H1 evolutions on the original carriers. -/
theorem exists_native_reversed_scalar_evolution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let j := scalarH1ToL2 q
    let J := scalarL2MetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    ∃ P : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      ∃ Q : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
          timeL2 (TensorH1Compl q 0 0) T,
        ∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
          ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
        ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
          p.toFun =ᵐ[ν] (fun t => m (pt t) (Q u t)) ∧
          p.deriv =ᵐ[ν] (fun t => -e (pt t) (Q u t)) ∧
          p.initial = (innerSL ℝ u).comp j ∧
          (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
          (∀ t z, J t ((P u) t) (j z) = p.toFun t z) ∧
          (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
          Integrable (fun t => e (pt t) (Q u t) (Q u t)) ν ∧
          (∀ t : Icc (0 : ℝ) T,
              J t ((P u) t) ((P u) t) +
                2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (Q u r) (Q u r)) ≤
                ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) := by
  classical
  intro q g ν pt m j J e
  obtain ⟨A, hA1, hw⟩ := native_selection_data S hS hT hKS hreg hb hSc
  choose W hW p hp hd hp0 v hva hvp hc hv0 hId hbound using hw
  let V (u : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)) := ⟨v u, hc u⟩
  obtain ⟨hadd, hsmul⟩ := native_selection_linear S hS hT hKS hreg hb hSc
    W p v hp hd hp0 hvp hc
  let Vlin : Lp ℝ 2 (riemannianVolumeMeasure I M q) →ₗ[ℝ]
      C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)) := {
    toFun := V
    map_add' := fun u w => by
      apply ContinuousMap.ext
      intro t
      exact congrFun (hadd u w) t
    map_smul' := fun a u => by
      apply ContinuousMap.ext
      intro t
      exact congrFun (hsmul a u) t }
  let L := Real.sqrt (C ^ Module.finrank ℝ E)
  have hC : 0 < C := zero_lt_one.trans_le (hb 0 ⟨le_rfl, hT.le⟩).1
  have hL : 0 < L := Real.sqrt_pos.2 (pow_pos hC _)
  let Bop := L * Real.exp (KS * T) + 1
  have hBop : 0 ≤ Bop := by dsimp only [Bop]; positivity
  have hN (u : Lp ℝ 2 (riemannianVolumeMeasure I M q)) (t : Icc (0 : ℝ) T) :
      ‖v u t‖ ≤ Bop * ‖u‖ :=
    physical_norm_bound (v u t) u hL hKS t.property.1 t.property.2
      (fun r => e (pt r) (W u r) (W u r))
      (fun r => (scalarMetricFamilyForms_norm q g hb (pt r) (W u r)).2.1)
      (scalar_mass_coercivity q g hb t (v u t)) (hbound u t)
  have hNV (u : Lp ℝ 2 (riemannianVolumeMeasure I M q)) : ‖Vlin u‖ ≤ Bop * ‖u‖ :=
    ((Vlin u).norm_le (mul_nonneg hBop (norm_nonneg _))).mpr (hN u)
  let P := Vlin.mkContinuous Bop hNV
  have hWadd (u w : Lp ℝ 2 (riemannianVolumeMeasure I M q)) : W (u + w) = W u + W w := by
    apply Lp.ext
    filter_upwards [hva (u + w), hva u, hva w, Lp.coeFn_add (W u) (W w)]
      with t huvw hu hw hsum
    apply scalarH1ToL2_injective q
    change j (W (u + w) t) = j ((W u + W w) t)
    rw [hsum, Pi.add_apply, map_add, ← hu, ← hw, ← huvw, hadd]
    rfl
  have hWsmul (a : ℝ) (u : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      W (a • u) = a • W u := by
    apply Lp.ext
    filter_upwards [hva (a • u), hva u, Lp.coeFn_smul a (W u)] with t hau hu hsm
    apply scalarH1ToL2_injective q
    change j (W (a • u) t) = j ((a • W u) t)
    rw [hsm, Pi.smul_apply, map_smul, ← hu, ← hau, hsmul]
    rfl
  let Qlin : Lp ℝ 2 (riemannianVolumeMeasure I M q) →ₗ[ℝ] timeL2 (TensorH1Compl q 0 0) T := {
    toFun := W
    map_add' := hWadd
    map_smul' := hWsmul }
  have hnorm (u : Lp ℝ 2 (riemannianVolumeMeasure I M q)) : ‖Qlin u‖ ≤ Real.sqrt A * ‖u‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hA1)]
    exact hW u
  let Q := Qlin.mkContinuous (Real.sqrt A) hnorm
  exact ⟨P, Q, A, hA1, fun u => ⟨hW u, p u, hp u, hd u, hp0 u, hva u, hvp u,
    hv0 u, hId u, hbound u⟩⟩

end DifferentialGeometry.PDE.RicciFlow
