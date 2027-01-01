/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorL2FamilyMass
import RicciFlow.Geometry.Flow.RicciFlow.VectorMassTrace
import RicciFlow.Analysis.Parabolic.TimeSobolev.MovingMassZero

/-! # Uniqueness of the actual moving weak vector trajectory -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

theorem native_vector_mass_trace_unique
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
    ∀ (W₁ W₂ : timeL2 (TensorH1Compl q 1 0) T)
      (p₁ p₂ : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T),
      p₁.toFun =ᵐ[ν] (fun t => m (pt t) (W₁ t)) →
      p₂.toFun =ᵐ[ν] (fun t => m (pt t) (W₂ t)) →
      p₁.deriv =ᵐ[ν] (fun t => f (pt t) (W₁ t)) →
      p₂.deriv =ᵐ[ν] (fun t => f (pt t) (W₂ t)) →
      p₁.initial = p₂.initial →
      ∀ (v₁ v₂ : Icc (0 : ℝ) T → TensorL2 1 0 q),
        Continuous v₁ → Continuous v₂ →
        (∀ t z, J t (v₁ t) (j z) = p₁.toFun t z) →
        (∀ t z, J t (v₂ t) (j z) = p₂.toFun t z) → v₁ = v₂
 := by
  intro q g ν pt m f j J W₁ W₂ p₁ p₂ hp₁ hp₂ hd₁ hd₂ hinit v₁ v₂ hv₁ hv₂ hm₁ hm₂
  let F := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hb t t.property)
  let e := vectorMetricFamilyEnergy q g hb hA
  let R := vectorL2FamilyMassRate q g hb hR hSc
  have hv := reversed_vectorL2FamilyMass_variation S hS hT hKR hKS hreg hb hR hSc
  dsimp only at hv
  obtain ⟨L, hL, hbd⟩ := vectorL2FamilyMass_bounds q g hb hR hSc hKR hKS
  obtain ⟨LJ, hLJ, hLip⟩ := hv.2.2
  have hJ : Continuous J := by
    have hl : LipschitzWith ⟨LJ, zero_le_one.trans hLJ⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  let Drev : RealTimeInterval := {
    carrier := {t : ℝ | c - t ∈ D.carrier}
    regular := {t : ℝ | c - t ∈ D.regular}
    initial := c - D.initial
    initial_mem := by
      change c - (c - D.initial) ∈ D.carrier
      simpa only [sub_sub_cancel] using D.initial_mem
    regular_subset := fun _ ht => D.regular_subset ht
    regular_isOpen := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
    regular_mem_nhds := by
      intro t ht
      exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (D.regular_mem_nhds ht) }
  have hg : MetricFamilySmoothOn Drev g :=
    hS.smoothMetric.comp_time (contDiff_const.sub contDiff_id).contDiffOn
      (continuous_const.sub continuous_id).continuousOn (fun _ ht => ht) (fun _ ht => ht)
  have hc := vectorL2FamilyMass_continuous q g hb hR hSc hg hreg hKR hKS
  have hRc (a b : TensorL2 1 0 q) : Continuous (fun t => R t a b) := by
    have hh := hc.2.comp ((continuous_id : Continuous (fun t : Icc (0 : ℝ) T => t)).prodMk
      (continuous_const (y := (a, b))))
    exact hh
  have hRb (t : Icc (0 : ℝ) T) : ‖R t‖ ≤ L := by
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (zero_le_one.trans hL)
    intro a b
    exact (hbd t a b).2.1
  have hsym (t : Icc (0 : ℝ) T) (a b : TensorL2 1 0 q) : J t a b = J t b a :=
    (hbd t a b).2.2.2.1
  have hsame (t : Icc (0 : ℝ) T) (a b : TensorH1Compl q 1 0) :
      J t (j a) (j b) = m t a b := vectorL2FamilyMass_h1 q g hb hA t a b
  have hcancel (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) :
      2 * f t a a - R t (j a) (j a) = -2 * e t a a -
        vectorL2ScalarForm (g t) (hSc t t.property) (F t (j a)) (F t (j a)) := by
    have he := congrArg (fun K => K a)
      (vectorH1MetricEquiv_toL2 q (g t) (hb t t.property) (hA t t.property))
    change TensorH1ComplToTensorL2 (g t) 1 0
      (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a) = F t (j a) at he
    have hf : f t a a = vectorL2RicciForm (g t) (hR t t.property)
        (F t (j a)) (F t (j a)) - e t a a := by
      change vectorL2RicciForm (g t) (hR t t.property)
        (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a))
        (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)) - e t a a = _
      rw [he]
    have hr : R t (j a) (j a) = 2 * vectorL2RicciForm (g t) (hR t t.property)
        (F t (j a)) (F t (j a)) +
        vectorL2ScalarForm (g t) (hSc t t.property) (F t (j a)) (F t (j a)) := by
      simp [R, vectorL2FamilyMassRate, F, two_smul, two_mul]
    rw [hf, hr]
    ring
  -- Compare the physical trajectories through the actual difference equation.
  let W := W₁ - W₂
  let p := p₁ + (-1 : ℝ) • p₂
  have hpf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      p.toFun t = p₁.toFun t - p₂.toFun t := by
    dsimp only [p]
    rw [timeH1.toFun_add _ _ ht, timeH1.toFun_smul _ _ ht, neg_one_smul, sub_eq_add_neg]
  have hmass : p.toFun =ᵐ[ν] (fun t => (J (pt t) (j (W t))).comp j) := by
    filter_upwards [hp₁, hp₂, Lp.coeFn_sub W₁ W₂, ae_restrict_mem measurableSet_Icc]
      with t h₁ h₂ hW ht
    rw [hpf t ht, h₁, h₂]
    change m (pt t) (W₁ t) - m (pt t) (W₂ t) = (J (pt t) (j (W t))).comp j
    have hw : W t = W₁ t - W₂ t := hW
    rw [hw, ← map_sub]
    ext z
    exact (hsame _ _ z).symm
  have hder : p.deriv =ᵐ[ν] (fun t => f (pt t) (W t)) := by
    have hd : p.deriv = p₁.deriv - p₂.deriv := by
      dsimp only [p]
      rw [timeH1.deriv_add, timeH1.deriv_smul, neg_one_smul, sub_eq_add_neg]
    rw [hd]
    filter_upwards [hd₁, hd₂, Lp.coeFn_sub p₁.deriv p₂.deriv, Lp.coeFn_sub W₁ W₂]
      with t h₁ h₂ hdp hW
    rw [hdp, Pi.sub_apply, h₁, h₂]
    change _ = f (pt t) ((W₁ - W₂) t)
    rw [hW, Pi.sub_apply, map_sub]
  have hp0 : p.toFun 0 = 0 := by
    rw [hpf 0 ⟨le_rfl, hT.le⟩, p₁.toFun_zero, p₂.toFun_zero, hinit, sub_self]
  have hrate : ∀ᵐ t ∂ν,
      2 * p.deriv t (W t) - R (pt t) (j (W t)) (j (W t)) ≤
        KS * J (pt t) (j (W t)) (j (W t)) := by
    filter_upwards [hder] with t ht
    rw [ht, hcancel]
    have he : 0 ≤ e (pt t) (W t) (W t) :=
      (vectorH1Energy_self (g (pt t))
        (vectorH1MetricEquiv q (g (pt t)) (hb (pt t) (pt t).property)
          (hA (pt t) (pt t).property) (W t))).1
    have hs := vectorL2ScalarForm_bound (g (pt t)) (hSc (pt t) (pt t).property)
      (F (pt t) (j (W t))) (F (pt t) (j (W t)))
    have hj : J (pt t) (j (W t)) (j (W t)) = ‖F (pt t) (j (W t))‖ ^ 2 := by
      change ⟪F (pt t) (j (W t)), F (pt t) (j (W t))⟫_ℝ = _
      exact real_inner_self_eq_norm_sq _
    rw [hj]
    have hs' := (abs_le.mp hs).1
    nlinarith
  have hco (t : Icc (0 : ℝ) T) (a : TensorL2 1 0 q) : L⁻¹ * ‖a‖ ^ 2 ≤ J t a a :=
    (hbd t a a).2.2.1
  have hvm (t : Icc (0 : ℝ) T) (z : TensorH1Compl q 1 0) :
      J t ((v₁ - v₂) t) (j z) = p.toFun t z := by
    rw [hpf t t.property]
    simp only [Pi.sub_apply, map_sub, sub_apply, hm₁, hm₂]
  have hz := moving_mass_zero_of_energy_inequality hT j (denseRange_vectorH1ToL2 q)
    J R hJ hRc (zero_le_one.trans hL) hRb hsym hv.2.1
    (inv_pos.mpr (zero_lt_one.trans_le hL)) hco (zero_le_one.trans hLJ) hLip
    hKS W p hmass hp0 hrate (v₁ - v₂) (hv₁.sub hv₂) hvm
  exact sub_eq_zero.mp hz

end DifferentialGeometry.PDE.RicciFlow
