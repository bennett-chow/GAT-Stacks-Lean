/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldLiYauGluing
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldSteadyHeatComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldScalarLower
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound

/-! # Differential Li--Yau through isolated orbifold points in the static case -/
open Set Filter Bundle Manifold Real
open scoped ContDiff Manifold NNReal ENNReal Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.Harnack DifferentialGeometry.PDE.RicciFlow
open BryantBlueprint BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantOrbifold
variable {X : Type*} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- A positive heat evolution on the entire Ricci-flat orbifold satisfies the sharp
four-dimensional differential estimate. The time and space Lipschitz constants bound
the auxiliary quantity in the comparison proof and disappear from the conclusion. -/
theorem CylindricalModel.liYau_of_static_heat (H : CylindricalModel g f)
    (hRic : ∀ p (z : (A.chart p).Domain), metricRicciAt (g.lift p) z = 0)
    (hzero : ∀ p, gradFun (g.lift p) (f.lift p) (A.chart p).origin = 0)
    {D : RealTimeInterval} (U : ℝ → X → ℝ)
    (hU : ∀ p, IsHeatOnStationary D (g.lift p) (fun r z => U r ((A.chart p).project z)))
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ t ∈ D.carrier, ∀ x, ε ≤ U t x)
    {L C : ℝ≥0} (hspace : ∀ t ∈ D.regular, LipschitzWith L (U t))
    (htime : ∀ x, LipschitzOnWith C (fun r => U r x) D.regular) (a b : ℝ) (hab : a ≤ b)
    (hI : Icc a b ⊆ D.regular) (o : X) :
    (b-a)*liYauQuantity (g.lift o) (fun r z => log (U r ((A.chart o).project z)))
      b (A.chart o).origin ≤ 2 := by
  let _ := H.connected
  let _ := H.complete
  let _ : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let _ : SecondCountableTopology X := H.limits.secondCountable
  let u := fun p t (z : (A.chart p).Domain) => U t ((A.chart p).project z)
  let q := fun p => liYauQuantity (g.lift p) (fun r z => log (u p r z))
  let v := fun p t (z : (A.chart p).Domain) => u p t z*((t-a)*q p t z-2)
  let w := fun t x => U t x*((t-a)*q x t (A.chart x).origin-2)
  let dw := fun t x => deriv (fun r => w r x) t
  have hp {t : ℝ} (ht : t ∈ D.carrier) (x : X) : 0 < U t x := hε.trans_le (hpos t ht x)
  have he {t : ℝ} (ht : t ∈ D.carrier) (p : X) (z : (A.chart p).Domain) :
      w t ((A.chart p).project z) = v p t z := by
    have Hq := liYauQuantity_project g U t (fun j => (hU j).sliceSmooth t ht) (hp ht) p z
    change U t _ * ((t-a)*_ - 2) = U t _ *((t-a)*_ - 2)
    exact congrArg (fun k => U t ((A.chart p).project z)*((t-a)*k-2)) Hq
  have hw {t : ℝ} (ht : t ∈ D.regular) (p : X) (z : (A.chart p).Domain) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod model) 𝓘(ℝ, ℝ) ∞
        (fun k : ℝ × (A.chart p).Domain => w k.1 ((A.chart p).project k.2)) (t,z) := by
    have hN : D.regular ×ˢ (univ : Set (A.chart p).Domain) ∈ 𝓝 (t,z) :=
      (D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨ht,mem_univ _⟩
    have hq := (liYauQuantity_contMDiff (g.lift p) _ (hU p).jointSmooth (hU p).sliceSmooth
      (fun r hr z => hp hr ((A.chart p).project z))).contMDiffAt hN
    have hv := ((hU p).jointSmooth.contMDiffAt hN).mul
      (((contMDiffAt_fst.sub (contMDiffAt_const (c := a))).mul hq).sub
        (contMDiffAt_const (c := (2 : ℝ))))
    apply hv.congr_of_eventuallyEq
    filter_upwards [hN] with k hk
    exact he (D.regular_subset hk.1) p k.2
  have hwtime {t : ℝ} (ht : t ∈ D.regular) (x : X) : DifferentiableAt ℝ (fun r => w r x) t := by
    have HH := (hw ht x (A.chart x).origin).comp (x := t)
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := (A.chart x).origin)))
    have h := MDifferentiableAt.differentiableAt (HH.mdifferentiableAt (by simp))
    simpa only [Function.comp_def, id_eq, A.center] using h
  have hgrad (x : A.regularOpen) :
      normGradSqFun g.regularMetric f.regularPotential x ≤ (0 : ℝ)^2 := by
    rw [← RiemannianMetric.regularEnergy (g := g) (f := f)]
    change (g.lift x.val).inner _ (gradFun _ _ _) (gradFun _ _ _) ≤ _
    simp only [hzero,map_zero,zero_pow (by decide : 2 ≠ 0),le_refl]
  have hbd : ∀ t ∈ Icc a b, ∀ x, w t x ≤ (b-a)*((L : ℝ)^2/ε+C) := by
    intro t ht x
    have hreg := hI ht
    let z := (A.chart x).origin
    have hE := grad_norm_le_lip_all (g.lift x) (u := u x t) (x := z) (L := L) (fun y z =>
      (hspace t hreg ((A.chart x).project y) ((A.chart x).project z)).trans
        (mul_le_mul_of_nonneg_left ((H.length _ _).le.trans
          (g.lengthEDist_le_chartEDist x y z)) zero_le))
    have htime' := norm_deriv_le_of_lipschitzOn (D.regular_isOpen.mem_nhds hreg) (htime x)
    have hdt := (hU x).equation t hreg z
    have hup : 0 < u x t z := hp (D.regular_subset hreg) _
    have hh := mul_liYauQuantity_log_eq (g.lift x) t z
      ((hU x).sliceSmooth t (D.regular_subset hreg))
      hdt.differentiableAt hup
    change u x t z*q x t z = _ at hh
    have henergy : normGradSqFun (g.lift x) (u x t) z ≤ (L : ℝ)^2 := by
      exact (Real.sqrt_le_iff.mp hE).2
    have hden := hpos t (D.regular_subset hreg) x
    have hdx : |deriv (fun r => u x r z) t| ≤ (C : ℝ) := by
      simpa only [u,z,A.center,Real.norm_eq_abs] using htime'
    have hlow : ε ≤ u x t z := by simpa only [u,z,A.center] using hden
    have huq : u x t z*q x t z ≤ (L : ℝ)^2/ε+C := by
      rw [hh]
      have hdiv := (div_le_div_of_nonneg_right henergy hup.le).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hε hlow)
      linarith [(abs_le.mp hdx).1]
    have hne : 0 ≤ (L : ℝ)^2/ε+C := by positivity
    have htimeBound := (mul_le_mul_of_nonneg_left huq (sub_nonneg.mpr ht.1)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) hne)
    have huv : U t x = u x t z := by dsimp only [u,z]; rw [A.center]
    change U t x * ((t-a)*q x t z-2) ≤ _
    rw [huv]
    nlinarith only [htimeBound,hup.le]
  have hmax := g.parabolic_nonpos_of_positive_steady_subsolution H.length
    H.exists_arclength_segment f
    (RiemannianMetric.steady_regular_of_lifts H.steady) le_rfl hgrad w dw (by
      rintro ⟨t,x⟩ ⟨ht,-⟩
      exact (A.continuousAt_time_space_of_chart w t x
        (hw (hI ht) x _).continuousAt).continuousWithinAt)
    ⟨_,hbd⟩ (fun t ht p => fun z => (hw (hI ⟨ht.1.le,ht.2⟩) p z).comp
      (x := z) (contMDiffAt_const.prodMk contMDiffAt_id))
    (fun t ht x => (hwtime (hI ⟨ht.1.le,ht.2⟩) x).hasDerivAt.hasDerivWithinAt) (by
      intro t ht x hwpos
      have hreg := hI ⟨ht.1.le,ht.2⟩
      let z := (A.chart x).origin
      have hh := heatWeighted_liYau_subcaloric_on_pos (g.lift x) (fun z v w => by
        rw [← metricRicciAt_apply_eq_ricciTensor,hRic]; rfl)
        (hU x) (fun r hr y => hp hr _) a t hreg ht.1 z
      change 0 < v x t z → deriv (fun r => v x r z) t ≤ _ at hh
      have hv : ∀ r, w r x = v x r z := by intro r; dsimp only [v,w,u,z]; rw [A.center]
      have hc := hh (hv t ▸ hwpos)
      change deriv (fun r => w r x) t ≤ laplacian (LeviCivita (g.lift x)) (g.lift x)
        (w t ∘ (A.chart x).project) z + (g.lift x).inner z (gradFun _ _ _) _
      rw [funext hv,hzero,map_zero,zero_apply,add_zero]
      have hφ : w t ∘ (A.chart x).project = v x t := funext (he (D.regular_subset hreg) x)
      rw [hφ]
      exact hc)
    (by intro x; simp only [w,sub_self,zero_mul,zero_sub]; nlinarith [hp (D.regular_subset
      (hI (left_mem_Icc.mpr hab))) x])
  have hh := hmax b (right_mem_Icc.mpr hab) o
  change U b o * ((b-a)*q o b (A.chart o).origin-2) ≤ 0 at hh
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh (hp (D.regular_subset
    (hI (right_mem_Icc.mpr hab))) o))

end BryantOrbifold
