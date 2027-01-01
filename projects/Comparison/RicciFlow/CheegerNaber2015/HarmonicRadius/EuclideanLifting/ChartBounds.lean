/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.InverseJet
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.Covering

/-! # An elliptic harmonic chart from small pointwise splitting errors on a compact domain -/

noncomputable section
open Set Metric Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Operator Geometry.Connection

theorem exists_inverseProfile_neighborhood (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) : ∃ η : ℝ, 0 < η ∧
      ∀ P : HorizontalLift.Parameters n, ‖P - HorizontalLift.identity n‖ < η →
        HorizontalLift.weight n hθ P ≠ 0 ∧ ∀ i j : Fin n,
          |HorizontalLift.coefficient n hθ P (EuclideanSpace.single i 1) j -
            if i = j then 1 else 0| ≤ τ := by
  let I := HorizontalLift.identity n
  let w := HorizontalLift.weight n hθ
  have hw : w I = 1 := w.one_of_mem_closedBall (mem_closedBall_self w.rIn_pos.le)
  have hzero (i j : Fin n) : HorizontalLift.coefficient n hθ I (EuclideanSpace.single i 1) j =
      if i = j then 1 else 0 := by
    have h := HorizontalLift.operator_coefficient_apply_of_weight_ne_zero hθ hθ1 (P := I)
      (by rw [show HorizontalLift.weight n hθ I = 1 from hw]; norm_num) (EuclideanSpace.single i 1)
    change HorizontalLift.operator n (HorizontalLift.identity n) _ = _ at h
    rw [HorizontalLift.operator_identity] at h
    have hh := congrArg (fun (v : Coordinates n) => v j) h
    simpa [eq_comm] using hh
  have he : ∀ᶠ P in 𝓝 I, w P ≠ 0 ∧ ∀ i j : Fin n,
      |HorizontalLift.coefficient n hθ P (EuclideanSpace.single i 1) j -
        if i = j then 1 else 0| ≤ τ := by
    apply Filter.Eventually.and (w.continuous.continuousAt.eventually_ne (by rw [hw]; norm_num))
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hc := (EuclideanSpace.proj j : Coordinates n →L[ℝ] ℝ).continuous.comp
      ((HorizontalLift.contDiff_coefficient hθ hθ1).continuous.clm_apply continuous_const :
        Continuous (fun P => HorizontalLift.coefficient n hθ P (EuclideanSpace.single i 1)))
    let b : ℝ := if i = j then 1 else 0
    have hc' : ContinuousAt (fun P => |HorizontalLift.coefficient n hθ P
        (EuclideanSpace.single i 1) j - b|) I := (hc.continuousAt.sub continuousAt_const).abs
    have ht := hc'.eventually_lt_const (u := τ) (by
      change |HorizontalLift.coefficient n hθ I (EuclideanSpace.single i 1) j - b| < τ
      simpa only [hzero, b, sub_self, abs_zero] using hτ)
    exact ht.mono fun _ hy => hy.le
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨η, hη, fun P hp => hball (mem_ball_iff_norm.mpr hp)⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {U : Set M} {g : SmoothRiemannianMetric (𝓡 n) M}
    {u : Fin n → M → ℝ} {θ C : ℝ}
local notation "E" => Coordinates n

theorem abs_partial_coefficient_inverseBranch_le (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (u a) U) (hθ : 0 < θ) (hθh : θ ≤ 1 / 2)
    (hC : 0 ≤ C) (hD : ∀ P, ‖fderiv ℝ (HorizontalLift.coefficient n hθ) P‖ ≤ C)
    (hG : ∀ x ∈ U, ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ 2)
    (φ : PartialDiffeomorph (𝓡 n) (𝓡 n) E M ∞) (hinv : (φ.symm : M → E) = euclideanTuple u)
    (him : φ.target ⊆ U) (hq : ∀ x ∈ U, HorizontalLift.goodWeight g u hθ x ≠ 0)
    {z : E} (hz : z ∈ φ.source) (i j k : Fin n) :
    |fderiv ℝ (coefficient g φ i j) z (EuclideanSpace.single k 1)| ≤
      8 * C * HorizontalLift.hessianSum g u (φ z) := by
  let e (t : Fin n) : E := EuclideanSpace.single t 1
  let c := HorizontalLift.component g u hθ (e i) j
  let x := φ z
  let v := mfderiv (𝓡 n) (𝓡 n) φ z (e k)
  have hx : x ∈ U := him (φ.map_source hz)
  have hθ1 : θ < 1 := by linarith
  have heq : coefficient g φ i j =ᶠ[𝓝 z] c ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hz] with y hy
    exact coefficient_inverseBranch_eq hU hu hθ hθ1 φ hinv hy (him (φ.map_source hy))
      (hq _ (him (φ.map_source hy))) i j
  have hcd := ((HorizontalLift.contMDiffOn_component g u hθ hθ1 (e i) j hU hu).contMDiffAt
    (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hφd := (φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hz)).mdifferentiableAt
    (by simp)
  have he : fderiv ℝ (coefficient g φ i j) z (e k) = mvfderiv (𝓡 n) c x v := by
    rw [heq.fderiv_eq]
    have ha := _root_.mvfderiv_comp_apply z hcd hφd (e k)
    rw [_root_.mvfderiv_eq_fderiv] at ha
    exact ha
  rw [show EuclideanSpace.single k (1 : ℝ) = e k from rfl, he]
  apply (HorizontalLift.abs_mfderiv_component_le g u hU hu hθ hθ1 hC hx (hD _) (hG x hx)
    (e i) j v).trans
  have hf := mfderiv_inverseBranch_eq_field hU hu hθ hθ1 φ hinv hz hx (hq _ hx) (e k)
  have hs : Real.sqrt (g.inner x v v) ≤ 2 := by
    change Real.sqrt (g.inner x (mfderiv (𝓡 n) (𝓡 n) φ z (e k))
      (mfderiv (𝓡 n) (𝓡 n) φ z (e k))) ≤ _
    rw [hf]
    apply (HorizontalLift.speed_field_le g u hθ hθh (e k) x).trans
    simp [e]; linarith
  rw [show ‖e i‖ = 1 by simp [e], mul_one]
  nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hC
    (mul_nonneg (by norm_num : 0 ≤ (4 : ℝ)) (HorizontalLift.hessianSum_nonneg g u x)))]

end DifferentialGeometry.HarmonicRadius
