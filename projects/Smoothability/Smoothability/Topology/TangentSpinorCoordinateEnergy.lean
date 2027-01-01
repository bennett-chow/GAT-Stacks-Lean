/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracChartBound
public import Smoothability.Topology.TangentSpinorGradient
public import Smoothability.Topology.TangentSpinorFrameEnergy

/-! # Reverse coordinate energy on compact genuine original chart overlaps -/
public section
noncomputable section
open Bundle TauCeti TauCeti.Manifold Set
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance reverseAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance reverseSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance reverseBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance reverseVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance reverseSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance reverseMem (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

/-- The actual inverse tangent-chart metric coefficients vary smoothly in
operator norm on the genuine common chart domain. -/
theorem contMDiffOn_metric_inverseChart_frame (a b : M) (i : Fin 4) :
    ContMDiffOn I 𝓘(ℝ, F →L[ℝ] ℝ) ∞
      (fun x => (s.metric.inner x (s.smoothFrameLiftCover.frameColumn b i x)).comp
        ((trivializationAt F (TangentSpace I) a).symmL ℝ x))
      ((trivializationAt F (TangentSpace I) a).baseSet ∩
        (s.smoothFrameLiftCover.cover b : Set M)) := by
  let e := trivializationAt F (TangentSpace I) a
  let r := Bundle.Trivial.trivialization M ℝ
  let : MemTrivializationAtlas r := ⟨Set.mem_singleton _⟩
  let eh := e.continuousLinearMap (RingHom.id ℝ) r
  let U := e.baseSet ∩ (s.smoothFrameLiftCover.cover b : Set M)
  have hU : IsOpen U := e.open_baseSet.inter (s.smoothFrameLiftCover.cover b).isOpen
  have hrow := s.metric.contMDiff.contMDiffOn.clm_bundle_apply
    ((s.smoothFrameLiftCover.contMDiffOn_frameColumn b i).mono
      (show U ⊆ (s.smoothFrameLiftCover.cover b : Set M) from inter_subset_right))
  have hc := (eh.contMDiffOn_section_iff hU (by
    intro x hx
    exact ⟨hx.1, Set.mem_univ x⟩)).mp hrow
  apply hc.congr
  intro x hx
  change (s.metric.inner x (s.smoothFrameLiftCover.frameColumn b i x)).comp
    (e.symmL ℝ x) =
      (r.continuousLinearMapAt ℝ x).comp
        ((s.metric.inner x (s.smoothFrameLiftCover.frameColumn b i x)).comp (e.symmL ℝ x))
  simp only [r, Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_comp]

private theorem coordinate_derivative_frame (a b x : M)
    (ha : x ∈ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : x ∈ s.smoothFrameLiftCover.cover b) (hi : I.IsInteriorPoint x)
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x) (w : F) :
    let q := fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ y (ψ y)
    let c := s.smoothFrameLiftCover
    let v := (trivializationAt F (TangentSpace I) a).symmL ℝ x w
    fderiv ℝ (q ∘ (extChartAt I a).symm) (extChartAt I a x) w =
      ∑ i : Fin 4, s.metric.inner x (c.frameColumn b i x) v •
        ((s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.spinConnection ψ x (c.frameColumn b i x)) -
          s.spinConnectionCoefficient b x (c.frameColumn b i x) (q x)) := by
  dsimp only
  let q := fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ y (ψ y)
  let e := trivializationAt F (TangentSpace I) a
  let c := s.smoothFrameLiftCover
  let v := e.symmL ℝ x w
  have hq := s.mdifferentiableAt_spinorConnectionChart b x hb ψ hψ
  have hd := mvfderiv_eq_fderiv_chart_apply a x ha hi q hq v
  rw [e.continuousLinearMapAt_symmL ha] at hd
  rw [← hd, c.frameColumn_expansion b x hb v, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  congr 1
  have h := s.spinConnection_in_original_coordinates b x hb ψ hψ (c.frameColumn b i x)
  rw [← s.spinConnectionCoefficient_on b x hb] at h
  change _ = mvfderiv I q x (c.frameColumn b i x) + _ at h
  rw [h]
  abel

private theorem coordinate_derivative_norm_le (a b x : M)
    (ha : x ∈ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : x ∈ s.smoothFrameLiftCover.cover b) (hi : I.IsInteriorPoint x)
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x) :
    let q := fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ y (ψ y)
    let c := s.smoothFrameLiftCover
    let ell := fun i : Fin 4 => (s.metric.inner x (c.frameColumn b i x)).comp
      ((trivializationAt F (TangentSpace I) a).symmL ℝ x)
    let G := fun i : Fin 4 => s.spinConnectionCoefficient b x (c.frameColumn b i x)
    ‖fderiv ℝ (q ∘ (extChartAt I a).symm) (extChartAt I a x)‖ ≤
      (∑ i : Fin 4, ‖ell i‖ * (1 + ‖G i‖)) *
        (Real.sqrt (s.spinorHermitianFiber x (ψ x) (ψ x)).re +
          Real.sqrt (s.spinorGradientHermitian ψ ψ x).re) := by
  dsimp only
  let q := fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ y (ψ y)
  let c := s.smoothFrameLiftCover
  let ell := fun i : Fin 4 => (s.metric.inner x (c.frameColumn b i x)).comp
    ((trivializationAt F (TangentSpace I) a).symmL ℝ x)
  let G := fun i : Fin 4 => s.spinConnectionCoefficient b x (c.frameColumn b i x)
  let A := Real.sqrt (s.spinorHermitianFiber x (ψ x) (ψ x)).re
  let B := Real.sqrt (s.spinorGradientHermitian ψ ψ x).re
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hq : ‖q x‖ ≤ A := by
    apply Real.le_sqrt_of_sq_le
    have hH : spinorHermitian (q x) (q x) = s.spinorHermitianFiber x (ψ x) (ψ x) := by
      dsimp only [q]
      rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
        (s.spinorConnectionChart b) hb]
      exact s.spinorHermitianFiber_connectionChart b x hb _ _
    rw [← hH]
    exact norm_sq_le_spinorHermitian_self (q x)
  have hiNorm (i : Fin 4) :
      ‖(s.spinorConnectionChart b).continuousLinearMapAt ℝ x
        (s.spinConnection ψ x (c.frameColumn b i x))‖ ≤ B :=
    Real.le_sqrt_of_sq_le (s.norm_spinorConnectionChart_covariant_frame_sq_le_gradient
      b x hb ψ i)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [s.coordinate_derivative_frame a b x ha hb hi ψ hψ w]
  calc
    ‖∑ i : Fin 4, ell i w •
        ((s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.spinConnection ψ x (c.frameColumn b i x)) - G i (q x))‖ ≤
        ∑ i : Fin 4, ‖ell i‖ * (1 + ‖G i‖) * (A + B) * ‖w‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      have hdiff : ‖(s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.spinConnection ψ x (c.frameColumn b i x)) - G i (q x)‖ ≤
          (1 + ‖G i‖) * (A + B) := by
        calc
          _ ≤ ‖(s.spinorConnectionChart b).continuousLinearMapAt ℝ x
              (s.spinConnection ψ x (c.frameColumn b i x))‖ + ‖G i (q x)‖ :=
            norm_sub_le _ _
          _ ≤ B + ‖G i‖ * A := add_le_add (hiNorm i)
            ((G i).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _)))
          _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg (G i)) hB]
      calc
        _ = ‖ell i w‖ * ‖(s.spinorConnectionChart b).continuousLinearMapAt ℝ x
            (s.spinConnection ψ x (c.frameColumn b i x)) - G i (q x)‖ := norm_smul _ _
        _ ≤ (‖ell i‖ * ‖w‖) * ((1 + ‖G i‖) * (A + B)) :=
          mul_le_mul ((ell i).le_opNorm w) hdiff (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- One coefficient constant controls coordinate derivatives by the ORIGINAL
intrinsic connection energy on any compact genuine chart overlap. -/
theorem exists_compact_chart_coordinate_energy_bound (a b : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (hInt : ∀ x ∈ K, I.IsInteriorPoint x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : ∀ y, s.spinorCore.Fiber y) (x : M), x ∈ K →
      MDifferentiableAt I (I.prod 𝓘(ℝ, S))
        (fun y => TotalSpace.mk' S y (ψ y)) x →
      ‖fderiv ℝ ((fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ y (ψ y)) ∘
        (extChartAt I a).symm) (extChartAt I a x)‖ ^ 2 ≤
          C * ((s.spinorHermitianFiber x (ψ x) (ψ x)).re +
            (s.spinorGradientHermitian ψ ψ x).re) := by
  let c := s.smoothFrameLiftCover
  let ell := fun (i : Fin 4) x => (s.metric.inner x (c.frameColumn b i x)).comp
    ((trivializationAt F (TangentSpace I) a).symmL ℝ x)
  let G := fun (i : Fin 4) x => s.spinConnectionCoefficient b x (c.frameColumn b i x)
  let B := fun x => ∑ i : Fin 4, ‖ell i x‖ * (1 + ‖G i x‖)
  have hell (i : Fin 4) : ContinuousOn (ell i) K :=
    (s.contMDiffOn_metric_inverseChart_frame a b i).continuousOn.mono
      (fun x hx => ⟨ha hx, hb hx⟩)
  have hG (i : Fin 4) : ContinuousOn (G i) K :=
    (s.contMDiffOn_spinConnectionCoefficient_apply b subset_rfl (c.frameColumn b i)
      (c.contMDiffOn_frameColumn b i)).continuousOn.mono hb
  have hB : ContinuousOn B K := by
    apply continuousOn_finsetSum
    intro i _
    exact (hell i).norm.mul (continuousOn_const.add (hG i).norm)
  obtain ⟨C, hC⟩ := hK.bddAbove_image hB
  refine ⟨2 * (max C 0) ^ 2, by positivity, fun ψ x hx hψ => ?_⟩
  let A := (s.spinorHermitianFiber x (ψ x) (ψ x)).re
  let E := (s.spinorGradientHermitian ψ ψ x).re
  have hA : 0 ≤ A := by
    by_cases hz : ψ x = 0
    · simp [A, hz]
    · exact (s.spinorHermitianFiber_pos x (ψ x) hz).le
  have hE : 0 ≤ E := s.spinorGradientHermitian_nonneg ψ x
  have hbound := s.coordinate_derivative_norm_le a b x (ha hx) (hb hx) (hInt x hx) ψ hψ
  have hBx : B x ≤ max C 0 := (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hnorm : ‖fderiv ℝ
      ((fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ y (ψ y)) ∘
        (extChartAt I a).symm) (extChartAt I a x)‖ ≤
        max C 0 * (Real.sqrt A + Real.sqrt E) :=
    hbound.trans (mul_le_mul_of_nonneg_right hBx (by positivity))
  calc
    _ ≤ (max C 0 * (Real.sqrt A + Real.sqrt E)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm
    _ ≤ 2 * (max C 0) ^ 2 * (A + E) := by
      have hsq : (Real.sqrt A + Real.sqrt E) ^ 2 ≤ 2 * (A + E) := by
        nlinarith [sq_nonneg (Real.sqrt A - Real.sqrt E), Real.sq_sqrt hA, Real.sq_sqrt hE]
      nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg (max C 0))]

end Smoothability.TangentSpinLift
