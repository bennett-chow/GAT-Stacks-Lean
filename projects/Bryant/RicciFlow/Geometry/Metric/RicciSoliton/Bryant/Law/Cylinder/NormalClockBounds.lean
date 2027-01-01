/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.NormalizedTensorJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.OperatorBound
import DifferentialGeometry.Geometry.Curvature.DerivativeIsometry

/-! # Uniform time derivative estimates for the moving normalized tensors -/

noncomputable section
open Manifold Filter Set Asymptotics
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

theorem PullbackGerm.rmJet {Φ : PartialDiffeomorph I₄ I₄ Cart M ∞} {A : Two} {K : Set Cart}
    (P : PullbackGerm Φ g A K) (k : ℕ) {x : Cart} (hx : x ∈ P.region) :
    covariantJetSize P.metric (metricRm04 P.metric) k x =
      covariantJetSize g (metricRm04 g) k (Φ x) := by
  exact congrArg Real.sqrt (normSq_iterCov_metricRm04_of_metric_isometry_on_open
    P.metric g P.region Φ (Φ.contMDiffOn.mono P.inside) P.metric_eq k ⟨x,hx⟩)

private theorem bigO_of_nonneg_bound {ι : Type*} {L : Filter ι} {a : ι → ℝ}
    (h : ∃ B, ∀ᶠ i in L, a i ≤ B) (hpos : ∀ i, 0 ≤ a i) :
    a =O[L] (fun _ => (1 : ℝ)) := by
  obtain ⟨B,hB⟩ := h
  exact IsBigO.of_bound B (hB.mono fun i hi => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos i), abs_one,mul_one] using hi)

private theorem bounded_product {ι : Type*} {L : Filter ι} {a b : ι → ℝ}
    (ha : a =O[L] (fun _ => (1 : ℝ))) (hb : b =O[L] (fun _ => (1 : ℝ))) :
    (fun i => a i * b i) =O[L] (fun _ => (1 : ℝ)) := by
  simpa only [mul_one] using ha.mul hb

/-- The finite-scale parabolic time derivative is bounded along every convergent
sequence or filter of interior spacetime points. -/
theorem normalClockRhs_isBigO_one (C : NormalEndChart g f) (hc : C.ScaledCurvatureEstimates)
    (hs : PositiveSolitonChart g f) (hrd : C.UniformRoundLimit)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {ι : Type*} {L : Filter ι} {R t m : ι → ℝ} {y : ι → Cart} {A : ι → Two} {T : ℝ} {Y : Cart}
    (hR : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T)) (hy : Tendsto y L (𝓝 Y))
    (hT : T ∈ Ioo (0 : ℝ) 1) (hY : Y ≠ 0) (hpos : ∀ i, 0 < R i)
    {K : ι → Set Cart} (P : ∀ i, PullbackGerm (normalMovingChart C (R i) (t i) (hpos i))
      (scaleMetric (R i)⁻¹ (inv_pos.mpr (hpos i)) g) (m i • A i) (K i))
    (hP : ∀ i, y i ∈ (P i).region)
    (hA : ∀ i, SteadyStabilityEquation g (-f) (A i)) (hstrip : NormalizedStripBounds L g f R m A)
    (v w : Cart) :
    (fun i => normalClockRhs (P i).metric (P i).tensor (R i) (y i) (y i) v w)
      =O[L] (fun _ => (1 : ℝ)) := by
  let G := fun i => (P i).metric
  let U := fun i => (P i).tensor
  have hB j : (fun i => covariantJetSize (G i) (U i) j (y i)) =O[L] (fun _ => (1 : ℝ)) := by
    apply bigO_of_nonneg_bound _ (fun i => covariantJetSize_nonneg ..)
    obtain ⟨B,hB⟩ := bounded_scaled_stable_at_moving_points C hs hc hR ht hy hT hY hpos hA hstrip j
    refine ⟨B,hB.mono fun i hi => ?_⟩
    unfold covariantJetSize
    rw [(P i).normSq_iterCov j (hP i)]
    exact hi
  let a := (1-T)/2
  have hloc := eventually_moving_levels C hR ht hy hT.2 hY (a := a) (b := 2-T)
    (half_lt_self (sub_pos.mpr hT.2)) (by linarith)
  obtain ⟨B,_,hb⟩ := eventually_rescaled_curvature C hc (half_pos (sub_pos.mpr hT.2)) 0
  have hRm : ∀ᶠ i in L, covariantJetSize (G i) (metricRm04 (G i)) 0 (y i) ≤ B := by
    filter_upwards [hR.eventually hb,hloc] with i hi hl
    rw [(P i).rmJet 0 (hP i)]
    exact hi (hpos i) _ hl.2.2.2.1
  have hC := bigO_of_nonneg_bound ⟨B,hRm⟩ (fun i => covariantJetSize_nonneg ..)
  have hRic : (fun i => covariantJetSize (G i) (metricRicci (G i)) 0 (y i))
      =O[L] (fun _ => (1 : ℝ)) := by
    apply bigO_of_nonneg_bound _ (fun i => covariantJetSize_nonneg ..)
    exact ⟨_,hRm.mono fun i hi => (ricciJet_le_curvature (G i) 0 (y i)).trans
      (mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _))⟩
  have hg := polarGramModel_zero C hrd hscalar hR ht hy hT.2 hY
  have hlen {u : ι → Cart} {z : Cart} (hu : Tendsto u L (𝓝 z)) :
      (fun i => √((G i).inner (y i) (u i) (u i))) =O[L] (fun _ => (1 : ℝ)) := by
    have he i : (G i).inner (y i) (u i) (u i) =
        logPolarGram C (R i) (t i) (y i) (u i) (u i) := by
      exact (congrArg (fun H : CartesianBilinear => H (u i) (u i))
        (((P i).euclideanGram_agrees C (hpos i) (hP i)).self_of_nhds)).trans
        (polarGramModel_apply ..)
    exact ((tendsto_logPolarGram C hrd hscalar hR ht hy hu hu hT.2 hY).congr
      (fun i => (he i).symm)).sqrt.isBigO_one ℝ
  have hL := lichnerowiczValue_isBigO_one G U y (fun _ => v) (fun _ => w) (hB 0) (hB 2)
    hC hRic (hlen tendsto_const_nhds) (hlen tendsto_const_nhds)
  have hslot {u v : ι → Cart} {z z' : Cart} (hu : Tendsto u L (𝓝 z))
      (hv : Tendsto v L (𝓝 z')) :
      (fun i => U i (y i) (vec2 (I := I₄) (u i) (v i))) =O[L] (fun _ => (1 : ℝ)) := by
    apply IsBigO.trans _ (bounded_product (hB 0) (bounded_product (hlen hu) (hlen hv)))
    apply IsBigO.of_bound' (.of_forall fun i => ?_)
    obtain ⟨e,he⟩ := exists_orthonormal_basis (G i) (y i)
    exact (show |U i (y i) (vec2 (I := I₄) (u i) (v i))| ≤ covariantJetSize (G i) (U i) 0 (y i) *
      (√((G i).inner (y i) (u i) (u i)) * √((G i).inner (y i) (v i) (v i))) from by
        simpa [covariantJetSize,iterCov,vec2,Fin.prod_univ_succ] using
          abs_apply_le_sqrt_normSq0S (G i) (y i) 2 e he
          (U i (y i)) (vec2 (I := I₄) (u i) (v i))).trans (le_abs_self _)
  obtain ⟨_,hSc⟩ := moving_ricci_scalar_jets C hc hrd hscalar hR ht hy hT.2 hY hpos P hP hg
  obtain ⟨D,_,hD⟩ := hSc
  have hder (z : Cart) : (fun i => mvfderiv I₄ (metricScalarAt (G i)) (y i) z) =O[L]
      (fun _ => (1 : ℝ)) := by
    apply IsBigO.of_bound (D * ‖z‖)
    filter_upwards [hD] with i hi
    have hd := hi 1 le_rfl
    rw [norm_iteratedFDeriv_one] at hd
    have he : mvfderiv I₄ (metricScalarAt (G i)) (y i) = fderiv ℝ (metricScalarAt (G i)) (y i) := by
      unfold mvfderiv
      rw [mfderiv_eq_fderiv]
      rfl
    rw [he, norm_one, mul_one]
    exact ((fderiv ℝ (metricScalarAt (G i)) (y i)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg z))
  have hsmall := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hR)).isBigO_one ℝ
  have hscl : Tendsto (fun i => metricScalarAt (G i) (y i) / R i) L (𝓝 0) :=
    (tendsto_moving_scalar_zero C hscalar hR ht hy hT.2 hY).congr fun i =>
      ((P i).normal_scalar C (hpos i) (⟨y i,hP i⟩ : (P i).region)).symm
  have hi := (tendsto_const_nhds (x := (1 : ℝ))).sub hscl
  rw [sub_zero] at hi
  have hInv := (hi.inv₀ one_ne_zero).isBigO_one ℝ
  simp only [normalClockRhs,div_eq_mul_inv]
  apply bounded_product _ hInv
  exact hL.sub (bounded_product hsmall ((bounded_product (hder v) (hslot hy tendsto_const_nhds)).add
    (bounded_product (hder w) (hslot tendsto_const_nhds hy))))

end BryantLaw
