/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Variation.WeightedIndex
import RicciFlow.Geometry.Comparison.Variation.EndpointField
import DifferentialGeometry.Geometry.Comparison.Variation.RicciIntegral
import DifferentialGeometry.Geometry.Geodesic.ParallelNormal

/-!
# Exact endpoint index trace

The actual weighted index forms have the exact source Ricci cancellation.
Integrability is derived from smooth geometry, including the longitudinal field.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Manifold Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The longitudinal endpoint weights have total index density twice the inverse length squared. -/
theorem indexFormIntegrand_longitudinal_pair
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ r, TangentSpace I (γ r)) (L r : ℝ)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V r) r)
    (hpar : covDerivAlong g γ V r = 0)
    (hunit : g.inner (γ r) (V r) (V r) = 1)
    (hvel : V r = mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) :
    indexFormIntegrand g γ (fun s => (1 - s / L) • V s)
        (fun s => (1 - s / L) • V s) r +
      indexFormIntegrand g γ (fun s => (s / L) • V s)
        (fun s => (s / L) • V s) r = 2 * (1 / L) ^ 2 := by
  have ha := (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).div_const L)
  have hb := (hasDerivAt_id r).div_const L
  erw [indexFormIntegrand_weighted_parallel g γ V _ r ha.differentiableAt hV hpar hunit,
    indexFormIntegrand_weighted_parallel g γ V _ r hb.differentiableAt hV hpar hunit]
  rw [ha.deriv, hb.deriv]
  have hc : g.inner (γ r)
      (riemannOp (LeviCivita g) (γ r) (V r)
        (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)))
      (V r) = 0 := by
    rw [← hvel]
    have h := riemannOp_metric_skew g (γ r) (V r) (V r) (V r) (V r)
    rw [g.symm (γ r) (V r) _] at h
    linarith
  rw [hc]
  ring

/-- The exact source weights give the Ricci trace cancellation before integration. -/
theorem sum_indexFormIntegrand_endpointWeights [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (e : Fin (Module.finrank ℝ E - 1 + 1) → (r : ℝ) → TangentSpace I (γ r))
    (L r : ℝ)
    (hd : ∀ i, DifferentiableAt ℝ (chartRepAt (I := I) γ (e i) r) r)
    (hp : ∀ i, covDerivAlong g γ (e i) r = 0)
    (hON : ∀ i j, g.inner (γ r) (e i r) (e j r) = if i = j then 1 else 0)
    (hvel : e 0 r = mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) :
    (∑ i, (indexFormIntegrand g γ
        (fun s => initialEndpointWeight L i s • e i s)
        (fun s => initialEndpointWeight L i s • e i s) r +
      indexFormIntegrand g γ
        (fun s => terminalEndpointWeight L i s • e i s)
        (fun s => terminalEndpointWeight L i s • e i s) r)) =
      2 * (1 / L) ^ 2 + (Module.finrank ℝ E - 1 : ℕ) * (Real.pi / (2 * L)) ^ 2 -
        ricciTensor g (γ r) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) := by
  have hu (i) : g.inner (γ r) (e i r) (e i r) = 1 := by simpa using hON i i
  rw [Fin.sum_univ_succ]
  have hz := indexFormIntegrand_longitudinal_pair g γ (e 0) L r
    (hd 0) (hp 0) (hu 0) hvel
  simp only [initialEndpointWeight, terminalEndpointWeight, ite_true]
  erw [hz]
  have ht (i : Fin (Module.finrank ℝ E - 1)) :
      indexFormIntegrand g γ (fun s => Real.cos (Real.pi * s / (2 * L)) • e i.succ s)
          (fun s => Real.cos (Real.pi * s / (2 * L)) • e i.succ s) r +
        indexFormIntegrand g γ (fun s => Real.sin (Real.pi * s / (2 * L)) • e i.succ s)
          (fun s => Real.sin (Real.pi * s / (2 * L)) • e i.succ s) r =
          (Real.pi / (2 * L)) ^ 2 - g.inner (γ r)
            (riemannOp (LeviCivita g) (γ r) (e i.succ r)
              (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))) (e i.succ r) := by
    have h := indexFormIntegrand_sin_cos_parallel g γ (e i.succ) (Real.pi / (2 * L)) r
      (hd i.succ) (hp i.succ) (hu i.succ)
    have he (s : ℝ) : Real.pi / (2 * L) * s = Real.pi * s / (2 * L) := by ring
    simpa only [he, add_comm] using h
  simp only [Fin.succ_ne_zero, ite_false]
  simp_rw [ht]
  rw [Finset.sum_sub_distrib]
  have hr := ricci_eq_sum_sectional_curvature_of_orthonormal_perp_frame g (γ r)
    (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) (by simpa only [← hvel] using hu 0)
    (fun i => e i.succ r) (fun i j => by simpa only [Fin.succ_inj] using hON i.succ j.succ)
    (fun i => by simpa only [← hvel, Fin.succ_ne_zero, ite_false] using hON i.succ 0)
  rw [hr]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Integrability of the weighted parallel-field index density follows from smooth data. -/
theorem intervalIntegrable_indexFormIntegrand_weighted_parallel
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (V : ∀ r, TangentSpace I (γ r))
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r => (⟨γ r, V r⟩ : TangentBundle I M)))
    (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (a b : ℝ)
    (hp : ∀ r ∈ uIcc a b, covDerivAlong g γ V r = 0)
    (hu : ∀ r ∈ uIcc a b, g.inner (γ r) (V r) (V r) = 1) :
    IntervalIntegrable (fun r => indexFormIntegrand g γ
      (fun s => w s • V s) (fun s => w s • V s) r) volume a b := by
  have hv := hV.continuous.continuousOn (s := uIcc a b)
  have ht := (velocity_contMDiff hγ).continuous.continuousOn (s := uIcc a b)
  have hc := continuousOn_g_inner_along_curve g
    (riemannOp_along_curve_continuousOn g hγ.continuous.continuousOn hv ht ht) hv
  have hcont := ((hw.continuous_deriv le_rfl).continuousOn.pow 2).sub
    ((hw.continuous.continuousOn.pow 2).mul hc)
  apply hcont.intervalIntegrable.congr
  intro r hr
  have hr' := uIoc_subset_uIcc hr
  exact (indexFormIntegrand_weighted_parallel g γ V w r
    (hw.differentiable (by decide) r)
    (chartRepAt_differentiableAt_of_total_contMDiffAt
      (hV.contMDiffAt.of_le (by decide))) (hp r hr') (hu r hr')).symm

/-- The exact integrated index trace for Bamler's simultaneous endpoint fields. -/
theorem sum_indexForm_endpointWeights [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (e : Fin (Module.finrank ℝ E - 1 + 1) → (r : ℝ) → TangentSpace I (γ r))
    (he : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r => (⟨γ r, e i r⟩ : TangentBundle I M)))
    {L : ℝ} (hL : 0 < L)
    (hp : ∀ i r, r ∈ Icc 0 L → covDerivAlong g γ (e i) r = 0)
    (hON : ∀ r ∈ Icc 0 L, ∀ i j,
      g.inner (γ r) (e i r) (e j r) = if i = j then 1 else 0)
    (hvel : ∀ r ∈ Icc 0 L, e 0 r = mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) :
    2 * L * (∑ i, (indexForm g γ 0 L
        (fun s => initialEndpointWeight L i s • e i s)
        (fun s => initialEndpointWeight L i s • e i s) +
      indexForm g γ 0 L
        (fun s => terminalEndpointWeight L i s • e i s)
        (fun s => terminalEndpointWeight L i s • e i s))) =
      4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2 -
        2 * L * ∫ r in (0 : ℝ)..L, ricciTensor g (γ r)
          (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) := by
  let A := fun i r => indexFormIntegrand g γ
    (fun s => initialEndpointWeight L i s • e i s)
    (fun s => initialEndpointWeight L i s • e i s) r
  let B := fun i r => indexFormIntegrand g γ
    (fun s => terminalEndpointWeight L i s • e i s)
    (fun s => terminalEndpointWeight L i s • e i s) r
  let C : ℝ := 2 * (1 / L) ^ 2 + (Module.finrank ℝ E - 1 : ℕ) * (Real.pi / (2 * L)) ^ 2
  let R := fun r => ricciTensor g (γ r) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))
  have hi (r : ℝ) (hr : r ∈ uIcc 0 L) : r ∈ Icc 0 L := by
    simpa only [uIcc_of_le hL.le] using hr
  have hu (i) (r : ℝ) (hr : r ∈ uIcc 0 L) : g.inner (γ r) (e i r) (e i r) = 1 := by
    simpa using hON r (hi r hr) i i
  have ha (i) : IntervalIntegrable (A i) volume 0 L :=
    intervalIntegrable_indexFormIntegrand_weighted_parallel g γ hγ (e i) (he i)
      (initialEndpointWeight L i) ((initialEndpointWeight_contDiff L i).of_le (by simp)) 0 L
      (fun r hr => hp i r (hi r hr)) (hu i)
  have hb (i) : IntervalIntegrable (B i) volume 0 L :=
    intervalIntegrable_indexFormIntegrand_weighted_parallel g γ hγ (e i) (he i)
      (terminalEndpointWeight L i) ((terminalEndpointWeight_contDiff L i).of_le (by simp)) 0 L
      (fun r hr => hp i r (hi r hr)) (hu i)
  have hs (r : ℝ) (hr : r ∈ uIcc 0 L) : (∑ i, (A i r + B i r)) = C - R r :=
    sum_indexFormIntegrand_endpointWeights g γ e L r
      (fun i => chartRepAt_differentiableAt_of_total_contMDiffAt
        ((he i).contMDiffAt.of_le (by decide)))
      (fun i => hp i r (hi r hr)) (hON r (hi r hr)) (hvel r (hi r hr))
  have hsum : IntervalIntegrable (fun r => ∑ i, (A i r + B i r)) volume 0 L := by
    have h := IntervalIntegrable.sum Finset.univ (fun i _ => (ha i).add (hb i))
    apply h.congr
    intro r _
    simp
  have hR : IntervalIntegrable R volume 0 L := by
    apply ((intervalIntegrable_const :
      IntervalIntegrable (fun _ : ℝ => C) volume 0 L).sub hsum).congr
    intro r hr
    change C - (∑ i, (A i r + B i r)) = R r
    erw [hs r (uIoc_subset_uIcc hr)]
    ring
  have heq : (∑ i, ((∫ r in (0 : ℝ)..L, A i r) + ∫ r in (0 : ℝ)..L, B i r)) =
      L * C - ∫ r in (0 : ℝ)..L, R r := by
    calc
      _ = ∑ i, ∫ r in (0 : ℝ)..L, (A i r + B i r) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (intervalIntegral.integral_add (ha i) (hb i)).symm
      _ = ∫ r in (0 : ℝ)..L, ∑ i, (A i r + B i r) :=
        (intervalIntegral.integral_finsetSum (fun i _ => (ha i).add (hb i))).symm
      _ = ∫ r in (0 : ℝ)..L, (C - R r) := intervalIntegral.integral_congr hs
      _ = L * C - ∫ r in (0 : ℝ)..L, R r := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hR]
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  change 2 * L * (∑ i, ((∫ r in (0 : ℝ)..L, A i r) + ∫ r in (0 : ℝ)..L, B i r)) = _
  rw [heq]
  dsimp only [C, R]
  field_simp
  ring

end DifferentialGeometry.Geometry.Riemannian.Variation
