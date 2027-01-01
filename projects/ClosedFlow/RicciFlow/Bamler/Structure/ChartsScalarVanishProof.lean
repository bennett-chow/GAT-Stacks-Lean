/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreLeavesProof
import RicciFlow.Bamler.Structure.ConeLimitChartScalar

/-! # The scalar curvature vanishes in the limit at the chart images

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX line 7147, second half). Proof of `ChartsScalarVanishStatement`.

At `ψ i x` the scalar curvature is `scalarJet` of the two-jet at `x` of the pulled-back Gram
matrix (`metricScalarAt_eq_scalarJet`). Writing the pulled-back coefficients as the Euclidean
inner product plus a fixed linear image of the defects `g(dψ eₐ, dψ e_b) - δ_ab`, the jet
differs from the constant identity jet `svJ0` by at most a fixed constant times the `C²`
size of the defects, uniformly in `x ∈ K`. Continuity of `scalarJet` at `svJ0`, where it
vanishes, then gives the uniform bound. The `C⁰` bound on a thickening of `K` also makes
the differentials injective, as `metricScalarAt_eq_scalarJet` requires.
-/

set_option autoImplicit false

noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Geometry.ModelChange
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

open DifferentialGeometry.Analysis DifferentialGeometry.Geometry
open RicciFlow.Bamler.Structure.ChartScalar

/-! ## Jets of a constant plus a linear image -/

section Jets

variable {V F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The two-jet of `c + Ψ ∘ H` differs from the constant jet `(c, 0, 0)` by at most
`‖Ψ‖ τ` when the derivatives of `H` of orders `≤ 2` at `x` are bounded by `τ`. -/
theorem norm_jet2_const_add_sub_le (Ψ : F →L[ℝ] G) (c : G) {H : V → F} {x : V}
    (hH : ContDiffAt ℝ 2 H x) {τ : ℝ}
    (hb : ∀ r : ℕ, r ≤ 2 → ‖iteratedFDeriv ℝ r H x‖ ≤ τ) :
    ‖jet2 (fun z => c + Ψ (H z)) x - (c, 0, 0)‖ ≤ ‖Ψ‖ * τ := by
  have hr (r : ℕ) (hr : r ≤ 2) : ‖iteratedFDeriv ℝ r (Ψ ∘ H) x‖ ≤ ‖Ψ‖ * τ := by
    rw [Ψ.iteratedFDeriv_comp_left hH (by exact_mod_cast hr)]
    exact (Ψ.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (hb r hr) (norm_nonneg _))
  have h1 : fderiv ℝ (fun z => c + Ψ (H z)) = fderiv ℝ (Ψ ∘ H) := by
    funext y
    exact fderiv_const_add c
  have h0 := hr 0 (by norm_num)
  have h1' := hr 1 (by norm_num)
  have h2' : ‖iteratedFDeriv ℝ (1 + 1) (Ψ ∘ H) x‖ ≤ ‖Ψ‖ * τ := hr 2 le_rfl
  rw [norm_iteratedFDeriv_zero] at h0
  rw [norm_iteratedFDeriv_one] at h1'
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2'
  simp only [jet2, h1, Prod.mk_sub_mk, add_sub_cancel_left, sub_zero]
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le h0 (max_le h1' h2')

/-- Entrywise bounds on the iterated derivatives give a bound for the product map. -/
theorem norm_iteratedFDeriv_pi_le {ι : Type*} [Fintype ι] {f : ι → V → ℝ} {x : V} {r : ℕ}
    (hf : ∀ p, ContDiffAt ℝ r (f p) x) {τ : ℝ} (hτ : 0 ≤ τ)
    (hb : ∀ p, ‖iteratedFDeriv ℝ r (f p) x‖ ≤ τ) :
    ‖iteratedFDeriv ℝ r (fun y p => f p y) x‖ ≤ τ := by
  rw [DifferentialGeometry.iteratedFDeriv_pi hf le_rfl, ContinuousMultilinearMap.opNorm_pi]
  exact (pi_norm_le_iff_of_nonneg hτ).2 hb

end Jets

/-! ## Coordinates of bilinear forms on `ℝⁿ` -/

section Bilin

variable {n : ℕ}

/-- The coordinate bilinear form `(v, w) ↦ v_a w_b`. -/
def svBilin (p : Fin n × Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (EuclideanSpace.proj p.1).smulRight
    (EuclideanSpace.proj p.2 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

theorem svBilin_apply (p : Fin n × Fin n) (v w : EuclideanSpace ℝ (Fin n)) :
    svBilin p v w = v p.1 * w p.2 := by
  simp [svBilin]

variable (n) in
/-- Assembling a bilinear form from its coordinate matrix. -/
def svAssemble : (Fin n × Fin n → ℝ) →L[ℝ]
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ∑ p, (ContinuousLinearMap.proj p : (Fin n × Fin n → ℝ) →L[ℝ] ℝ).smulRight (svBilin p)

theorem svAssemble_apply (M : Fin n × Fin n → ℝ) :
    svAssemble n M = ∑ p, M p • svBilin p := by
  simp [svAssemble]

/-- A bilinear form on `ℝⁿ` is assembled from its values on the standard basis. -/
theorem svBilin_eq (β : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    β = svAssemble n (fun p => β (EuclideanSpace.single p.1 1)
      (EuclideanSpace.single p.2 1)) := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [svAssemble_apply]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v,
    ← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, smul_eq_mul, svBilin_apply, Fintype.sum_prod_type,
    Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

variable (n) in
/-- The Euclidean inner product as a real bilinear form. -/
def svInner : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ

theorem svInner_apply (v w : EuclideanSpace ℝ (Fin n)) :
    svInner n v w = inner ℝ v w :=
  rfl

theorem svInner_single (a b : Fin n) :
    svInner n (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ)) =
      if a = b then 1 else 0 := by
  simp [svInner_apply, EuclideanSpace.inner_single_left]

end Bilin

/-! ## The constant identity jet -/

section IdJet

variable (n : ℕ)

/-- The Gram matrix of the Euclidean inner product in the chart model basis. -/
def svGram0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) →
    Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → ℝ :=
  coefficientGramCLM (EuclideanSpace ℝ (Fin n)) (svInner n)

/-- The constant identity jet. -/
def svJ0 : MatJet (EuclideanSpace ℝ (Fin n)) (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  (svGram0 n, 0, 0)

theorem svJ0_det : (Matrix.of (svJ0 n).1).det ≠ 0 := by
  have h := det_coefficientGram_ne_zero'
    (b := fun _ : EuclideanSpace ℝ (Fin n) => svInner n) (w := 0) fun v hv => by
      change 0 < svInner n v v
      rw [svInner_apply, real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.2 hv) 2
  exact h

theorem scalarJet_svJ0 : scalarJet (EuclideanSpace ℝ (Fin n)) (svJ0 n) = 0 := by
  unfold scalarJet
  simp [svJ0, jetRicci, jetRiemann, jetChristoffel, jetChristoffelDeriv]

end IdJet

/-! ## One row: injectivity and the jet bound -/

section Row

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ}

/-- The defect `g(dψ eₐ, dψ e_b) - δ_ab` of the pulled-back coefficients. -/
def chartDefect (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : EuclideanSpace ℝ (Fin n) → M)
    (p : Fin n × Fin n) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  g.inner (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ψ z
      (EuclideanSpace.single p.1 1))
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ψ z (EuclideanSpace.single p.2 1)) -
    if p.1 = p.2 then 1 else 0

theorem pullbackMetricCoefficients_eq_inner_add (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : EuclideanSpace ℝ (Fin n) → M) (z : EuclideanSpace ℝ (Fin n)) :
    pullbackMetricCoefficients g ψ z =
      svInner n + svAssemble n (fun p => chartDefect g ψ p z) := by
  rw [svBilin_eq (pullbackMetricCoefficients g ψ z), svBilin_eq (svInner n), ← map_add]
  congr 1
  funext p
  simp [chartDefect, svInner_single, pullbackMetricCoefficients_apply]

/-- Small `C⁰` defects make the differential injective. -/
theorem injective_mfderiv_of_chartDefect (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : EuclideanSpace ℝ (Fin n) → M) {y : EuclideanSpace ℝ (Fin n)} {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ1 : ‖svAssemble n‖ * τ ≤ 1 / 2) (hb : ∀ p, ‖chartDefect g ψ p y‖ ≤ τ) :
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ψ y) := by
  rw [injective_iff_map_eq_zero]
  intro (v : EuclideanSpace ℝ (Fin n)) hv0
  have hB : pullbackMetricCoefficients g ψ y v v = 0 := by
    rw [pullbackMetricCoefficients_apply, hv0]
    simp
  rw [pullbackMetricCoefficients_eq_inner_add g ψ y, _root_.add_apply,
    _root_.add_apply, svInner_apply, real_inner_self_eq_norm_sq] at hB
  have hH : ‖fun p => chartDefect g ψ p y‖ ≤ τ := (pi_norm_le_iff_of_nonneg hτ).2 hb
  set D := svAssemble n (fun p => chartDefect g ψ p y)
  have hD : ‖D‖ ≤ 1 / 2 :=
    ((svAssemble n).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hH (norm_nonneg _)).trans hτ1)
  have hDv : |D v v| ≤ 1 / 2 * ‖v‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖D v v‖ ≤ ‖D v‖ * ‖v‖ := (D v).le_opNorm v
      _ ≤ ‖D‖ * ‖v‖ * ‖v‖ := by gcongr; exact D.le_opNorm v
      _ ≤ 1 / 2 * ‖v‖ ^ 2 := by
          rw [mul_assoc, ← sq]
          exact mul_le_mul_of_nonneg_right hD (sq_nonneg _)
  have hsq : ‖v‖ ^ 2 = 0 := le_antisymm (by linarith [(abs_le.mp hDv).1]) (sq_nonneg _)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq)

/-- The jet of the pulled-back Gram matrix is within `‖Ψ‖ τ` of the identity jet when the
defects are `C²`-bounded by `τ` at `x`. -/
theorem norm_jet2_coefficientGram_sub_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {ψ : EuclideanSpace ℝ (Fin n) → M} {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ ψ W)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ W) {τ : ℝ} (hτ : 0 ≤ τ)
    (hb : ∀ r : ℕ, r ≤ 2 → ∀ p, ‖iteratedFDeriv ℝ r (chartDefect g ψ p) x‖ ≤ τ) :
    ‖jet2 (coefficientGram (pullbackMetricCoefficients g ψ)) x - svJ0 n‖ ≤
      ‖(coefficientGramCLM (EuclideanSpace ℝ (Fin n))).comp (svAssemble n)‖ * τ := by
  have hB := contDiffOn_pullback_metric_coefficients g hW hψ
  have hcd : ∀ p, ContDiffAt ℝ 2 (chartDefect g ψ p) x := by
    intro p
    have h := ((hB.clm_apply (contDiffOn_const (c := EuclideanSpace.single p.1 (1 : ℝ)))
      ).clm_apply (contDiffOn_const (c := EuclideanSpace.single p.2 (1 : ℝ)))).sub
      (contDiffOn_const (c := if p.1 = p.2 then (1 : ℝ) else 0))
    exact (h.contDiffAt (hW.mem_nhds hx)).of_le ENat.LEInfty.out
  have hgram : coefficientGram (pullbackMetricCoefficients g ψ) = fun z =>
      svGram0 n + (coefficientGramCLM (EuclideanSpace ℝ (Fin n))).comp (svAssemble n)
        (fun p => chartDefect g ψ p z) := by
    funext z
    change coefficientGramCLM _ (pullbackMetricCoefficients g ψ z) = _
    rw [pullbackMetricCoefficients_eq_inner_add g ψ z, map_add]
    rfl
  rw [hgram]
  exact norm_jet2_const_add_sub_le _ (svGram0 n) (contDiffAt_pi.2 hcd)
    fun r hr => norm_iteratedFDeriv_pi_le (fun p => (hcd p).of_le (by exact_mod_cast hr)) hτ
      (hb r hr)

end Row

/-! ## The statement -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child B: the scalar curvature vanishes in the limit at the chart images**, proved. -/
theorem chartsScalarVanish : ChartsScalarVanishStatement.{u} E := by
  intro hn X T p U ψ hconv ε hε K hK
  obtain ⟨hU, hexh, hsm, hC⟩ := hconv
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hn]
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    (contDiffAt_scalarJet (svJ0_det 4)).continuousAt ε hε
  have hΦ := norm_nonneg (svAssemble 4)
  have hΨ := norm_nonneg ((coefficientGramCLM (EuclideanSpace ℝ (Fin 4))).comp (svAssemble 4))
  obtain ⟨τ1, hτ1, hΦτ⟩ : ∃ τ : ℝ, 0 < τ ∧ ‖svAssemble 4‖ * τ ≤ 1 / 2 := by
    refine ⟨1 / (2 * (‖svAssemble 4‖ + 1)), by positivity, ?_⟩
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨τ2, hτ2, hΨτ⟩ : ∃ τ : ℝ, 0 < τ ∧
      ‖(coefficientGramCLM (EuclideanSpace ℝ (Fin 4))).comp (svAssemble 4)‖ * τ < δ := by
    refine ⟨δ / (2 * (‖(coefficientGramCLM (EuclideanSpace ℝ (Fin 4))).comp
      (svAssemble 4)‖ + 1)), by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hΨ hδ.le]
  have hK' : IsCompact (Metric.cthickening 1 K) := hK.cthickening
  filter_upwards [hexh _ hK', hC _ hK' 0 τ1 hτ1, hC K hK 0 τ2 hτ2, hC K hK 1 τ2 hτ2,
    hC K hK 2 τ2 hτ2] with i hsub h0' h0 h1 h2 x hx
  have hWK' := Metric.thickening_subset_cthickening (1 : ℝ) K
  have hxW : x ∈ Metric.thickening 1 K := Metric.self_subset_thickening one_pos K hx
  have hψW := (hsm i).1.mono (hWK'.trans hsub)
  have hinj : ∀ y ∈ Metric.thickening 1 K, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (ψ i) y) := by
    intro y hy
    refine injective_mfderiv_of_chartDefect ((X i).data.S.base.metric (T i)) (ψ i) hτ1.le
      hΦτ fun q => ?_
    have h := h0' y (hWK' hy) q.1 q.2
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  have hR := metricScalarAt_eq_scalarJet ((X i).data.S.base.metric (T i))
    Metric.isOpen_thickening hψW hinj hV hxW
  have hxU : x ∈ U i := hsub (Metric.self_subset_cthickening K hx)
  have hJ := norm_jet2_coefficientGram_sub_le ((X i).data.S.base.metric (T i))
    (hU i).1 (hsm i).1 hxU hτ2.le fun r hr q => by
      interval_cases r
      exacts [h0 x hx q.1 q.2, h1 x hx q.1 q.2, h2 x hx q.1 q.2]
  have hd := hcont (x := jet2 (coefficientGram (pullbackMetricCoefficients
    ((X i).data.S.base.metric (T i)) (ψ i))) x) (by rw [dist_eq_norm]; linarith)
  rw [scalarJet_svJ0, Real.dist_eq, sub_zero] at hd
  rw [hR]
  exact hd.le

end RicciFlow.Bamler.Structure
