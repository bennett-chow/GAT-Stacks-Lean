/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyHeightRegularity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyHeightBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedCoefficients
import DifferentialGeometry.Geometry.Metric.RicciSoliton.HamiltonNormalizationLimit
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # The unit parallel height on arbitrary smooth charts of steady blow-downs

A priori the limiting Riemannian metric in this result may be any metric.
The smooth limit of the normalized physical heights has zero covariant
Hessian and unit gradient at every point. These are the identities used
in the splitting argument of BCDMZ, Proposition 3.1.
-/
noncomputable section
open Set Filter Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "I" => 𝓘(ℝ,E)
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "Form" => E →L[ℝ] E →L[ℝ] ℝ
private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup (Form) := inferInstance
private local instance : NormedSpace ℝ (Form) := inferInstance

private theorem norm_df_le_of_energy (g : SmoothRiemannianMetric I E) (f : E → ℝ) (x : E)
    {J : ℝ} (he : normGradSqFun g f x ≤ J) :
    ‖fderiv ℝ f x‖ ≤ √J * √‖coordinateInner g x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  intro v
  change |fderiv ℝ f x v| ≤ _
  have hd := inner_gradFun g f x v
  rw [mfderiv_eq_fderiv] at hd
  change g.inner x (gradFun g f x) v = fderiv ℝ f x v at hd
  rw [← hd]
  have hq : g.inner x v v ≤ ‖coordinateInner g x‖ * ‖v‖ ^ 2 := by
    change coordinateInner g x v v ≤ _
    have h := (coordinateInner g x).le_opNorm₂ v v
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,pow_two,mul_assoc] using h)
  have hlen := Real.sqrt_le_sqrt he
  calc
    _ ≤ _ := g.abs_metric_inner_le_sqrt_metric_quadratic x _ v
    _ ≤ √J * √(‖coordinateInner g x‖ * ‖v‖ ^ 2) :=
      mul_le_mul hlen (Real.sqrt_le_sqrt hq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (norm_nonneg _),Real.sqrt_sq (norm_nonneg v),mul_assoc]

private theorem small_ricci (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0))
    {U : Set E} (hU : IsOpen U) (r : ℕ → E → Form) (r₀ : E → Form)
    (hr : MapCInfConvergenceOnCompacts U r r₀)
    (hs : ∀ n, ContDiffOn ℝ ∞ (r n) U) (h₀ : ContDiffOn ℝ ∞ r₀ U) :
    MapCInfConvergenceOnCompacts U (fun n x => c n • r n x) (fun _ => 0) := by
  have hconst : MapCInfConvergenceOnCompacts U (fun n _ => c n) (fun _ => (0 : ℝ)) :=
    mapCInfConvergenceOnCompacts_of_tendsto_parameter (G := fun z (_ : E) => z)
      (A := univ) hU contDiffOn_fst c (fun _ => mem_univ _) (mem_univ _) hc
  let F : ℝ × Form → Form := fun p => p.1 • p.2
  have hF : ContDiff ℝ ∞ F := contDiff_fst.smul contDiff_snd
  have hpair := mapCInfConvergence_prodMk hU hconst hr (fun _ => contDiffOn_const) contDiffOn_const
    hs h₀
  have hh := MapCInfConvergenceOnCompacts.comp_of_finiteDimensional
    (A := fun _ => F) (Ainf := F) (V := univ) hU isOpen_univ hpair
    (mapCInfConvergence_const F) (fun i => contDiffOn_const.prodMk (hs i))
    (contDiffOn_const.prodMk h₀)
    (fun _ => hF.contDiffOn) hF.contDiffOn (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)
  simpa only [F,zero_smul] using hh

omit [FiniteDimensional ℝ E] in
private theorem at_point {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set E} {f : ℕ → E → V} {u : E → V} (h : MapCInfConvergenceOnCompacts U f u)
    {x : E} (hx : x ∈ U) : Tendsto (fun n => f n x) atTop (𝓝 (u x)) :=
  (tendstoUniformlyOn_of_cPConvergence (h {x} isCompact_singleton
    (singleton_subset_iff.mpr hx) 0)).tendsto_at (mem_singleton x)

private theorem energy_converges_of_smooth_height [NeZero (Module.finrank ℝ E)]
    {U : Set E} (hU : IsOpen U)
    (g : ℕ → SmoothRiemannianMetric I E) (g₀ : SmoothRiemannianMetric I E)
    (hg : ∀ i j : Idx, MapCInfConvergenceOnCompacts U
      (fun n => chartGramOnE (g n) 0 i j) (chartGramOnE g₀ 0 i j))
    (f : ℕ → E → ℝ) (u : E → ℝ) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (hu : ContDiffOn ℝ ∞ u U) (hfc : MapCInfConvergenceOnCompacts U f u) {x : E} (hx : x ∈ U) :
    Tendsto (fun n => normGradSqFun (g n) (f n) x) atTop (𝓝 (normGradSqFun g₀ u x)) := by
  have hv := hfc.fderivOn hU hf hu
  have hd := at_point hv hx
  have hinv := mapCInfConvergence_chartInvGram_of_gram g g₀ 0 hU (by simp) hg
  have hD (i : Idx) : Tendsto (fun n => fderiv ℝ (f n) x ((chartModelBasis E) i)) atTop
      (𝓝 (fderiv ℝ u x ((chartModelBasis E) i))) :=
    (ContinuousLinearMap.apply ℝ ℝ ((chartModelBasis E) i)).continuous.continuousAt.tendsto.comp hd
  exact tendsto_normGradSqFun_of_chart g g₀ f u 0 (x := x) (by simp)
    (Eventually.of_forall fun n =>
      ((hf n).contDiffAt (hU.mem_nhds hx)).contMDiffAt.mdifferentiableAt (by simp))
    ((hu.contDiffAt (hU.mem_nhds hx)).contMDiffAt.mdifferentiableAt (by simp))
    (fun i j => by simpa [chartInvGramOnE] using at_point (hinv i j) hx) (fun i => by
      simpa using hD i)

private theorem second_jet_eq_of_steady (g : SmoothRiemannianMetric I E) (f : E → ℝ)
    {x : E} (hf : ContDiffAt ℝ ∞ f x) (c : ℝ)
    (hH : ∀ v w, hessFun g f x v w = c * ricciTensor g x v w) :
    fderiv ℝ (fderiv ℝ f) x = coordinateConnection g x (fderiv ℝ f x) +
      c • coordinateRicci g x := by
  apply ContinuousLinearMap.coe_injective
  apply (chartModelBasis E).ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply (chartModelBasis E).ext
  intro j
  have h := second_derivative_eq_hessian_plus_connection g f hf i j
  rw [hH ((chartModelBasis E) i) ((chartModelBasis E) j)] at h
  exact h.trans (add_comm _ _)

private theorem hessian_zero_of_second_jet (g : SmoothRiemannianMetric I E) (f : E → ℝ)
    {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (hjet : fderiv ℝ (fderiv ℝ f) x = coordinateConnection g x (fderiv ℝ f x)) :
    hessFun g f x = 0 := by
  apply (chartModelBasis E).ext
  intro i
  apply (chartModelBasis E).ext
  intro j
  have h := second_derivative_eq_hessian_plus_connection g f hf i j
  rw [hjet] at h
  change hessFun g f x ((chartModelBasis E) i) ((chartModelBasis E) j) = 0
  exact (add_right_cancel (h.symm.trans (zero_add _).symm))

set_option maxHeartbeats 450000 in
-- Coordinate jets and the intrinsic Hessian expand several different model-space representations.
/-- The identified globally normalized height has unit gradient and vanishing
Riemannian Hessian on every genuine smooth steady-source coordinate window. -/
theorem unit_parallel_height_of_steady_gram
    [NeZero (Module.finrank ℝ E)] {U : Set E} (hU : IsOpen U)
    (g : ℕ → SmoothRiemannianMetric I E) (g₀ : SmoothRiemannianMetric I E)
    (hg : ∀ i j : Idx, MapCInfConvergenceOnCompacts U
      (fun n => chartGramOnE (g n) 0 i j) (chartGramOnE g₀ 0 i j))
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) (f : ℕ → E → ℝ) (u : E → ℝ)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (hp : ∀ x ∈ U, Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hH : ∀ n x, x ∈ U → ∀ v w, hessFun (g n) (f n) x v w = c n * ricciTensor (g n) x v w)
    (hE : ∀ n x, x ∈ U → normGradSqFun (g n) (f n) x = 1 - c n ^ 2 * metricScalarAt (g n) x) :
    ContDiffOn ℝ ∞ u U ∧ MapCInfConvergenceOnCompacts U f u ∧
      ∀ x ∈ U, hessFun g₀ u x = 0 ∧ normGradSqFun g₀ u x = 1 := by
  obtain ⟨hmetric,hr,hs,hΓ⟩ := coordinate_metric_fields_converge g g₀ hU hg
  have sm (G : SmoothRiemannianMetric I E) := coordinate_metric_fields_smooth G
  have hrz := small_ricci c hc hU _ _ hr
    (fun n => (sm (g n)).2.1.contDiffOn) (sm g₀).2.1.contDiffOn
  have hD (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ C : ℝ, ∀ n x, x ∈ K → ‖fderiv ℝ (f n) x‖ ≤ C := by
    obtain ⟨B,_,hG⟩ := hmetric.exists_iteratedFDeriv_bound hU
      (fun i => (sm (g i)).1.contDiffOn) (sm g₀).1.contDiffOn hK hKU
    obtain ⟨D,hD,hR⟩ := hs.exists_iteratedFDeriv_bound hU
      (fun i => (metricScalar_smooth (g i)).contDiff.contDiffOn)
      (metricScalar_smooth g₀).contDiff.contDiffOn hK hKU
    obtain ⟨L,hL⟩ := (hc.pow 2).bddAbove_range
    refine ⟨√(1 + L * D 0) * √(B 0),fun n x hx => ?_⟩
    apply (norm_df_le_of_energy (g n) (f n) x (J := 1 + L * D 0) ?_).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    · have hR' : |metricScalarAt (g n) x| ≤ D 0 := by
        simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hR 0 n x hx
      have hneg : -metricScalarAt (g n) x ≤ D 0 := (neg_le_abs _).trans hR'
      have hupp := (mul_le_mul_of_nonneg_left hneg (sq_nonneg (c n))).trans
        (mul_le_mul_of_nonneg_right (hL (mem_range_self n)) (hD 0))
      rw [hE n x (hKU hx)]
      linarith only [hupp]
    · simpa only [norm_iteratedFDeriv_zero] using hG 0 n x hx
  have hB (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ C : ℝ, ∀ n x, x ∈ K → ‖f n x‖ ≤ C ∧ ‖fderiv ℝ (f n) x‖ ≤ C := by
    obtain ⟨C,hC⟩ := height_value_bound_of_differential_bound hU f u
      (fun n _ hx => ((hf n).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) hp hD K hK hKU
    obtain ⟨D,hD'⟩ := hD K hK hKU
    exact ⟨max C D,fun n x hx => ⟨le_max_of_le_left (hC n x hx),le_max_of_le_right (hD' n x hx)⟩⟩
  obtain ⟨hu,hfc,hder⟩ := smooth_height_of_linear_hessian hU f u
    (fun n => coordinateConnection (g n)) (coordinateConnection g₀)
    (fun n x => c n • coordinateRicci (g n) x)
    hf (fun n => (sm (g n)).2.2.contDiffOn) (sm g₀).2.2.contDiffOn
    (fun n => (contDiffOn_const (c := c n)).smul (sm (g n)).2.1.contDiffOn) hΓ hrz
    (fun n x hx => second_jet_eq_of_steady (g n) (f n) ((hf n).contDiffAt (hU.mem_nhds hx))
      (c n) (hH n x hx)) hB hp
  refine ⟨hu,hfc,fun x hx => ⟨?_,?_⟩⟩
  · exact hessian_zero_of_second_jet g₀ u (hu.contDiffAt (hU.mem_nhds hx)) (hder hx)
  · have hgn := energy_converges_of_smooth_height hU g g₀ hg f u hf hu hfc hx
    have hz := (hc.pow 2).mul (at_point hs hx)
    have hone := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
    apply tendsto_nhds_unique hgn
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero] using
      hone.congr (fun n => (hE n x hx).symm)

end BryantBlueprint.SphericalEnd
