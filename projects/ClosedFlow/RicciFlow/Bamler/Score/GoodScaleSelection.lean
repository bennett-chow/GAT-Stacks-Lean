/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.LogarithmicGoodScale
import RicciFlow.Bamler.Score.Evolution
import RicciFlow.Bamler.Score.DirichletForm
/-! # A good Fisher scale in one fixed tangent plane

EntropyRevision iteration136, prop:fixed-plane-good-scale. Actual same-kernel
Fisher and initial Dirichlet quantities are used throughout. The finite-family
version is stronger and specializes to any orthonormal basis of a fixed plane.
No eigenvector is differentiated, no pointwise gradient bound is assumed, and
the selected scale is strictly interior even for a zero deficit budget.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual scaled-score initial Dirichlet form at a varying backward scale. -/
def kernelScoreDirichletScale (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (t : ℝ) (x : M) (v w : TangentSpace I x) (τ : ℝ) : ℝ :=
  4 * τ ^ 2 * ∫ y, (g (t - τ)).inner y
    (gradientFun (g (t - τ)) (kernelScore K t (t - τ) x v) y)
    (gradientFun (g (t - τ)) (kernelScore K t (t - τ) x w) y)
      ∂conjugateKernelMeasure g K t x (t - τ)

/-- Fixed-family trace deficit of the actual Fisher form. -/
def kernelFisherTraceDeficit (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (t : ℝ) (x : M) {ι : Type*} (J : Finset ι) (v : ι → TangentSpace I x) (τ : ℝ) : ℝ :=
  ∑ i ∈ J, ((g t).inner x (v i) (v i) - kernelFisherScale g K t x (v i) (v i) τ)

/-- Fixed-family trace of the actual initial Dirichlet form minus Fisher. -/
def kernelFisherTraceProduction (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (t : ℝ) (x : M) {ι : Type*} (J : Finset ι) (v : ι → TangentSpace I x) (τ : ℝ) : ℝ :=
  ∑ i ∈ J, (kernelScoreDirichletScale g K t x (v i) (v i) τ -
    kernelFisherScale g K t x (v i) (v i) τ)

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (htb : t ≤ b)
include hK hg htb

/-- The varying-scale Dirichlet quantity is the canonical heat-score initial form. -/
theorem kernelScoreDirichletScale_eq {τ : ℝ} (hτ : τ ∈ Ioc 0 (t - a))
    (x : M) (v w : TangentSpace I x) :
    kernelScoreDirichletScale g K t x v w τ =
      canonicalHeatScoreDirichletForm hK hg (show a ≤ t - τ by linarith [hτ.2])
        (show t - τ < t by linarith [hτ.1]) htb x v w := by
  rw [canonicalHeatScoreDirichletForm_apply]
  have he (v : TangentSpace I x) : canonicalHeatScore g K (t - τ) t x v (t - τ) =
      fun y => 2 * τ * kernelScore K t (t - τ) x v y := by
    funext y
    rw [canonicalHeatScore_initial]
    congr 1
    ring
  unfold canonicalHeatScoreGram
  rw [he v,he w]
  have hd (v : TangentSpace I x) (y : M) :=
    (kernelScore_contMDiff hK (show a ≤ t - τ by linarith [hτ.2])
      (show t - τ < t by linarith [hτ.1]) htb x v).mdifferentiable (by simp) y
  have hgrad (v : TangentSpace I x) (y : M) :
      gradientFun (g (t - τ)) (fun z => 2 * τ * kernelScore K t (t - τ) x v z) y =
      (2 * τ) • gradientFun (g (t - τ)) (kernelScore K t (t - τ) x v) y :=
    gradientFun_const_smul (g (t - τ)) (2 * τ) (hd v y)
  simp_rw [hgrad]
  unfold kernelScoreDirichletScale
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

/-- The actual fixed-family deficit has derivative production divided by scale. -/
theorem kernelFisherTraceDeficit_hasDerivAt {τ : ℝ} (hτ : τ ∈ Ioo 0 (t - a))
    (x : M) {ι : Type*} (J : Finset ι) (v : ι → TangentSpace I x) :
    HasDerivAt (kernelFisherTraceDeficit g K t x J v)
      (kernelFisherTraceProduction g K t x J v τ / τ) τ := by
  have hd (i : ι) (_ : i ∈ J) := (kernelFisherScale_hasDerivAt hK htb hg hτ x (v i) (v i)).const_sub
    ((g t).inner x (v i) (v i))
  have h := HasDerivAt.fun_sum hd
  apply h.congr_deriv
  unfold kernelFisherTraceProduction kernelScoreDirichletScale
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hτ.1.ne']
  ring

omit [I.Boundaryless] in
/-- Joint endpoint continuity gives continuity of every actual fixed-family trace deficit. -/
theorem kernelFisherTraceDeficit_continuousOn (hat : a < t)
    (x : M) {ι : Type*} (J : Finset ι) (v : ι → TangentSpace I x) :
    ContinuousOn (kernelFisherTraceDeficit g K t x J v) (Ioc 0 (t - a)) :=
  continuousOn_finsetSum J (fun i _ => continuousOn_const.sub
    (kernelFisherScale_continuousOn hK htb hg hat x (v i) (v i)))

/-- Each fixed-family deficit is nondecreasing with backward scale. -/
theorem kernelFisherTraceDeficit_monotoneOn (hat : a < t)
    (hSR : ∀ r ∈ Ioo a t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) {ι : Type*} (J : Finset ι) (v : ι → TangentSpace I x) :
    MonotoneOn (kernelFisherTraceDeficit g K t x J v) (Ioc 0 (t - a)) := by
  intro τ hτ σ hσ hτσ
  exact Finset.sum_le_sum (fun i _ => sub_le_sub_left
    (kernelFisherScale_antitoneOn_Ioc hK htb hg hat hSR x (v i) hτ hσ hτσ) _)

/-- Actual Fisher upper bounds give nonnegative deficits, without a chosen moving frame. -/
theorem kernelFisherTraceDeficit_nonneg {τ : ℝ} (hτ : τ ∈ Ioc 0 (t - a))
    (hSR : ∀ r ∈ Ioo a t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) {ι : Type*} (J : Finset ι) (v : ι → TangentSpace I x) :
    0 ≤ kernelFisherTraceDeficit g K t x J v τ := by
  apply Finset.sum_nonneg
  intro i _
  apply sub_nonneg.mpr
  rw [kernelFisherScale_eq hK htb hτ]
  exact kernelFisherForm_le_metric hK hg _ _ htb
    (fun r hr => hSR r ⟨by linarith [hτ.2,hr.1],hr.2⟩) x (v i)
/-- Logarithmic selection for actual same-kernel traces of a fixed finite tangent family.
For an orthonormal basis of a fixed plane these are exactly its two compressed traces. -/
theorem exists_kernelFisher_good_scale {T θ δ : ℝ} (hT : 0 < T) (hTa : T ≤ t - a)
    (hθ : 0 < θ) (hθ1 : θ < 1)
    (hSR : ∀ r ∈ Ioo a t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) {ι : Type*} (J : Finset ι) (v : ι → TangentSpace I x)
    (hδ : kernelFisherTraceDeficit g K t x J v T ≤ δ) :
    (∀ τ ∈ Icc (θ * T) T, kernelFisherTraceDeficit g K t x J v τ ≤ δ) ∧
    ∃ τ ∈ Ioo (θ * T) T, 0 ≤ kernelFisherTraceProduction g K t x J v τ ∧
      kernelFisherTraceProduction g K t x J v τ ≤ δ / Real.log (θ⁻¹) := by
  have hat : a < t := by linarith
  have hlow : 0 < θ * T := mul_pos hθ hT
  have hlt : θ * T < T := by nlinarith
  have hsub : Icc (θ * T) T ⊆ Ioc 0 (t - a) :=
    fun _ hr => ⟨hlow.trans_le hr.1,hr.2.trans hTa⟩
  apply RicciFlow.Analysis.Calculus.exists_logarithmic_good_scale hT hθ hθ1
    ((kernelFisherTraceDeficit_continuousOn hK hg htb hat x J v).mono hsub)
    (fun τ hτ => kernelFisherTraceDeficit_hasDerivAt hK hg htb
      ⟨hlow.trans hτ.1, hτ.2.trans_le hTa⟩ x J v)
    ((kernelFisherTraceDeficit_monotoneOn hK hg htb hat hSR x J v).mono hsub)
    (kernelFisherTraceDeficit_nonneg hK hg htb ⟨hlow,hlt.le.trans hTa⟩ hSR x J v) hδ

omit [I.Boundaryless] hg in
/-- For a unit frame, the actual deficit is the fixed-plane Fisher trace deficit. -/
theorem kernelFisherTraceDeficit_eq_unit_sum {τ : ℝ} (hτ : τ ∈ Ioc 0 (t - a))
    (x : M) {ι : Type*} (J : Finset ι) (v : ι → TangentSpace I x)
    (hv : ∀ i ∈ J, (g t).inner x (v i) (v i) = 1) :
    kernelFisherTraceDeficit g K t x J v τ =
      ∑ i ∈ J, (1 - kernelFisherForm hK (show a ≤ t - τ by linarith [hτ.2])
        (show t - τ < t by linarith [hτ.1]) htb x (v i) (v i)) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [hv i hi, kernelFisherScale_eq hK htb hτ]

/-- Actual production equals the canonical initial Dirichlet-minus-Fisher trace. -/
theorem kernelFisherTraceProduction_eq_sum {τ : ℝ} (hτ : τ ∈ Ioc 0 (t - a))
    (x : M) {ι : Type*} (J : Finset ι) (v : ι → TangentSpace I x) :
    kernelFisherTraceProduction g K t x J v τ =
      ∑ i ∈ J, (canonicalHeatScoreDirichletForm hK hg
        (show a ≤ t - τ by linarith [hτ.2]) (show t - τ < t by linarith [hτ.1])
        htb x (v i) (v i) -
      kernelFisherForm hK (show a ≤ t - τ by linarith [hτ.2])
        (show t - τ < t by linarith [hτ.1]) htb x (v i) (v i)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [kernelScoreDirichletScale_eq hK hg htb hτ, kernelFisherScale_eq hK htb hτ]

/-- A fixed tangent plane, represented by any one orthonormal basis, has a good scale.
The basis is chosen once and is never differentiated. Zero-dimensional planes are allowed. -/
theorem exists_kernelFisher_fixed_plane_good_scale {T θ δ : ℝ} (hT : 0 < T)
    (hTa : T ≤ t - a) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hSR : ∀ r ∈ Ioo a t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) (S : Submodule ℝ (TangentSpace I x)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℝ S)
    (hB : ∀ i j, (g t).inner x (B i : TangentSpace I x) (B j : TangentSpace I x) =
      if i = j then 1 else 0)
    (hδ : (∑ i, (1 - kernelFisherScale g K t x (B i) (B i) T)) ≤ δ) :
    (∀ τ ∈ Icc (θ * T) T, (∑ i, (1 - kernelFisherScale g K t x (B i) (B i) τ)) ≤ δ) ∧
    ∃ τ ∈ Ioo (θ * T) T,
      0 ≤ ∑ i, (kernelScoreDirichletScale g K t x (B i) (B i) τ -
        kernelFisherScale g K t x (B i) (B i) τ) ∧
      (∑ i, (kernelScoreDirichletScale g K t x (B i) (B i) τ -
        kernelFisherScale g K t x (B i) (B i) τ)) ≤ δ / Real.log (θ⁻¹) := by
  classical
  have hu (τ : ℝ) : kernelFisherTraceDeficit g K t x Finset.univ
      (fun i => (B i : TangentSpace I x)) τ =
      ∑ i, (1 - kernelFisherScale g K t x (B i) (B i) τ) := by
    unfold kernelFisherTraceDeficit
    apply Finset.sum_congr rfl
    intro i _
    rw [hB i i, ite_eq_left rfl]
  have hd : kernelFisherTraceDeficit g K t x Finset.univ
      (fun i => (B i : TangentSpace I x)) T ≤ δ := by rw [hu]; exact hδ
  have h := exists_kernelFisher_good_scale hK hg htb hT hTa hθ hθ1 hSR x
    Finset.univ (fun i => (B i : TangentSpace I x)) hd
  simpa only [hu,kernelFisherTraceProduction] using h

end RicciFlow.Bamler.Score
