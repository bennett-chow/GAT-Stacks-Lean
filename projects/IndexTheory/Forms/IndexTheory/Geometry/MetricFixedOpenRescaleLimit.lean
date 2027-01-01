import IndexTheory.Geometry.MetricFixedOpenRescale
import IndexTheory.Analysis.TwoJetDilationLimit
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! # C² convergence of the actual metric on a fixed annulus -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open scoped Topology Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)

/-- Exterior C² decay yields uniform convergence of the actual rescaled
metric's complete two-jet on any fixed open set separated from the origin. -/
theorem tendstoUniformlyOn_rescaleMetricOnFixedOpen_twoJet
    (U A : Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (B : E →L[ℝ] E →L[ℝ] ℝ) {C τ Rdecay Rdom a : ℝ}
    (hC : 0 ≤ C) (hτ : 0 < τ) (ha : 0 < a)
    (hA : ∀ x ∈ A, a ≤ ‖x‖) (hU : ∀ x : E, Rdom ≤ ‖x‖ → x ∈ U)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ y : E, Rdecay ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k (fun z => metricCoefficientsOnOpen U g z - B) y‖ ≤
        C * ‖y‖ ^ (-τ - (k : ℝ))) :
    let H := fun R => metricCoefficientsOnOpen A (rescaleMetricOnFixedOpen U A g R)
    TendstoUniformlyOn
      (fun R x => (H R x,fderiv ℝ (H R) x,fderiv ℝ (fderiv ℝ (H R)) x))
      (fun _ => (B,0,0)) atTop (A : Set E) := by
  intro H
  let F : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ :=
    fun R x => metricCoefficientsOnOpen U g (R • x)-B
  let G : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ :=
    fun R x => metricCoefficientsOnOpen U g (R • x)
  have hf := tendstoUniformlyOn_twoJet_rescale
    (fun z => metricCoefficientsOnOpen U g z - B) hC hτ ha hdecay
  have hder (R : ℝ) : fderiv ℝ (F R) = fderiv ℝ (G R) := by
    funext x
    exact fderiv_sub_const B
  have hc : UniformContinuous (fun J : (E →L[ℝ] E →L[ℝ] ℝ) ×
      (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) =>
      (J.1+B,J.2)) :=
    (uniformContinuous_fst.add uniformContinuous_const).prodMk uniformContinuous_snd
  have hg := hc.comp_tendstoUniformlyOn hf
  change TendstoUniformlyOn
    (fun R x => (F R x+B,fderiv ℝ (F R) x,fderiv ℝ (fderiv ℝ (F R)) x))
    (fun _ => (0+B,0,0)) atTop {x : E | a ≤ ‖x‖} at hg
  simp only [hder,zero_add] at hg
  have hG : TendstoUniformlyOn
    (fun R x => (G R x,fderiv ℝ (G R) x,fderiv ℝ (fderiv ℝ (G R)) x))
    (fun _ => (B,0,0)) atTop {x : E | a ≤ ‖x‖} := by
    simpa only [F,sub_add_cancel,G] using hg
  rw [Metric.tendstoUniformlyOn_iff] at hG ⊢
  intro ε hε
  filter_upwards [hG ε hε,eventually_ge_atTop (max 1 (Rdom/a))] with R hR hlarge
  have hpos : 0 < R := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hlarge)
  have ht : Rdom ≤ R*a := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hlarge)
  intro x hx
  have heq := metricCoefficientsOnFixedOpen_eventuallyEq_rescale U A g hpos hA hU ht ⟨x,hx⟩
  change H R =ᶠ[𝓝 x] G R at heq
  rw [heq.eq_of_nhds,heq.fderiv_eq,(heq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
  exact hR x (hA x hx)

end IndexTheory
