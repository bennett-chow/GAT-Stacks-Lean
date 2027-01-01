/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartConjugateShift

/-! # The actual first derivatives read from smooth spacetime chart convergence -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff
namespace Bamler.MetricFlow.SmoothConvergence
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A smooth compact limit has pointwise convergence of the full real-coordinate
Fréchet derivative in the product chart at the specified physical point. -/
theorem CInfLocConvergesOn.tendsto_fderiv_prod_chartAt {U : Set (ℝ × M)}
    {F : ℕ → ℝ × M → ℝ} {f : ℝ × M → ℝ} (h : CInfLocConvergesOn (n := d) U F f)
    {t : ℝ} {x : M} (hx : (t, x) ∈ U)
    (hF : ∀ᶠ n in atTop, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ (F n) (t, x))
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ f (t, x)) :
    let e := chartAt E x
    let q := (t,e x)
    let Ψ := fun (u : ℝ × M → ℝ) (z : ℝ × E) => u (z.1,e.symm z.2)
    Tendsto (fun n => fderiv ℝ (Ψ (F n)) q) atTop (𝓝 (fderiv ℝ (Ψ f) q)) := by
  let c := (OpenPartialHomeomorph.refl ℝ).prod (chartAt E x)
  let q := c (t, x)
  have hs : (t, x) ∈ c.source := ⟨mem_univ _,mem_chart_source E x⟩
  have hq : q ∈ c.target := c.map_source hs
  have he : c.symm q = (t, x) := c.left_inv hs
  have hD {u : ℝ × M → ℝ} (hu : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ u (t, x)) :
      DifferentiableAt ℝ (fun z => u (c.symm z)) q := by
    rw [← he] at hu
    have hcomp := hu.comp q
      ((contMDiffOn_prod_chartAt_symm x).contMDiffAt (c.open_target.mem_nhds hq))
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt (by simp)
  have hqU : q ∈ c.target ∩ c.symm ⁻¹' U := ⟨hq,by simpa only [mem_preimage,he] using hx⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := h.2 c (contMDiffOn_prod_chartAt_symm x) {q} (isCompact_singleton)
    (singleton_subset_iff.mpr hqU) 1 (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N,hF] with n hn hFn
  have hb := hN n hn 1 le_rfl q (mem_singleton q)
  unfold mapDerivNorm at hb
  rw [norm_iteratedFDeriv_one,fderiv_fun_sub (hD hFn) (hD hf)] at hb
  rw [dist_eq_norm]
  change ‖fderiv ℝ (fun z => F n (c.symm z)) q - fderiv ℝ (fun z => f (c.symm z)) q‖ < ε
  exact hb.trans_lt (half_lt_self hε)

private theorem differentiableAt_prod_chartAt {t : ℝ} {x : M} {u : ℝ × M → ℝ}
    (hu : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ u (t, x)) :
    DifferentiableAt ℝ (fun z : ℝ × E => u (z.1,(chartAt E x).symm z.2)) (t,chartAt E x x) := by
  let c := (OpenPartialHomeomorph.refl ℝ).prod (chartAt E x)
  have hs : (t, x) ∈ c.source := ⟨mem_univ _,mem_chart_source E x⟩
  have hq := c.map_source hs
  have h' : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ u (c.symm (c (t, x))) := by
    rwa [c.left_inv hs]
  exact (contMDiffAt_iff_contDiffAt.mp (h'.comp _
    ((contMDiffOn_prod_chartAt_symm x).contMDiffAt (c.open_target.mem_nhds hq)))).differentiableAt
      (by simp)

/-- Both the physical time derivative at fixed chart point and every spatial
coordinate derivative converge at that point. -/
theorem CInfLocConvergesOn.tendsto_time_and_spatial_derivatives {U : Set (ℝ × M)}
    {F : ℕ → ℝ × M → ℝ} {f : ℝ × M → ℝ} (h : CInfLocConvergesOn (n := d) U F f)
    {t : ℝ} {x : M} (hx : (t, x) ∈ U)
    (hF : ∀ᶠ n in atTop, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ (F n) (t, x))
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ f (t, x)) :
    Tendsto (fun n => deriv (fun s => F n (s,x)) t) atTop (𝓝 (deriv (fun s => f (s,x)) t)) ∧
      ∀ v : E, Tendsto (fun n => fderiv ℝ (fun y => F n (t,(chartAt E x).symm y))
        (chartAt E x x) v) atTop (𝓝 (fderiv ℝ (fun y => f (t,(chartAt E x).symm y))
          (chartAt E x x) v)) := by
  let e := chartAt E x
  let q := (t,e x)
  let Ψ := fun (u : ℝ × M → ℝ) (z : ℝ × E) => u (z.1,e.symm z.2)
  have hD := h.tendsto_fderiv_prod_chartAt hx hF hf
  have atv (v : ℝ × E) : Tendsto (fun n => fderiv ℝ (Ψ (F n)) q v) atTop
      (𝓝 (fderiv ℝ (Ψ f) q v)) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp hD
  have htime {u : ℝ × M → ℝ} (hu : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ u (t, x)) :
      deriv (fun s => u (s,x)) t = fderiv ℝ (Ψ u) q (1,0) := by
    have h' := ((differentiableAt_prod_chartAt hu).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_left t (e x))).hasDerivAt.deriv
    have he := e.left_inv (mem_chart_source E x)
    change deriv (fun s => u (s,e.symm (e x))) t = fderiv ℝ (Ψ u) q (1,0) at h'
    rwa [he] at h'
  have hsp {u : ℝ × M → ℝ} (hu : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ u (t, x)) (v : E) :
      fderiv ℝ (fun y => u (t,e.symm y)) (e x) v = fderiv ℝ (Ψ u) q (0,v) := by
    have h' := ((differentiableAt_prod_chartAt hu).hasFDerivAt.comp (e x)
      ((hasFDerivAt_const t (e x)).prodMk (hasFDerivAt_id (e x)))).fderiv
    exact congrArg (fun T : E →L[ℝ] ℝ => T v) h'
  constructor
  · rw [htime hf]
    exact (atv (1,0)).congr' (hF.mono fun _ hu => (htime hu).symm)
  · intro v
    rw [hsp hf v]
    exact (atv (0,v)).congr' (hF.mono fun _ hu => (hsp hu v).symm)

end Bamler.MetricFlow.SmoothConvergence
