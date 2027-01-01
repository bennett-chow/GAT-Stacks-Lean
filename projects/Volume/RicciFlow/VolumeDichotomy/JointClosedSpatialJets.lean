/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.CompactBounds
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Parameter
import DifferentialGeometry.Analysis.Calculus.MapConvergence.UniformParameter

/-! # Spatial jets from honest joint smooth convergence on a closed slab

There is no common future-time convergence window in this result. Each map is
smooth near each retained point; these smooth neighborhoods may depend on the
row. Joint derivative convergence is required only on the closed product set.
Affine spatial restriction bounds each spatial derivative by the corresponding
joint derivative at the same point.

The closed-slab interpretation follows GSM77, `tex/chapters/chapter6.tex`,
the mixed-derivative topology immediately preceding `definition of convergence
fam`: all parabolic orders contain every ordinary joint derivative order.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
open DifferentialGeometry.Analysis DifferentialGeometry.CheegerGromovCompactness
namespace RicciFlow.VolumeDichotomy
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem iteratedFDeriv_comp_affine_at
    {D G B : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : D → B} (a : D) (L : G →L[ℝ] D) (x : G)
    (hf : ContDiffAt ℝ ∞ f (a + L x)) (r : ℕ) :
    iteratedFDeriv ℝ r (fun y => f (a+L y)) x =
      (iteratedFDeriv ℝ r f (a + L x)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨s,hs,hfs⟩ := hf.contDiffOn (m := r)
    (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤)) (by simp)
  obtain ⟨V,hVs,hV,hx⟩ := mem_nhds_iff.mp hs
  exact iteratedFDeriv_comp_affine hV (hfs.mono hVs) a L hx

/-- Spatial restriction costs only a fixed linear-inclusion operator norm, in
any derivative order. Smoothness is local at the actual evaluated point. -/
theorem mapDerivNorm_spatial_slice_le_joint
    {f g : P × E → F} (t : P) (x : E)
    (hf : ContDiffAt ℝ ∞ f (t, x)) (hg : ContDiffAt ℝ ∞ g (t, x)) (r : ℕ) :
    mapDerivNorm r (fun y => f (t,y)) (fun y => g (t,y)) x ≤
      mapDerivNorm r f g (t,x) * ‖ContinuousLinearMap.inr ℝ P E‖^r := by
  let L := ContinuousLinearMap.inr ℝ P E
  have hs : ContDiffAt ℝ ∞ (fun q => f q-g q) ((t,0)+L x) := by
    simpa only [L,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add]
      using hf.sub hg
  have he : (fun y => f (t,y)-g (t,y)) =
      (fun y => (fun q => f q-g q) ((t,0)+L y)) := by
    funext y
    simp only [L,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add]
  unfold mapDerivNorm
  rw [he,iteratedFDeriv_comp_affine_at (t,0) L x hs r]
  have hn := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ r (fun q => f q-g q) ((t,0)+L x)) (fun _ : Fin r => L)
  simpa [L] using hn

/-- Joint smooth convergence on a compact parameter slab gives uniform spatial
jets through its boundary, without convergence on any larger time interval. -/
theorem uniform_spatial_mapDerivNorm_of_closed_joint_mapCInf
    {J : Set P} {U : Set E} (hJ : IsCompact J)
    {f : ℕ → P × E → F} {f₀ : P × E → F}
    (hf : ∀ n q, q ∈ J ×ˢ U → ContDiffAt ℝ ∞ (f n) q)
    (hf₀ : ∀ q, q ∈ J ×ˢ U → ContDiffAt ℝ ∞ f₀ q)
    (hconv : MapCInfConvergenceOnCompacts (J ×ˢ U) f f₀)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ x ∈ K,
      mapDerivNorm r (fun y => f n (t,y)) (fun y => f₀ (t,y)) x ≤ ε := by
  intro ε hε
  let C := ‖ContinuousLinearMap.inr ℝ P E‖^r
  have hC : 0 ≤ C := by positivity
  have hδ : 0 < ε/(C+1) := div_pos hε (by positivity)
  obtain ⟨N,hN⟩ := hconv (J ×ˢ K) (hJ.prod hK) (prod_mono_right hKU) r
    (ε/(C+1)) hδ
  refine ⟨N,fun n hn t ht x hx => ?_⟩
  calc
    _ ≤ mapDerivNorm r (f n) f₀ (t,x) * C :=
      mapDerivNorm_spatial_slice_le_joint t x (hf n (t,x) ⟨ht,hKU hx⟩)
        (hf₀ (t,x) ⟨ht,hKU hx⟩) r
    _ ≤ (ε/(C+1))*C := mul_le_mul_of_nonneg_right (hN n hn r le_rfl (t,x) ⟨ht,hx⟩) hC
    _ ≤ ε := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < C+1)]
      nlinarith

/-- The same closed-slab result in the usual difference-of-spatial-derivatives
form, as required by the pinned chart calculus. -/
theorem uniform_spatial_iteratedFDeriv_of_closed_joint_mapCInf
    {J : Set P} {U : Set E} (hJ : IsCompact J)
    {f : ℕ → P × E → F} {f₀ : P × E → F}
    (hf : ∀ n q, q ∈ J ×ˢ U → ContDiffAt ℝ ∞ (f n) q)
    (hf₀ : ∀ q, q ∈ J ×ˢ U → ContDiffAt ℝ ∞ f₀ q)
    (hconv : MapCInfConvergenceOnCompacts (J ×ˢ U) f f₀)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (fun y => f n (t,y)) x -
        iteratedFDeriv ℝ r (fun y => f₀ (t,y)) x‖ ≤ ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := uniform_spatial_mapDerivNorm_of_closed_joint_mapCInf hJ hf hf₀ hconv
    hK hKU r ε hε
  refine ⟨N,fun n hn t ht x hx => ?_⟩
  have hfn : ContDiffAt ℝ r (fun y => f n (t,y)) x :=
    ((hf n (t,x) ⟨ht,hKU hx⟩).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by exact_mod_cast le_top)
  have hfl : ContDiffAt ℝ r (fun y => f₀ (t,y)) x :=
    ((hf₀ (t,x) ⟨ht,hKU hx⟩).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by exact_mod_cast le_top)
  have hh := hN n hn t ht x hx
  unfold mapDerivNorm at hh
  rw [show (fun y => f n (t,y)-f₀ (t,y)) =
    (fun y => f n (t,y))-(fun y => f₀ (t,y)) from rfl,
    iteratedFDeriv_sub_apply hfn hfl] at hh
  exact hh

/-- Joint convergence on the closed parameter slab gives smooth convergence of
spatial slices even when the selected parameters move toward an endpoint. -/
theorem moving_spatial_slices_of_closed_joint_mapCInf
    {J : Set P} {U : Set E} (hJ : IsCompact J) (hU : IsOpen U)
    {f : ℕ → P × E → F} {f₀ : P × E → F}
    (hf : ∀ n q, q ∈ J ×ˢ U → ContDiffAt ℝ ∞ (f n) q)
    (hf₀ : ∀ q, q ∈ J ×ˢ U → ContDiffAt ℝ ∞ f₀ q)
    (hconv : MapCInfConvergenceOnCompacts (J ×ˢ U) f f₀)
    (θ : ℕ → ℕ) (hθ : Tendsto θ atTop atTop)
    (τ : ℕ → P) (hτ : ∀ n, τ n ∈ J) {t : P} (ht : t ∈ J)
    (htend : Tendsto τ atTop (𝓝 t)) :
    MapCInfConvergenceOnCompacts U
      (fun n y => f (θ n) (τ n,y)) (fun y => f₀ (t,y)) := by
  have hfc : ∀ n t, t ∈ J → ContDiffOn ℝ ∞ (fun y => f n (t,y)) U := by
    intro n t ht y hy
    exact ((hf n (t,y) ⟨ht,hy⟩).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have hlc : ContDiffOn ℝ ∞ f₀ (J ×ˢ U) :=
    fun q hq => (hf₀ q hq).contDiffWithinAt
  have hls (t : P) (ht : t ∈ J) : ContDiffOn ℝ ∞ (fun y => f₀ (t,y)) U :=
    hlc.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨ht,hy⟩)
  exact mapCInfConvergenceOnCompacts_of_uniform_spatial_jets hU
    (fun n t y => f n (t,y)) (fun t y => f₀ (t,y)) hfc hls
    (fun K hK hKU r => uniform_spatial_iteratedFDeriv_of_closed_joint_mapCInf
      hJ hf hf₀ hconv hK hKU r) θ hθ τ hτ ht
    (mapCInfConvergenceOnCompacts_of_tendsto_parameter
      (G := fun t y => f₀ (t,y)) hU hlc τ hτ ht htend)

end RicciFlow.VolumeDichotomy
