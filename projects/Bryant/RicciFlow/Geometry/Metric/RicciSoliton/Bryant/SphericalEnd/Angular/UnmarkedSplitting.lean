/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedAxis
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedBootstrap
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Parameter

/-! # The smooth splitting potential in cylinder coordinates

A smooth limit of spatial metric coefficients and the three rescaled soliton
equations force the centered potential itself to converge smoothly on a
smaller cylinder chart, up to the orientation of the axial factor.
-/

open Set Filter Metric
open scoped ContDiff Topology
open DifferentialGeometry.CheegerGromovCompactness
noncomputable section
namespace BryantBlueprint.SphericalEnd

private theorem uniform_of_moving_points {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    {a : ℕ → X → Z} {b : X → Z} {K : Set X} (hK : IsCompact K) (hb : ContinuousOn b K)
    (h : ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ x : ℕ → X, ∀ p ∈ K,
      Tendsto x atTop (𝓝[K] p) → Tendsto (fun i => a (n i) (x i)) atTop (𝓝 (b p))) :
    TendstoUniformlyOn a b atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hh
  have bad (i : ℕ) : ∃ n ≥ i, ∃ x ∈ K, ε ≤ dist (b x) (a n x) := by
    by_contra! hn
    exact hh ((eventually_ge_atTop i).mono fun n hni => hn n hni)
  choose n hn x hx hd using bad
  obtain ⟨p, hp, σ, hσ, hlim⟩ := hK.tendsto_subseq hx
  have hx' : Tendsto (x ∘ σ) atTop (𝓝[K] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun i => hx (σ i)⟩
  have hnσ := (tendsto_atTop_mono hn tendsto_id).comp hσ.tendsto_atTop
  have h₁ := h (n ∘ σ) hnσ (x ∘ σ) p hp hx'
  have h₂ := (hb p hp).tendsto.comp hx'
  have hh' := (h₂.dist h₁).eventually_lt_const (by simpa using hε : dist (b p) (b p) < ε)
  obtain ⟨i, hi⟩ := hh'.exists
  exact (hd (σ i)).not_gt hi

private theorem parameter_constants {Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {c : ℕ → Z} {l : Z}
    (hc : Tendsto c atTop (𝓝 l)) {U : Set E} (hU : IsOpen U) :
    MapCInfConvergenceOnCompacts U (fun n _ => c n) (fun _ => l) :=
  mapCInfConvergenceOnCompacts_of_tendsto_parameter (G := fun z (_ : E) => z)
    (A := univ) hU contDiffOn_fst c (fun _ => mem_univ _) (mem_univ _) hc

/-- Continuous bilinear form written on a cylinder product chart. -/
abbrev CylinderForm (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  (P × ℝ) →L[ℝ] (P × ℝ) →L[ℝ] ℝ

private local instance (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    NormedAddCommGroup ((P × ℝ) →L[ℝ] ℝ) := inferInstance

private local instance (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    NormedSpace ℝ ((P × ℝ) →L[ℝ] ℝ) := inferInstance

private local instance (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    NormedAddCommGroup (CylinderForm P) := inferInstance

private local instance (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    NormedSpace ℝ (CylinderForm P) := inferInstance

/-- The action of the coordinate Christoffel tensor on a covector. -/
abbrev CylinderConnection (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  ((P × ℝ) →L[ℝ] ℝ) →L[ℝ] CylinderForm P

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Spatial coefficient form of the ambient splitting estimate. Here `g`,
`r`, `s` and `Γ` are the metric, Ricci tensor, scalar and Christoffel
action in product coordinates. The equations use `u` and its metric-dual
gradient `v`. No convergence of either is given. -/
theorem exists_smooth_signed_potential
    {U K : Set (P × ℝ)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hconv : Convex ℝ K) (h₀ : (0 : P × ℝ) ∈ K)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0))
    (g r : ℕ → P × ℝ → CylinderForm P) (g₀ r₀ : P × ℝ → CylinderForm P)
    (s : ℕ → P × ℝ → ℝ) (s₀ : P × ℝ → ℝ)
    (Γ : ℕ → P × ℝ → CylinderConnection P) (Γ₀ : P × ℝ → CylinderConnection P)
    (hg : MapCInfConvergenceOnCompacts U g g₀) (hr : MapCInfConvergenceOnCompacts U r r₀)
    (hs : MapCInfConvergenceOnCompacts U s s₀) (hΓ : MapCInfConvergenceOnCompacts U Γ Γ₀)
    (hgs : ContinuousOn g₀ U) (hrs : ∀ n, ContDiffOn ℝ ∞ (r n) U)
    (hrs₀ : ContDiffOn ℝ ∞ r₀ U) (hss : ∀ n, ContDiffOn ℝ ∞ (s n) U)
    (hss₀ : ContDiffOn ℝ ∞ s₀ U) (hΓs : ∀ n, ContDiffOn ℝ ∞ (Γ n) U)
    (hΓs₀ : ContDiffOn ℝ ∞ Γ₀ U)
    (hpos : ∀ x ∈ K, ∀ w, w ≠ 0 → 0 < g₀ x w w)
    (haxis : ∀ x ∈ K, ∀ t : ℝ, g₀ x (0, t) = t • ContinuousLinearMap.snd ℝ P ℝ)
    (hker : ∀ x ∈ K, ∀ w, r₀ x w = 0 → w.1 = 0)
    (hparallel : ∀ x ∈ U, Γ₀ x (ContinuousLinearMap.snd ℝ P ℝ) = 0)
    (u : ℕ → P × ℝ → ℝ) (v : ℕ → P × ℝ → P × ℝ)
    (hus : ∀ n, ContDiffOn ℝ ∞ (u n) U) (hvs : ∀ n, ContinuousOn (v n) K)
    (hcenter : ∀ n, u n 0 = 0)
    (hdu : ∀ n x, x ∈ K → fderiv ℝ (u n) x = g n x (v n x))
    (henergy : ∀ n x, x ∈ K → g n x (v n x) (v n x) = 1 - c n ^ 2 * s n x)
    (hrow : ∀ n x, x ∈ K → r n x (v n x) = (-(c n) / 2) • fderiv ℝ (s n) x)
    (hhess : ∀ n x, x ∈ U → fderiv ℝ (fderiv ℝ (u n)) x =
      Γ n x (fderiv ℝ (u n) x) + c n • r n x) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
      MapCInfConvergenceOnCompacts (interior K) (fun n => u (σ n)) (fun z => t * z.2) := by
  let L := ContinuousLinearMap.snd ℝ P ℝ
  have hgK := tendstoUniformlyOn_of_cPConvergence (hg K hK hKU 0)
  have hrK := tendstoUniformlyOn_of_cPConvergence (hr K hK hKU 0)
  have hsK := tendstoUniformlyOn_of_cPConvergence (hs K hK hKU 0)
  have hds := MapCInfConvergenceOnCompacts.fderivOn hU hs hss hss₀
  have hdsK := tendstoUniformlyOn_of_cPConvergence (hds K hK hKU 0)
  have hfds := hss₀.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hE : TendstoUniformlyOn (fun n x => g n x (v n x) (v n x)) (fun _ => 1) atTop K := by
    apply uniform_of_moving_points hK continuousOn_const
    intro k hk x p hp hx
    have hz := (hsK.seq_tendstoUniformlyOn k hk).tendsto_comp
      ((hss₀.continuousOn.mono hKU) _ hp) hx
    have hce := (hc.comp hk).pow 2 |>.mul hz
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub hce
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero] at hh
    apply hh.congr'
    filter_upwards [hx.eventually self_mem_nhdsWithin] with n hn
    exact (henergy _ _ hn).symm
  have hR : TendstoUniformlyOn (fun n x => r n x (v n x)) (fun _ => 0) atTop K := by
    apply uniform_of_moving_points hK continuousOn_const
    intro k hk x p hp hx
    have hz := (hdsK.seq_tendstoUniformlyOn k hk).tendsto_comp
      ((hfds.continuousOn.mono hKU) _ hp) hx
    have hce := (((hc.comp hk).neg).div_const 2).smul hz
    simp only [neg_zero, zero_div, zero_smul] at hce
    apply hce.congr'
    filter_upwards [hx.eventually self_mem_nhdsWithin] with n hn
    exact (hrow _ _ hn).symm
  obtain ⟨σ, hσ, t, ht, hv⟩ := exists_uniform_signed_axis hK hconv.isPreconnected h₀
    (hgs.mono hKU) hpos (hrs₀.continuousOn.mono hKU)
    (fun x hx t => by rw [haxis x hx]; simp [pow_two]) hker hgK hrK hvs hE hR
  have hdf : TendstoUniformlyOn (fun n => fderiv ℝ (u (σ n))) (fun _ => t • L) atTop K := by
    apply uniform_of_moving_points hK continuousOn_const
    intro k hk x p hp hx
    have hxK := hx.eventually self_mem_nhdsWithin
    have h₁ := (hgK.seq_tendstoUniformlyOn _ (hσ.tendsto_atTop.comp hk)).tendsto_comp
      ((hgs.mono hKU) _ hp) hx
    have h₂ := (hv.seq_tendstoUniformlyOn k hk).tendsto_comp continuousWithinAt_const hx
    have hh := (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.continuousAt.tendsto.comp
      (h₁.prodMk_nhds h₂)
    change Tendsto (fun i => (g (σ (k i)) (x i)) (v (σ (k i)) (x i))) atTop
      (𝓝 (g₀ p (0, t))) at hh
    rw [haxis p hp] at hh
    exact hh.congr' (hxK.mono fun i hi => (hdu _ _ hi).symm)
  have hIK : interior K ⊆ U := interior_subset.trans hKU
  let A := fun z : ((ℝ × (CylinderConnection P × CylinderForm P)) × ((P × ℝ) →L[ℝ] ℝ)) =>
    z.1.2.1 z.2 + z.1.1 • z.1.2.2
  have hA : ContDiff ℝ ∞ A := (contDiff_fst.snd.fst.clm_apply contDiff_snd).add
    (contDiff_fst.fst.smul contDiff_fst.snd.snd)
  have hcoef₁ := mapCInfConvergence_prodMk hU hΓ hr hΓs hΓs₀ hrs hrs₀
  have hcoef := mapCInfConvergence_prodMk hU (parameter_constants hc hU) hcoef₁
    (fun _ => contDiffOn_const) contDiffOn_const (fun i => (hΓs i).prodMk (hrs i))
    (hΓs₀.prodMk hrs₀)
  apply Exists.intro σ
  refine ⟨hσ, t, ht, ?_⟩
  apply smooth_linear_limit_of_pinned_covectors hK.isBounded hconv h₀ (t • L)
    (fun n x hx => ((hus (σ n)).contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by simp))
    (fun n => hcenter _) hdf
  apply smooth_convergence_of_first_order_system isOpen_interior A hA
    (fun J hJ hJI j => (hcoef.comp_tendsto_atTop hσ.tendsto_atTop) J hJ (hJI.trans hIK) j)
  · exact fun n => (contDiffOn_const.prodMk ((hΓs (σ n)).prodMk (hrs (σ n)))).mono hIK
  · exact (contDiffOn_const.prodMk (hΓs₀.prodMk hrs₀)).mono hIK
  · exact fun n => ((hus (σ n)).fderiv_of_isOpen hU (by simp)).mono hIK
  · exact contDiffOn_const
  · exact fun J _ hJ => hdf.mono (hJ.trans interior_subset)
  · exact fun n x hx => hhess (σ n) x (hIK hx)
  · intro x hx
    simp [A, L, hparallel x (hIK hx)]

end BryantBlueprint.SphericalEnd
