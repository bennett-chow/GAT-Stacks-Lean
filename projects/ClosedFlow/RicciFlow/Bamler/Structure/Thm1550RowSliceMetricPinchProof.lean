/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowTransplantRegularityProof

/-! # Theorem 15.50 (iv): the slice maps are almost isometries near a compact set

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50, proof (TeX lines
5352–5383). For a compact `K` of a chart slice in `ℛ*` and `Q > 1`, eventually
`g∞ ≤ Q ψ_k^* g_k` and `ψ_k^* g_k ≤ Q g∞` on `K` (`thm1550RowSlice_eventually_pinch`). This is
the `C⁰` part of `slice_metric` (the argument of
`LimitRowSpacetimeMapsAlong'.exists_open_slice_lower`, two-sided): with `μ` the coercivity of the
limit coefficients on a chart ball and `|P_k - P∞| ≤ μ (Q - 1) / Q` on unit vectors,
`P∞ ≤ Q P_k` and `P_k ≤ Q P∞`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- Every point of a chart slice in `ℛ*` has an open neighbourhood on which, eventually,
`g∞ ≤ Q ψ_k^* g_k` and `ψ_k^* g_k ≤ Q g∞`. -/
private theorem thm1550RSP_exists_open_slice_pinch
    (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) (c : R.flow.RegularChart)
    {t₀ : ℝ} (ht₀ : t₀ ∈ c.times)
    (hstar : ∀ q' : c.Carrier,
      c.toSpaceTime (q', ⟨t₀, ht₀⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat)
    {Q : ℝ} (hQ : 1 < Q) (z : c.Carrier) :
    ∃ O : Set c.Carrier, IsOpen O ∧ z ∈ O ∧ ∀ᶠ k in atTop, ∀ y ∈ O,
      ∀ v : TangentSpace (𝓡 c.dim) y,
        (c.metric t₀).inner y v v ≤
          Q * ((Z (φ k)).S.base.metric ((Z (φ k)).T + t₀)).inner (thm1550SliceMap D k c ht₀ y)
            (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (thm1550SliceMap D k c ht₀) y v)
            (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (thm1550SliceMap D k c ht₀) y v) ∧
        ((Z (φ k)).S.base.metric ((Z (φ k)).T + t₀)).inner (thm1550SliceMap D k c ht₀ y)
            (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (thm1550SliceMap D k c ht₀) y v)
            (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (thm1550SliceMap D k c ht₀) y v) ≤
          Q * (c.metric t₀).inner y v v := by
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) z with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ z
  have hzs : z ∈ c'.source := mem_chart_source _ z
  obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 c'.open_target (c' z) (c'.map_source hzs)
  set Kb := Metric.closedBall (c' z) (ε / 2) with hKb
  have hKbc : IsCompact Kb := isCompact_closedBall _ _
  have hKbt : Kb ⊆ c'.target := (Metric.closedBall_subset_ball (by linarith)).trans hεt
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hmd : c'.MDifferentiable (𝓡 c.dim) (𝓡 c.dim) := mdifferentiable_of_mem_atlas hc'
  -- coercivity of the limit coefficients on `K_b`
  obtain ⟨μ, hμ, hcoer⟩ := exists_coercive_of_pos_on hKbc
    (B := pullbackMetricCoefficients (c.metric t₀) c'.symm)
    ((contDiffOn_pullback_metric_coefficients _ c'.open_target hcs).continuousOn.mono hKbt)
    (fun z' hz' v hv => pullbackMetricCoefficients_pos (c.metric t₀)
      (hmd.symm.mfderiv_injective (hKbt hz')) hv)
  -- `C⁰` convergence of the slice coefficients
  have hτ : 0 < μ * (Q - 1) / Q := by
    have : 0 < Q - 1 := by linarith
    positivity
  obtain ⟨k₀, hk₀⟩ := D.slice_metric c t₀ ht₀ c' hc' Kb hKbt hKbc (fun _ _ => hstar _) 0
    (μ * (Q - 1) / Q) hτ
  -- the chart image of `K_b` is a compact subset of `ℛ*`
  have hιc : Continuous fun y : c.Carrier => c.toSpaceTime (y, ⟨t₀, ht₀⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  set T := (fun z' => c.toSpaceTime (c'.symm z', ⟨t₀, ht₀⟩)) '' Kb with hT
  have hTc : IsCompact T :=
    hKbc.image_of_continuousOn (hιc.comp_continuousOn (c'.continuousOn_symm.mono hKbt))
  have hTs : T ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
    rintro _ ⟨z', -, rfl⟩
    exact hstar _
  refine ⟨c'.source ∩ c' ⁻¹' Metric.ball (c' z) (ε / 2),
    c'.continuousOn.isOpen_inter_preimage c'.open_source Metric.isOpen_ball,
    ⟨hzs, Metric.mem_ball_self (half_pos hε)⟩, ?_⟩
  filter_upwards [eventually_ge_atTop k₀, D.exhausts T hTc hTs] with k hk hkT
  intro y hy
  obtain ⟨z', hz', rfl⟩ : ∃ z' ∈ Kb, c'.symm z' = y :=
    ⟨c' y, Metric.ball_subset_closedBall hy.2, c'.left_inv hy.1⟩
  have hdom : c.toSpaceTime (c'.symm z', ⟨t₀, ht₀⟩) ∈ D.domain k := hkT ⟨z', hz', rfl⟩
  set g := (Z (φ k)).S.base.metric ((Z (φ k)).T + t₀) with hg
  set f : c.Carrier → (Z (φ k)).M := fun y' => D.map k (c.toSpaceTime (y', ⟨t₀, ht₀⟩))
    with hf
  have hWo : IsOpen {y' : c.Carrier | c.toSpaceTime (y', ⟨t₀, ht₀⟩) ∈ D.domain k} :=
    (D.domain_open k).preimage hιc
  have hfd : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z') :=
    ((D.slice_smooth c k t₀ ht₀).contMDiffAt (hWo.mem_nhds hdom)).mdifferentiableAt (by simp)
  have hsd : MDifferentiableAt (𝓡 c.dim) (𝓡 c.dim) c'.symm z' :=
    hmd.symm.mdifferentiableAt (by rw [c'.symm_source]; exact hKbt hz')
  -- the coordinate comparison on unit vectors, then on all vectors
  set Pr := pullbackMetricCoefficients g (f ∘ c'.symm) z' with hPr
  set Ps := pullbackMetricCoefficients (c.metric t₀) c'.symm z' with hPs
  have hQ0 : 0 < Q := by linarith
  have hunit : ∀ u : EuclideanSpace ℝ (Fin c.dim), ‖u‖ = 1 →
      0 ≤ (Q • Pr - Ps) u u ∧ 0 ≤ (Q • Ps - Pr) u u := by
    intro u hu
    have hu1 : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 :=
      mem_closedBall_zero_iff.2 hu.le
    have hb := hk₀ k hk 0 le_rfl (z', u, u) ⟨hz', hu1, hu1⟩
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hb
    change |Pr u u - Ps u u| ≤ μ * (Q - 1) / Q at hb
    have hc := hcoer z' hz' u hu
    have hb' := abs_le.1 hb
    have e1 : μ * (Q - 1) / Q * Q = μ * (Q - 1) := by field_simp
    simp only [sub_apply, smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  have hall : ∀ u, Ps u u ≤ Q * Pr u u ∧ Pr u u ≤ Q * Ps u u := by
    intro u
    have h1 := le_mul_norm_sq_of_sphere (fun u hu => (hunit u hu).1) u
    have h2 := le_mul_norm_sq_of_sphere (fun u hu => (hunit u hu).2) u
    simp only [zero_mul, sub_apply, smul_apply, smul_eq_mul] at h1 h2
    constructor <;> linarith
  -- transfer to tangent vectors through `c'⁻¹`
  intro v
  obtain ⟨u, rfl⟩ := (hmd.symm.mfderiv_bijective (x := z')
    (by rw [c'.symm_source]; exact hKbt hz')).2 v
  have hcomp : mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (f ∘ c'.symm) z' =
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z')).comp
        (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z') := mfderiv_comp z' hfd hsd
  have h1 : Ps u u = (c.metric t₀).inner (c'.symm z')
      (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z' u) (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z' u) :=
    rfl
  have h2 : Pr u u = g.inner (f (c'.symm z'))
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z') (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z' u))
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z') (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z' u)) := by
    change g.inner (f (c'.symm z')) (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (f ∘ c'.symm) z' u)
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (f ∘ c'.symm) z' u) = _
    rw [hcomp]
    rfl
  have h3 := hall u
  rw [h1, h2] at h3
  exact h3

/-- **The slice maps are eventually `Q`-pinched on a compact set** of a chart slice in `ℛ*`. -/
theorem thm1550RowSlice_eventually_pinch
    (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) (c : R.flow.RegularChart)
    {s : ℝ} (hs : s ∈ c.times)
    (hstar : ∀ q' : c.Carrier,
      c.toSpaceTime (q', ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat)
    {K : Set c.Carrier} (hK : IsCompact K) {Q : ℝ} (hQ : 1 < Q) :
    ∀ᶠ k in atTop, ∀ q ∈ K, ∀ v : TangentSpace (𝓡 c.dim) q,
      (c.metric s).inner q v v ≤
        Q * ((Z (φ k)).S.base.metric ((Z (φ k)).T + s)).inner (thm1550SliceMap D k c hs q)
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (thm1550SliceMap D k c hs) q v)
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (thm1550SliceMap D k c hs) q v) ∧
      ((Z (φ k)).S.base.metric ((Z (φ k)).T + s)).inner (thm1550SliceMap D k c hs q)
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (thm1550SliceMap D k c hs) q v)
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (thm1550SliceMap D k c hs) q v) ≤
        Q * (c.metric s).inner q v v := by
  obtain ⟨V, -, hKV, hev⟩ := exists_open_eventually_of_isCompact hK
    fun z _ => thm1550RSP_exists_open_slice_pinch D c hs hstar hQ z
  filter_upwards [hev] with k hk q hq v
  exact hk q (hKV hq) v

end RicciFlow.Bamler.Structure
