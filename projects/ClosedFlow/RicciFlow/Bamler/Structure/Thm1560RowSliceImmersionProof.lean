/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTransplantConvergenceChildren
import RicciFlow.Bamler.Structure.LimitRowStarDim
import RicciFlow.Bamler.Structure.Thm1560RicciFlatKernelProof
import RicciFlow.Bamler.Structure.Thm1560RicciEnergyFloorsProof
import RicciFlow.Bamler.Structure.LimitRowCylinderImageCaptureProof

/-! # Theorem 15.60: the row slices are uniformly immersions

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`,
TeX line 5453), proof, TeX lines 5470–5479; Bamler II, Theorem 9.21 (local form).
`limitRowLocalChartsSliceImmersion` proves the frozen child
`LimitRowLocalChartsSliceImmersionStatement E` (`Thm1560RowTransplantConvergenceChildren`).

*Proof.* Fix `(q, t) ∈ L × [lo, hi]`. The point `c(q, t)` lies in `W_α ⊆ ℛ* ⊆ ℛ` at a time
`t < 0`, so `t` is interior to the chart times (`mem_interior_times_of_regularPart`). In the chart
`c'` at `q`, a closed coordinate ball `K₀` about `(t, c' q)` lies in the chart region over `W_α`
and in a closed slab of chart times. The limit Gram matrices `G∞(σ, z)` of `g^∞_σ` in `c'` are
continuous on `K₀` and non-degenerate, so a `δ`-thickening of their compact image consists of
non-degenerate matrices. By `joint_metric` at order `0` the row Gram matrices of
`(ψ^α_k)^* g_k(T_k + σ)` are eventually uniformly `δ`-close on `K₀`, hence non-degenerate, so the
differential of the slice read in `c'` is injective; composing with the chart (and the smoothness
of the slices on `W_α`) the slice differential is injective on a neighbourhood of `(q, t)`.
Compactness of `L × [lo, hi]` makes this uniform, and `c.dim = dim E` at points of `ℛ*`
(`limitRowStarDim`) makes the injective differential bijective.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Analysis (coefficientGram)
open DifferentialGeometry.Geometry (pullbackMetricCoefficients pullbackMetricCoefficients_pos)
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Gram matrices -/

section Gram

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [DecidableEq ι]

/-- The Gram matrix of a positive definite bilinear form in a basis is non-degenerate. -/
theorem lrsi_det_gram_ne_zero (b : Module.Basis ι ℝ V) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ v : V, v ≠ 0 → 0 < B v v) :
    (Matrix.of fun i j => B (b i) (b j)).det ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hGw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set v : V := ∑ j, w j • b j with hv
  have hv0 : v ≠ 0 := by
    intro hz
    exact hw (funext fun j => Fintype.linearIndependent_iff.1 b.linearIndependent w hz j)
  have hrow : ∀ i, B (b i) v = (Matrix.of fun i j => B (b i) (b j)).mulVec w i := by
    intro i
    simp only [hv, map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h1 : B v = ∑ i, w i • B (b i) := by
    rw [hv, map_sum]
    simp only [map_smul]
  have hBv : B v v = 0 := by
    rw [h1, sum_apply]
    simp only [smul_apply, smul_eq_mul, hrow, hGw, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero]
  exact (hpos v hv0).ne' hBv

end Gram

/-! ## The slice differentials near a point -/

section Rows

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-- Every point `(q, t)` with `c(q, t) ∈ W_α` has an open neighbourhood in `c.Carrier × ℝ` on
which, eventually, the slice differentials at points of `W_α` are injective (`joint_metric` at
order `0` and the non-degeneracy of the limit Gram matrices). -/
theorem lrsi_exists_open_injective
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hR κ) (α : A.ι)
    (c : R.flow.RegularChart) {q : c.Carrier} {t : ℝ} (ht : t ∈ c.times)
    (hx : c.toSpaceTime (q, ⟨t, ht⟩) ∈ A.dom α) :
    ∃ O : Set (c.Carrier × ℝ), IsOpen O ∧ (q, t) ∈ O ∧ ∀ᶠ k in atTop, ∀ p ∈ O,
      ∀ hs : p.2 ∈ c.times, c.toSpaceTime (p.1, ⟨p.2, hs⟩) ∈ A.dom α →
        Function.Injective (mfderiv (𝓡 c.dim) 𝓘(ℝ, E)
          (fun y => A.map α k (c.toSpaceTime (y, ⟨p.2, hs⟩))) p.1) := by
  -- the chart time `t` is interior
  have hstar := A.dom_subset α hx
  obtain ⟨hsw, -⟩ := hstar
  have ht0 : t < 0 := hsw.2
  have hreg := limitRowStar_subset_regularPart hR hS hI hIn hcompat (A.dom_subset α hx)
  have hint : t ∈ interior c.times :=
    mem_interior_times_of_regularPart c ht q (by rw [hR]; exact Iic_mem_nhds ht0) hreg
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hint)
  have habt : Icc (t - ε / 2) (t + ε / 2) ⊆ c.times := fun σ hσ => interior_subset (hεs (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hσ.1, hσ.2]))
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) q
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ q
  have hqs : q ∈ c'.source := mem_chart_source _ q
  have hmd : c'.MDifferentiable (𝓡 c.dim) (𝓡 c.dim) := mdifferentiable_of_mem_atlas hc'
  -- a closed coordinate ball in the chart region over `W_α`
  set U : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) :=
    lrstChartRegion₀ c c' (A.dom α) ∩ Ioo (t - ε / 2) (t + ε / 2) ×ˢ univ
  have hUo : IsOpen U :=
    (isOpen_lrstChartRegion₀ c c' (A.dom_open α)).inter (isOpen_Ioo.prod isOpen_univ)
  have htU : (t, c' q) ∈ U := by
    refine ⟨⟨hint, c'.map_source hqs, fun h => ?_⟩, ⟨⟨by linarith, by linarith⟩, mem_univ _⟩⟩
    change c.toSpaceTime (c'.symm (c' q), ⟨t, h⟩) ∈ A.dom α
    rw [c'.left_inv hqs]
    exact hx
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo _ htU
  set K₀ := Metric.closedBall (t, c' q) (r / 2)
  have hK₀c : IsCompact K₀ := isCompact_closedBall _ _
  have hK₀U : K₀ ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hrU
  have hK₀R : K₀ ⊆ lrstChartRegion₀ c c' (A.dom α) := fun z hz => (hK₀U hz).1
  have hK₀T : K₀ ⊆ Icc (t - ε / 2) (t + ε / 2) ×ˢ c'.target := fun z hz =>
    ⟨Ioo_subset_Icc_self (hK₀U hz).2.1, (hK₀U hz).1.2.1⟩
  -- the limit Gram matrices: continuous and non-degenerate on `K₀`
  set bas := chartModelBasis (EuclideanSpace ℝ (Fin c.dim))
  set Ginf : ℝ × EuclideanSpace ℝ (Fin c.dim) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) →
        Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) → ℝ :=
    fun z i j => lrstChartMetricCoord c c' (z.1, z.2, bas i, bas j)
  set Gk : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) →
        Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) → ℝ :=
    fun k z i j => lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map α k)
      c c' (z.1, z.2, bas i, bas j)
  have hGc : ContinuousOn Ginf K₀ := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    exact (RicciFlow.Bamler.Structure.RegularChart.continuousOn_lrstChartMetricCoord c
      (by linarith : t - ε / 2 < t + ε / 2) habt q i j).mono hK₀T
  have hdc : Continuous fun J : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) → ℝ => (Matrix.of J).det :=
    Continuous.matrix_det (by exact continuous_id)
  have hUdo : IsOpen {J : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) → ℝ | (Matrix.of J).det ≠ 0} :=
    isOpen_ne.preimage hdc
  have hSU : Ginf '' K₀ ⊆ {J | (Matrix.of J).det ≠ 0} := by
    rintro _ ⟨z, hz, rfl⟩
    have hzt : z.2 ∈ c'.target := (hK₀R hz).2.1
    have hinj : Function.Injective (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z.2) :=
      hmd.symm.mfderiv_injective (by simpa using hzt)
    exact lrsi_det_gram_ne_zero bas (pullbackMetricCoefficients (c.metric z.1) c'.symm z.2)
      fun v hv => pullbackMetricCoefficients_pos (c.metric z.1) hinj hv
  obtain ⟨δ, hδ, hδU⟩ :=
    (hK₀c.image_of_continuousOn hGc).exists_cthickening_subset_open hUdo hSU
  -- uniform convergence of the row Gram matrices on `K₀`
  have hconv : ∀ i j, ∀ᶠ k in atTop, ∀ z ∈ K₀, |Gk k z i j - Ginf z i j| ≤ δ := by
    intro i j
    have hKc : IsCompact ((fun z : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        (z.1, z.2, bas i, bas j)) '' K₀) :=
      hK₀c.image (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    have hKs : (fun z : ℝ × EuclideanSpace ℝ (Fin c.dim) => (z.1, z.2, bas i, bas j)) '' K₀ ⊆
        lrstChartRegion c c' (A.dom α) := by
      rintro _ ⟨z, hz, rfl⟩
      exact hK₀R hz
    obtain ⟨k₀, hk₀⟩ := A.joint_metric α c c' hc' _ hKc hKs 0 δ hδ
    refine eventually_atTop.2 ⟨k₀, fun k hk z hz => ?_⟩
    have h := hk₀ k hk 0 le_rfl _ ⟨z, hz, rfl⟩
    simp only [CheegerGromovCompactness.mapDerivNorm, norm_iteratedFDeriv_zero,
      Real.norm_eq_abs] at h
    exact h
  have hall : ∀ᶠ k in atTop, ∀ i j, ∀ z ∈ K₀, |Gk k z i j - Ginf z i j| ≤ δ :=
    eventually_all.2 fun i => eventually_all.2 fun j => hconv i j
  -- the neighbourhood
  refine ⟨(c'.source ×ˢ univ) ∩
      (fun p : c.Carrier × ℝ => (p.2, c' p.1)) ⁻¹' Metric.ball (t, c' q) (r / 2), ?_,
      ⟨⟨hqs, mem_univ _⟩, Metric.mem_ball_self (half_pos hr)⟩, ?_⟩
  · exact ContinuousOn.isOpen_inter_preimage
      (continuousOn_snd.prodMk (c'.continuousOn.comp continuousOn_fst fun p hp => hp.1))
      (c'.open_source.prod isOpen_univ) Metric.isOpen_ball
  filter_upwards [hall, A.eventually_slice_smooth α] with k hk hsm
  rintro ⟨y, s⟩ ⟨⟨hys, -⟩, hyb⟩ hs hyd
  have hzK : ((s, c' y) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ K₀ :=
    Metric.ball_subset_closedBall hyb
  have hdist : dist (Gk k (s, c' y)) (Ginf (s, c' y)) ≤ δ :=
    (dist_pi_le_iff hδ.le).2 fun i => (dist_pi_le_iff hδ.le).2 fun j => by
      rw [Real.dist_eq]
      exact hk i j _ hzK
  have hdet : (Matrix.of (Gk k (s, c' y))).det ≠ 0 :=
    hδU (Metric.mem_cthickening_of_dist_le _ _ δ _ ⟨(s, c' y), hzK, rfl⟩ hdist)
  set f : c.Carrier → (Z (φ (κ k))).M := fun y' => A.map α k (c.toSpaceTime (y', ⟨s, hs⟩))
  have hGeq : Gk k (s, c' y) = coefficientGram (pullbackMetricCoefficients
      ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s)) (f ∘ c'.symm)) (c' y) := by
    funext i j
    exact dite_eq_left hs
  rw [hGeq] at hdet
  have hinj := injective_mfderiv_of_det_ne_zero _ (f ∘ c'.symm) (c' y) hdet
  -- back through the chart
  have hys' : c'.symm (c' y) = y := c'.left_inv hys
  have hWo : IsOpen {y' : c.Carrier | c.toSpaceTime (y', ⟨s, hs⟩) ∈ A.dom α} :=
    (A.dom_open α).preimage
      (c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const))
  have hfd : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E) f y :=
    ((hsm c s hs).contMDiffAt (hWo.mem_nhds hyd)).mdifferentiableAt (by simp)
  have hsrc : c' y ∈ c'.symm.source := by
    rw [c'.symm_source]
    exact c'.map_source hys
  have hsd : MDifferentiableAt (𝓡 c.dim) (𝓡 c.dim) c'.symm (c' y) :=
    hmd.symm.mdifferentiableAt hsrc
  have hcomp : mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (f ∘ c'.symm) (c' y) =
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm (c' y))).comp
        (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm (c' y)) :=
    mfderiv_comp (c' y) (by rw [hys']; exact hfd) hsd
  rw [hys'] at hcomp
  change Function.Injective (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f y)
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨u, rfl⟩ := (hmd.symm.mfderiv_bijective (x := c' y) hsrc).2 v
  have hu : u = 0 := (injective_iff_map_eq_zero _).1 hinj u (by rw [hcomp]; exact hv)
  rw [hu, map_zero]
  rfl

end Rows

/-! ## The child -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`LimitRowLocalChartsSliceImmersionStatement`** (see the module docstring): on a compact
`L` of a chart and a compact window `[lo, hi]` of chart times with `c(L × [lo, hi]) ⊆ W_α`, the
row slices eventually have bijective differential on `L`, uniformly in `t ∈ [lo, hi]`. -/
theorem limitRowLocalChartsSliceImmersion :
    LimitRowLocalChartsSliceImmersionStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ _ A α c L lo hi hL hsub hdom
  obtain ⟨V, -, hKV, hev⟩ := exists_open_eventually_of_isCompact (hL.prod isCompact_Icc)
    (P := fun k p => ∀ hs : p.2 ∈ c.times, c.toSpaceTime (p.1, ⟨p.2, hs⟩) ∈ A.dom α →
      Function.Injective (mfderiv (𝓡 c.dim) 𝓘(ℝ, E)
        (fun y => A.map α k (c.toSpaceTime (y, ⟨p.2, hs⟩))) p.1))
    fun p hp => lrsi_exists_open_injective hS A α c (hsub hp.2)
      (hdom p.2 hp.2 (hsub hp.2) p.1 hp.1)
  filter_upwards [hev] with k hk t ht hts q hq
  have hx := hdom t ht hts q hq
  have hinj : Function.Injective (mfderiv (𝓡 c.dim) 𝓘(ℝ, E)
      (fun y => A.map α k (c.toSpaceTime (y, ⟨t, hts⟩))) q) :=
    hk (q, t) (hKV ⟨hq, ht⟩) hts hx
  have hd : c.dim = Module.finrank ℝ E :=
    limitRowStarDim Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat c (q, ⟨t, hts⟩)
      (A.dom_subset α hx)
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 c.dim) q) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (A.map α k (c.toSpaceTime (q, ⟨t, hts⟩)))) := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)) = Module.finrank ℝ E
    rw [finrank_euclideanSpace_fin, hd]
  refine ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun y => A.map α k (c.toSpaceTime (y, ⟨t, hts⟩))) q :
      TangentSpace (𝓡 c.dim) q →L[ℝ] TangentSpace 𝓘(ℝ, E)
        (A.map α k (c.toSpaceTime (q, ⟨t, hts⟩)))) :
      TangentSpace (𝓡 c.dim) q →ₗ[ℝ] TangentSpace 𝓘(ℝ, E)
        (A.map α k (c.toSpaceTime (q, ⟨t, hts⟩))))) hdim).1 hinj

end RicciFlow.Bamler.Structure
