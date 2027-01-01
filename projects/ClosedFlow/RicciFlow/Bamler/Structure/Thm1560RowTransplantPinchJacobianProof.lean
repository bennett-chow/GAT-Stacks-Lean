/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTransplantPinchChildren
import RicciFlow.Bamler.Structure.RiemannianTransplantChangeOfVariablesChildren
import RicciFlow.Bamler.Structure.LimitRowSpacetimeMassLocal
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCoordinateBound
import RicciFlow.Analysis.Manifold.ParamDensityTransfer

/-! # Theorem 15.60, the pinch of the row slices: (P2), the Jacobians tend to `1`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
proof, TeX lines 5470–5479.

`thm1560RowTransplantPinchJacobian : Thm1560RowTransplantPinchJacobianStatement E`, proved.

*Proof.* In an atlas chart `c'` of the regular chart `c`, at `q = c'⁻¹ z`, the Jacobian
`J(q) = √(det Gram(Ψ^* g_k) / det Gram(g_s))` is computed in the basis `dc'⁻¹(bᵢ)`
(`riemannianTransplant_gramDet_ratio`), i.e. it is `√det G_k(t, z) / √det H(z)` with `G_k` the
coordinate expression of the pulled back metric (`lrstRowMetricCoord`) and `H` that of `g_s`
(`sliceMetricCoord`). By `Ric = 0` on `ℛ_{(a,0)}` (`hflat`) the chart metric at `q` is constant
on the window (`pinchJac_inner_eq_of_ricciFlat`), so `H(z)` is the limit coefficient
`lrstChartMetricCoord` at every window time, and `joint_metric` at order `0` makes `G_k` uniformly
close to it on `window × Kz × {basis}`. `√det H ≥ m > 0` on the compact `Kz`, so
`|J - 1| = |√det G_k - √det H| / √det H ≤ ε` (`exists_sqrtDet_close`). Finitely many chart balls
cover `L`, resp. `supp v` (`pinchJac_cover`).

Δ = 1 route: no level-2 premise, no fixed-time nullity, nothing downstream of Prop 16.1.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Generic lemmas -/

/-- The differential of the inverse of an atlas chart is injective. -/
theorem pinchJac_mfderiv_chart_symm_injective {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ c.target) : Function.Injective (mfderiv (𝓡 d) (𝓡 d) c.symm z) := by
  have hm := IsManifold.subset_maximalAtlas (I := 𝓡 d) (n := ∞) hc
  have hs : MDifferentiableAt (𝓡 d) (𝓡 d) c.symm z :=
    (contMDiffAt_symm_of_mem_maximalAtlas hm hz).mdifferentiableAt (by simp)
  have hc' : MDifferentiableAt (𝓡 d) (𝓡 d) c (c.symm z) :=
    (contMDiffAt_of_mem_maximalAtlas hm (c.map_target hz)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp z hc' hs
  have hid : mfderiv (𝓡 d) (𝓡 d) (c ∘ c.symm) z = mfderiv (𝓡 d) (𝓡 d) id z :=
    Filter.EventuallyEq.mfderiv_eq ((c.eventually_right_inverse hz).mono fun y hy => hy)
  have key : ∀ u, mfderiv (𝓡 d) (𝓡 d) c (c.symm z) (mfderiv (𝓡 d) (𝓡 d) c.symm z u) = u := by
    intro u
    have h := congrArg (fun T => T u) hcomp
    rw [hid, mfderiv_id] at h
    exact h.symm
  intro v w hvw
  rw [← key v, ← key w, hvw]

/-- **`Ric = 0` makes the chart metric constant at a point** (`∂_t g = -2 Ric = 0`): if the
chart points over `q` at the times of `[lo, hi] ⊆ interior c.times` lie in `ℛ_{(a,0)}`, the
metrics at `q` agree at any two of these times. -/
theorem pinchJac_inner_eq_of_ricciFlat {I : Set ℝ} {F : MetricFlow.{u} I} {a : ℝ}
    (hRic : Thm1560RicciFlatOn F (thm1550Reg F a)) (c : F.RegularChart) (q : c.Carrier)
    {lo hi : ℝ} (hint : Icc lo hi ⊆ interior c.times)
    (hreg : ∀ t ∈ Icc lo hi, ∀ h : t ∈ c.times, c.toSpaceTime (q, ⟨t, h⟩) ∈ thm1550Reg F a)
    {t s : ℝ} (ht : t ∈ Icc lo hi) (hs : s ∈ Icc lo hi) :
    (c.metric t).inner q = (c.metric s).inner q := by
  have key : ∀ r ∈ Icc lo hi, (c.metric r).inner q = (c.metric lo).inner q := by
    intro r hr
    ext v w
    have hd : ∀ x ∈ Icc lo hi, HasDerivAt (fun r => (c.metric r).inner q v w) 0 x := by
      intro x hx
      have hx' : x ∈ c.times := interior_subset (hint hx)
      have h := (c.isRicciFlowOn.equation x hx' q v w).hasDerivAt
        (mem_interior_iff_mem_nhds.mp (hint hx))
      have hR := hRic c x hx' q (hreg x hx hx')
      rw [← DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor, hR] at h
      refine h.congr_deriv ?_
      change -2 * (0 : ℝ) = 0
      ring
    exact constant_of_has_deriv_right_zero
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (Ico_subset_Icc_self hx)).hasDerivWithinAt) r hr
  rw [key t ht, key s hs]

/-! ## The local estimate in one atlas chart -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-- **The Jacobians tend to `1` on a compact set of an atlas chart**, uniformly in the times of
`[lo, hi]`, when the chart metric at the points is constant on `[lo, hi]`. -/
theorem pinchJac_chart (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hR κ)
    (α : A.ι) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {Kz : Set (EuclideanSpace ℝ (Fin c.dim))} (hK : IsCompact Kz) (hKt : Kz ⊆ c'.target)
    {lo hi s : ℝ} (hint : Icc lo hi ⊆ interior c.times)
    (hdom : ∀ t ∈ Icc lo hi, ∀ h : t ∈ c.times, ∀ z ∈ Kz,
      c.toSpaceTime (c'.symm z, ⟨t, h⟩) ∈ A.dom α)
    (hconst : ∀ t ∈ Icc lo hi, ∀ z ∈ Kz,
      (c.metric t).inner (c'.symm z) = (c.metric s).inner (c'.symm z))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ Icc lo hi, ∀ z ∈ Kz,
      |riemannianTransplantJacobian (c.metric s)
          ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t))
          (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t) (c'.symm z) - 1| ≤ ε := by
  classical
  rcases Kz.eq_empty_or_nonempty with hKe | hne
  · exact Eventually.of_forall fun k t _ z hz => absurd (hKe ▸ hz) (notMem_empty z)
  set b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin c.dim)) with hb
  set H : EuclideanSpace ℝ (Fin c.dim) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) → ℝ :=
    fun z i j => sliceMetricCoord (c.metric s) c' (z, b i, b j) with hH
  have hHc : ContinuousOn H Kz := by
    have h0 := (sliceMetricCoord_contDiffOn (c.metric s) hc').continuousOn
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    exact h0.comp (continuous_id.prodMk continuous_const).continuousOn
      fun z hz => ⟨hKt hz, mem_univ _⟩
  have hHpos : ∀ z ∈ Kz, 0 < (Matrix.of (H z)).det := by
    intro z hz
    have hinj := pinchJac_mfderiv_chart_symm_injective hc' (hKt hz)
    have hli : LinearIndependent ℝ
        (fun i => mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z (b i)) := by
      change LinearIndependent ℝ ((mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z).toLinearMap ∘ b)
      exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hinj)
    exact (RicciFlow.Analysis.Manifold.ParamDensityTransfer.gram_posDef
      ((c.metric s).inner (c'.symm z)) ((c.metric s).symm (c'.symm z))
      ((c.metric s).pos (c'.symm z)) hli).det_pos
  have hdetc : ContinuousOn (fun z => Real.sqrt (Matrix.of (H z)).det) Kz :=
    Real.continuous_sqrt.comp_continuousOn
      ((Continuous.matrix_det (by exact continuous_id)).comp_continuousOn hHc)
  obtain ⟨z₁, hz₁, hmin⟩ := hK.exists_isMinOn hne hdetc
  set m := Real.sqrt (Matrix.of (H z₁)).det with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (hHpos z₁ hz₁)
  obtain ⟨ρ, hρ, hρc⟩ := exists_sqrtDet_close (hK.image_of_continuousOn hHc)
    (δ := ε * m) (by positivity)
  set K4 : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)) := Icc lo hi ×ˢ (Kz ×ˢ (range b ×ˢ range b)) with hK4
  have hK4c : IsCompact K4 := isCompact_Icc.prod
    (hK.prod ((finite_range b).isCompact.prod (finite_range b).isCompact))
  have hK4sub : K4 ⊆ lrstChartRegion c c' (A.dom α) := fun q hq =>
    ⟨hint hq.1, hKt hq.2.1, fun h => hdom q.1 hq.1 h q.2.1 hq.2.1⟩
  obtain ⟨k0, hk0⟩ := A.joint_metric α c c' hc' K4 hK4c hK4sub 0 ρ hρ
  filter_upwards [A.eventually_slice_smooth α, eventually_ge_atTop k0] with k hsm hk t ht z hz
  have hct : t ∈ c.times := interior_subset (hint ht)
  have hzt : z ∈ c'.target := hKt hz
  set g := (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t) with hg
  set Ψ := thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t with hΨdef
  have hΨ : Ψ = fun y => A.map α k (c.toSpaceTime (y, ⟨t, hct⟩)) :=
    funext (thm1560RowSliceMap_of_mem (Z (φ (κ k))) (A.map α k) c hct)
  have hopen : IsOpen {y : c.Carrier | c.toSpaceTime (y, ⟨t, hct⟩) ∈ A.dom α} :=
    (A.dom_open α).preimage
      (c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const))
  have hΨd : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E) Ψ (c'.symm z) := by
    rw [hΨ]
    exact ((hsm c t hct).contMDiffAt (hopen.mem_nhds (hdom t ht hct z hz))).mdifferentiableAt
      (by simp)
  have hmax := IsManifold.subset_maximalAtlas (I := 𝓡 c.dim) (n := ∞) hc'
  have hsd : MDifferentiableAt (𝓡 c.dim) (𝓡 c.dim) c'.symm z :=
    (contMDiffAt_symm_of_mem_maximalAtlas hmax hzt).mdifferentiableAt (by simp)
  have hinj := pinchJac_mfderiv_chart_symm_injective hc' hzt
  set A' : EuclideanSpace ℝ (Fin c.dim) →ₗ[ℝ] EuclideanSpace ℝ (Fin c.dim) :=
    (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z).toLinearMap with hA'
  have hinj' : Function.Injective A' := hinj
  have hbij : Function.Bijective A' := ⟨hinj', LinearMap.injective_iff_surjective.1 hinj'⟩
  set bc := b.map (LinearEquiv.ofBijective A' hbij) with hbc
  obtain ⟨B, hB⟩ : ∃ B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin c.dim)), ∀ v w,
      B v w = g.inner (Ψ (c'.symm z)) (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) Ψ (c'.symm z) v)
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) Ψ (c'.symm z) w) :=
    ⟨((g.inner (Ψ (c'.symm z))).bilinearComp (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) Ψ (c'.symm z))
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) Ψ (c'.symm z))).toBilinForm, fun v w => rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ Cf : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin c.dim)), ∀ v w,
      Cf v w = (c.metric s).inner (c'.symm z) v w :=
    ⟨((c.metric s).inner (c'.symm z)).toBilinForm, fun v w => rfl⟩
  have hJ : riemannianTransplantJacobian (c.metric s) g Ψ (c'.symm z) =
      Real.sqrt ((Matrix.of fun i j => B (b i) (b j)).det /
        (Matrix.of fun i j => Cf (b i) (b j)).det) := by
    simp only [hB, hCf]
    rfl
  have hread : lrstSliceRead (A.map α k) c c' t hct = Ψ ∘ c'.symm := by
    rw [hΨ]
    rfl
  have hcomp : mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (Ψ ∘ c'.symm) z =
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) Ψ (c'.symm z)).comp
        (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z) := mfderiv_comp z hΨd hsd
  have hG : (Matrix.of fun i j => B (bc i) (bc j)) = Matrix.of fun i j =>
      lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map α k) c c'
        (t, z, b i, b j) := by
    ext i j
    simp only [Matrix.of_apply, lrstRowMetricCoord, hct, ↓reduceDIte]
    rw [hread, hcomp, hB]
    rfl
  have hCH : (Matrix.of fun i j => Cf (bc i) (bc j)) = Matrix.of (H z) := by
    ext i j
    simp only [Matrix.of_apply, hCf]
    rfl
  have hchart : ∀ i j, lrstChartMetricCoord c c' (t, z, b i, b j) = H z i j := by
    intro i j
    simp only [lrstChartMetricCoord]
    rw [hconst t ht z hz]
    rfl
  have hclose : ∀ i j, |lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T
      (A.map α k) c c' (t, z, b i, b j) - H z i j| ≤ ρ := by
    intro i j
    have h1 := hk0 k hk 0 le_rfl (t, z, b i, b j)
      ⟨ht, hz, mem_range_self i, mem_range_self j⟩
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    rwa [hchart i j] at h1
  have hGH := hρc (H z) ⟨z, hz, rfl⟩ _ hclose
  have hP : 0 < Real.sqrt (Matrix.of (H z)).det := Real.sqrt_pos.2 (hHpos z hz)
  have hmz : m ≤ Real.sqrt (Matrix.of (H z)).det := hmin hz
  rw [hJ, ← riemannianTransplant_gramDet_ratio B Cf b bc, hG, hCH,
    Real.sqrt_div' _ (hHpos z hz).le, div_sub_one hP.ne', abs_div, abs_of_pos hP,
    div_le_iff₀ hP]
  calc _ ≤ ε * m := hGH
    _ ≤ ε * Real.sqrt (Matrix.of (H z)).det := mul_le_mul_of_nonneg_left hmz hε.le

/-- The local estimate on the points of a compact `L` in a closed coordinate ball of `c'`. -/
theorem pinchJac_ball (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hR κ)
    (α : A.ι) (c : R.flow.RegularChart) {L : Set c.Carrier} (hL : IsCompact L)
    {lo hi s : ℝ} (hint : Icc lo hi ⊆ interior c.times)
    (hdom : ∀ t ∈ Icc lo hi, ∀ h : t ∈ c.times, ∀ q ∈ L, c.toSpaceTime (q, ⟨t, h⟩) ∈ A.dom α)
    (hconst : ∀ t ∈ Icc lo hi, ∀ q ∈ L, (c.metric t).inner q = (c.metric s).inner q)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {z₀ : EuclideanSpace ℝ (Fin c.dim)} {r : ℝ} (hrt : Metric.closedBall z₀ r ⊆ c'.target)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ Icc lo hi, ∀ q ∈ L, q ∈ c'.source → c' q ∈ Metric.closedBall z₀ r →
      |riemannianTransplantJacobian (c.metric s)
          ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t))
          (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t) q - 1| ≤ ε := by
  have hcb : IsCompact (c'.symm '' Metric.closedBall z₀ r) :=
    (isCompact_closedBall z₀ r).image_of_continuousOn (c'.continuousOn_symm.mono hrt)
  have hsrc : L ∩ c'.symm '' Metric.closedBall z₀ r ⊆ c'.source := by
    rintro _ ⟨_, z, hz, rfl⟩
    exact c'.map_target (hrt hz)
  set Kz := c' '' (L ∩ c'.symm '' Metric.closedBall z₀ r) with hKz
  have hKc : IsCompact Kz :=
    (hL.inter_right hcb.isClosed).image_of_continuousOn (c'.continuousOn.mono hsrc)
  have hKt : Kz ⊆ c'.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact c'.map_source (hsrc hy)
  have hKL : ∀ z ∈ Kz, c'.symm z ∈ L := by
    rintro _ ⟨y, hy, rfl⟩
    rw [c'.left_inv (hsrc hy)]
    exact hy.1
  have h := pinchJac_chart A α c c' hc' hKc hKt hint
    (fun t ht h z hz => hdom t ht h _ (hKL z hz)) (fun t ht z hz => hconst t ht _ (hKL z hz))
    ε hε
  filter_upwards [h] with k hk t ht q hq hqs hqb
  have hz : c' q ∈ Kz := ⟨q, ⟨hq, c' q, hqb, c'.left_inv hqs⟩, rfl⟩
  have := hk t ht (c' q) hz
  rwa [c'.left_inv hqs] at this

/-- **The Jacobians tend to `1` on a compact `L`**, uniformly in the times of `[lo, hi]`: finitely
many chart balls cover `L` (`pinchJac_ball`). -/
theorem pinchJac_cover (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hR κ)
    (α : A.ι) (c : R.flow.RegularChart) {L : Set c.Carrier} (hL : IsCompact L)
    {lo hi s : ℝ} (hint : Icc lo hi ⊆ interior c.times)
    (hdom : ∀ t ∈ Icc lo hi, ∀ h : t ∈ c.times, ∀ q ∈ L, c.toSpaceTime (q, ⟨t, h⟩) ∈ A.dom α)
    (hconst : ∀ t ∈ Icc lo hi, ∀ q ∈ L, (c.metric t).inner q = (c.metric s).inner q)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ Icc lo hi, ∀ q ∈ L,
      |riemannianTransplantJacobian (c.metric s)
          ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t))
          (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t) q - 1| ≤ ε := by
  have hr : ∀ q₀ : c.Carrier, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀ q₀) r ⊆
        (chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀).target := fun q₀ =>
    Metric.nhds_basis_closedBall.mem_iff.mp
      ((chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀).open_target.mem_nhds
        (mem_chart_target _ q₀))
  choose r hr0 hrt using hr
  have hU : ∀ q₀ ∈ L, (chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀).source ∩
      (chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀) ⁻¹'
        Metric.ball (chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀ q₀) (r q₀) ∈ 𝓝 q₀ :=
    fun q₀ _ => ((chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀).isOpen_inter_preimage
      Metric.isOpen_ball).mem_nhds ⟨mem_chart_source _ q₀, Metric.mem_ball_self (hr0 q₀)⟩
  obtain ⟨T, -, hcov⟩ := hL.elim_nhds_subcover _ hU
  have hev : ∀ q₀ ∈ T, ∀ᶠ k in atTop, ∀ t ∈ Icc lo hi, ∀ q ∈ L,
      q ∈ (chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀).source →
      chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀ q ∈
        Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀ q₀) (r q₀) →
      |riemannianTransplantJacobian (c.metric s)
          ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t))
          (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t) q - 1| ≤ ε := fun q₀ _ =>
    pinchJac_ball A α c hL hint hdom hconst _ (chart_mem_atlas _ q₀) (hrt q₀) ε hε
  filter_upwards [(eventually_all_finset T).2 hev] with k hk t ht q hq
  obtain ⟨q₀, hq₀, hqU⟩ := mem_iUnion₂.1 (hcov hq)
  exact hk q₀ hq₀ t ht q hq hqU.1 (Metric.ball_subset_closedBall hqU.2)

/-- **One side of (P2)**: the Jacobians against `g_s` tend to `1` on a compact `L`, uniformly in
the times of `[lo, hi] ∋ s`, using `Ric = 0` on `ℛ_{(a,0)}` (`hflat`). -/
theorem pinchJac_side (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hR κ)
    (hflat : Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a))
    (α : A.ι) (c : R.flow.RegularChart) {L : Set c.Carrier} (hL : IsCompact L)
    {lo hi s : ℝ} (hint : Icc lo hi ⊆ interior c.times)
    (hdom : ∀ t ∈ Icc lo hi, ∀ h : t ∈ c.times, ∀ q ∈ L, c.toSpaceTime (q, ⟨t, h⟩) ∈ A.dom α)
    (hs : s ∈ Icc lo hi) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ Icc lo hi, ∀ q ∈ L,
      |riemannianTransplantJacobian (c.metric s)
          ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t))
          (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t) q - 1| ≤ ε := by
  refine pinchJac_cover A α c hL hint hdom (fun t ht q hq => ?_) ε hε
  refine pinchJac_inner_eq_of_ricciFlat hflat c q hint (fun t' ht' h => ?_) ht hs
  obtain ⟨hsw, -⟩ := A.dom_subset α (hdom t' ht' h q hq)
  exact ⟨⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint ht')),
    ⟨(q, ⟨t', h⟩), rfl⟩⟩, hsw.1, hsw.2⟩

/-! ## (P2) -/

omit [NeZero (Module.finrank ℝ E)] in
/-- **(P2), proved: the Jacobians of the row slices tend to `1` uniformly in the window.** -/
theorem thm1560RowTransplantPinchJacobian :
    Thm1560RowTransplantPinchJacobianStatement.{u} E := by
  intro _ Y Z _ _ φ R C hZ a M _ _ hI hIn hcompat κ _ A hflat α β c₁ c₀ s₁ s₀ _
    v _ hvc L δ hL _ htimes hWα hWβ ε hε
  have hint₁ : Icc (s₀ - δ + (s₁ - s₀)) (s₀ + δ + (s₁ - s₀)) ⊆ interior c₁.times := by
    intro t ht
    obtain ⟨σ, rfl⟩ : ∃ σ, t = σ + (s₁ - s₀) := ⟨t - (s₁ - s₀), by ring⟩
    exact (htimes σ ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
  have hdom₁ : ∀ t ∈ Icc (s₀ - δ + (s₁ - s₀)) (s₀ + δ + (s₁ - s₀)), ∀ h : t ∈ c₁.times,
      ∀ q ∈ L, c₁.toSpaceTime (q, ⟨t, h⟩) ∈ A.dom α := by
    intro t ht h q hq
    obtain ⟨σ, rfl⟩ : ∃ σ, t = σ + (s₁ - s₀) := ⟨t - (s₁ - s₀), by ring⟩
    exact hWα σ ⟨by linarith [ht.1], by linarith [ht.2]⟩ h q hq
  have h₁ := pinchJac_side A hflat α c₁ hL hint₁ hdom₁
    (⟨by linarith, by linarith⟩ : s₁ ∈ Icc (s₀ - δ + (s₁ - s₀)) (s₀ + δ + (s₁ - s₀))) ε hε
  have h₀ := pinchJac_side A hflat β c₀ hvc.isCompact (fun σ hσ => (htimes σ hσ).1) hWβ
    (⟨by linarith, by linarith⟩ : s₀ ∈ Icc (s₀ - δ) (s₀ + δ)) ε hε
  filter_upwards [h₁, h₀] with k hk₁ hk₀ σ hσ
  refine ⟨fun q hq => ?_, fun p hp => hk₀ σ hσ p hp⟩
  have := hk₁ (σ + (s₁ - s₀)) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ q hq
  simpa only [add_assoc] using this

end RicciFlow.Bamler.Structure
