/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.FiniteComposition
import DifferentialGeometry.Analysis.Calculus.MapConvergence.EventualCongruence
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Locality
import RicciFlow.Analysis.Manifold.ParamLocalInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! # Maps converging to a local diffeomorphism through local reads

Generic pieces of the preimage-limit step of Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, lines 5800–5838 (the points `(x'_i, t'_i) → x'_∞` within `𝒞`, l.5815),
with Bamler II, Theorem 9.31: maps `Θ_j : N → Y` into a set `Y` (in the application, the
space-time of a metric flow) converge to `ι : N → Y` if, near each point, both are read through
one map `e : ℝⁿ → Y` (in the application, a regular chart at a fixed time) as `ι = e ∘ θ`,
`Θ_j = e ∘ θ_j`, with `θ` smooth of invertible differential at the point and `θ_j → θ` in `C^∞`
in every chart (`LocalReadConvergence`).

* `eventually_mem_image_of_mapCPConvergenceOn` (proved): if `Φ_j → G` in `C¹` near `z₀` and
  `DG(z₀)` is invertible, then `G(z₀) ∈ Φ_j(B)` eventually for every neighbourhood `B` of `z₀`
  (the quantitative inverse function theorem, `ApproximatesLinearOn`).
* `LocalReadConvergence.eventually_exists_eq` (proved): the same, read through `e`:
  `ι x ∈ Θ_j(B)` eventually.
* `localReadReparam` (proved; the statement `LocalReadReparamStatement`): if moreover `ι` is
  injective, the maps `h_j = ι⁻¹ ∘ Θ_j` are near-identity reparametrizations of `N` with `C^∞`
  convergence to `id` in every chart. Near each point `θ` has a smooth local inverse `T` (the
  inverse function theorem, `LocalReadConvergence.exists_local_inverse`) and `h_j = T ∘ θ_j`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology NNReal

namespace RicciFlow.Analysis.Manifold

/-! ## Surjectivity of `C¹`-close maps -/

/-- **`C¹`-close maps hit the value of a local diffeomorphism.** If `Φ_j → G` in `C¹` on the
compact subsets of an open `U ∋ z₀`, with `Φ_j` eventually `C¹` on `U`, `G` of class `C¹` on `U`
and `DG(z₀)` a linear equivalence, then for every neighbourhood `B` of `z₀`, eventually
`G z₀ = Φ_j b` for some `b ∈ B`. -/
theorem eventually_mem_image_of_mapCPConvergenceOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : ℕ → E → F} {G : E → F} {U : Set E} (hU : IsOpen U) {z₀ : E} (hz₀ : z₀ ∈ U)
    (hG : ContDiffOn ℝ 1 G U) (A : E ≃L[ℝ] F) (hA : fderiv ℝ G z₀ = A)
    (hΦ : ∀ᶠ j in atTop, ContDiffOn ℝ 1 (Φ j) U)
    (hconv : ∀ K ⊆ U, IsCompact K → MapCPConvergenceOn K 1 Φ G) :
    ∀ B ∈ 𝓝 z₀, ∀ᶠ j in atTop, ∃ b ∈ B, Φ j b = G z₀ := by
  intro B hB
  rcases subsingleton_or_nontrivial F with hF | hF
  · exact Eventually.of_forall fun j => ⟨z₀, mem_of_mem_nhds hB, Subsingleton.elim _ _⟩
  set S : F →L[ℝ] E := (A.symm : F →L[ℝ] E) with hSdef
  have hSpos : 0 < ‖S‖₊ := by
    rw [pos_iff_ne_zero, ne_eq, nnnorm_eq_zero]
    intro h0
    obtain ⟨y, hy⟩ := exists_ne (0 : F)
    have : A.symm y = 0 := by simpa [hSdef] using congrArg (fun L : F →L[ℝ] E => L y) h0
    exact hy (by simpa using congrArg A this)
  set cN : ℝ≥0 := ‖S‖₊⁻¹ / 2 with hcN
  have hcpos : (0 : ℝ) < cN := by
    rw [hcN]; push_cast; exact div_pos (inv_pos.2 (by exact_mod_cast hSpos)) two_pos
  have hcont : ContinuousOn (fderiv ℝ G) U := hG.continuousOn_fderiv_of_isOpen hU le_rfl
  have hnear : {z | ‖fderiv ℝ G z - (A : E →L[ℝ] F)‖ < cN / 2} ∈ 𝓝 z₀ := by
    have ht := (hcont.continuousAt (hU.mem_nhds hz₀)).tendsto
    rw [hA] at ht
    have hball : ball (A : E →L[ℝ] F) (cN / 2) ∈ 𝓝 (A : E →L[ℝ] F) :=
      ball_mem_nhds _ (half_pos hcpos)
    filter_upwards [ht hball] with z hz
    simpa [dist_eq_norm] using hz
  obtain ⟨r, hr, hrsub⟩ :=
    (nhds_basis_closedBall (x := z₀)).mem_iff.1 (inter_mem (inter_mem (hU.mem_nhds hz₀) hB) hnear)
  have hrU : closedBall z₀ r ⊆ U := fun z hz => (hrsub hz).1.1
  set ε : ℝ := min (cN / 2) (cN * r) with hε
  have hεpos : 0 < ε := lt_min (half_pos hcpos) (mul_pos hcpos hr)
  obtain ⟨k0, hk0⟩ := hconv _ hrU (isCompact_closedBall z₀ r) ε hεpos
  filter_upwards [hΦ, eventually_ge_atTop k0] with j hj hjk
  have hdiffΦ : ∀ z ∈ closedBall z₀ r, DifferentiableAt ℝ (Φ j) z := fun z hz =>
    (hj.differentiableOn one_ne_zero z (hrU hz)).differentiableAt (hU.mem_nhds (hrU hz))
  have hdiffG : ∀ z ∈ closedBall z₀ r, DifferentiableAt ℝ G z := fun z hz =>
    (hG.differentiableOn one_ne_zero z (hrU hz)).differentiableAt (hU.mem_nhds (hrU hz))
  have hder : ∀ z ∈ closedBall z₀ r,
      ‖fderiv ℝ (Φ j - ⇑(A : E →L[ℝ] F)) z‖₊ ≤ cN := by
    intro z hz
    have h1 := hk0 j hjk 1 le_rfl z hz
    simp only [mapDerivNorm, norm_iteratedFDeriv_one] at h1
    rw [fderiv_fun_sub (hdiffΦ z hz) (hdiffG z hz)] at h1
    rw [fderiv_sub (hdiffΦ z hz) (A : E →L[ℝ] F).differentiableAt, ContinuousLinearMap.fderiv,
      ← NNReal.coe_le_coe, coe_nnnorm]
    have h2 := (hrsub hz).2
    have h3 : ε ≤ cN / 2 := min_le_left _ _
    calc ‖fderiv ℝ (Φ j) z - (A : E →L[ℝ] F)‖
        = ‖(fderiv ℝ (Φ j) z - fderiv ℝ G z) + (fderiv ℝ G z - (A : E →L[ℝ] F))‖ := by
          congr 1; abel
      _ ≤ ‖fderiv ℝ (Φ j) z - fderiv ℝ G z‖ + ‖fderiv ℝ G z - (A : E →L[ℝ] F)‖ :=
          norm_add_le _ _
      _ ≤ cN / 2 + cN / 2 := add_le_add (h1.trans h3) h2.le
      _ = cN := by ring
  have happrox : ApproximatesLinearOn (Φ j) (A : E →L[ℝ] F) (closedBall z₀ r) cN := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
    refine (convex_closedBall z₀ r).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (hdiffΦ z hz).sub (A : E →L[ℝ] F).differentiableAt) hder
  have hsurj := happrox.surjOn_closedBall_of_nonlinearRightInverse A.toNonlinearRightInverse
    hr.le subset_rfl
  have hmem : G z₀ ∈ closedBall (Φ j z₀)
      (((A.toNonlinearRightInverse.nnnorm : ℝ)⁻¹ - cN) * r) := by
    have h0 := hk0 j hjk 0 zero_le_one z₀ (mem_closedBall_self hr.le)
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero] at h0
    have hnn : (A.toNonlinearRightInverse.nnnorm : ℝ) = ‖S‖₊ := rfl
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev, hnn]
    have h4 : ((‖S‖₊ : ℝ))⁻¹ - cN = cN := by rw [hcN]; push_cast; ring
    rw [h4]
    exact h0.trans (min_le_right _ _)
  obtain ⟨b, hb, hbeq⟩ := hsurj hmem
  exact ⟨b, (hrsub hb).1.2, hbeq⟩

/-! ## Local reads -/

universe u v

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- A smooth map on `W`, read through an atlas chart, is smooth on the chart preimage of `W`. -/
theorem contDiffOn_chart_read {W : Set N} {θ : N → EuclideanSpace ℝ (Fin n)}
    (hθ : ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ θ W)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) N) :
    ContDiffOn ℝ ∞ (fun z => θ (c.symm z)) (c.target ∩ c.symm ⁻¹' W) :=
  contMDiffOn_iff_contDiffOn.mp (hθ.comp ((contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas hc)).mono inter_subset_left) fun _ hz => hz.2)

omit [IsManifold (𝓡 n) ∞ N] in
/-- The differential of a map at `x` is the derivative of its read in the chart at `x`. -/
theorem mfderiv_eq_fderiv_chartAt_read {θ : N → EuclideanSpace ℝ (Fin n)} {x : N}
    (hmd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) θ x) :
    mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) θ x =
      fderiv ℝ (fun z => θ ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm z))
        (chartAt (EuclideanSpace ℝ (Fin n)) x x) := by
  rw [hmd.mfderiv]
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
    OpenPartialHomeomorph.refl_partialEquiv, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, PartialEquiv.refl_coe, PartialHomeomorph.coe_toPartialEquiv_symm,
    OpenPartialHomeomorph.coe_toPartialHomeomorph_symm, CompTriple.comp_eq,
    modelWithCornersSelf_coe, range_id, PartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialHomeomorph, fderivWithin_univ]
  exact ContinuousLinearMap.ext fun _ => rfl

omit [IsManifold (𝓡 n) ∞ N] in
/-- A bijective differential reads as a linear equivalence in the chart at the point. -/
theorem exists_equiv_fderiv_chartAt_read {θ : N → EuclideanSpace ℝ (Fin n)} {W : Set N}
    (hW : IsOpen W) {x : N} (hx : x ∈ W)
    (hθ : ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ θ W)
    (hbij : Function.Bijective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) θ x)) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun z => θ ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm z))
        (chartAt (EuclideanSpace ℝ (Fin n)) x x) = A := by
  have hmd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) θ x :=
    (hθ.mdifferentiableOn (by simp)).mdifferentiableAt (hW.mem_nhds hx)
  have hbij' := hbij
  rw [mfderiv_eq_fderiv_chartAt_read hmd] at hbij'
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ (fun z => θ
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm z)) (chartAt (EuclideanSpace ℝ (Fin n)) x x) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) hbij').toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

variable (n) in
/-- **`Θ_j → ι` through local reads.** Near each `x : N` there are a map `e : ℝⁿ → Y`, an open
`W ∋ x` and maps `θ, θ_j : N → ℝⁿ` with `ι = e ∘ θ` and, eventually, `Θ_j = e ∘ θ_j` on `W`,
`θ` and eventually `θ_j` smooth on `W`, `dθ(x)` bijective, and `θ_j → θ` in `C^∞` on the compact
sets of `W` read in every chart. -/
def LocalReadConvergence {Y : Type*} (Θ : ℕ → N → Y) (ι : N → Y) : Prop :=
  ∀ x : N, ∃ (e : EuclideanSpace ℝ (Fin n) → Y) (W : Set N)
    (θ : N → EuclideanSpace ℝ (Fin n)) (θs : ℕ → N → EuclideanSpace ℝ (Fin n)),
    IsOpen W ∧ x ∈ W ∧ ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ θ W ∧
    (∀ x' ∈ W, ι x' = e (θ x')) ∧
    Function.Bijective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) θ x) ∧
    (∀ᶠ j in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (θs j) W ∧
      ∀ x' ∈ W, Θ j x' = e (θs j x')) ∧
    ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) N,
      MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' W)
        (fun j z => θs j (c.symm z)) (fun z => θ (c.symm z))

/-- **Maps converging to a local diffeomorphism through local reads hit its values**: for every
neighbourhood `B` of `x`, eventually `ι x = Θ_j b` for some `b ∈ B`. -/
theorem LocalReadConvergence.eventually_exists_eq {Y : Type*} {Θ : ℕ → N → Y} {ι : N → Y}
    (hL : LocalReadConvergence n Θ ι) (x : N) :
    ∀ B ∈ 𝓝 x, ∀ᶠ j in atTop, ∃ b ∈ B, Θ j b = ι x := by
  intro B hB
  obtain ⟨e, W, θ, θs, hW, hxW, hθ, hιe, hbij, hev, hconv⟩ := hL x
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x with hcdef
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) N := chart_mem_atlas _ x
  have hxs : x ∈ c.source := mem_chart_source _ x
  have hle : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  set U := c.target ∩ c.symm ⁻¹' W with hUdef
  have hU : IsOpen U := c.isOpen_inter_preimage_symm hW
  have hz₀ : c x ∈ U := ⟨c.map_source hxs, by simpa [c.left_inv hxs] using hxW⟩
  obtain ⟨A, hA⟩ := exists_equiv_fderiv_chartAt_read hW hxW hθ hbij
  have hΦ : ∀ᶠ j in atTop, ContDiffOn ℝ 1 (fun z => θs j (c.symm z)) U :=
    hev.mono fun j hj => (contDiffOn_chart_read hj.1 hc).of_le hle
  have hB' : U ∩ c.symm ⁻¹' B ∈ 𝓝 (c x) :=
    inter_mem (hU.mem_nhds hz₀) ((c.continuousAt_symm (c.map_source hxs)).preimage_mem_nhds
      (by rwa [c.left_inv hxs]))
  have key := eventually_mem_image_of_mapCPConvergenceOn hU hz₀
    ((contDiffOn_chart_read hθ hc).of_le hle) A hA hΦ
    (fun K hKU hK => hconv c hc K hK hKU 1) _ hB'
  filter_upwards [key, hev] with j hj hj'
  obtain ⟨b, ⟨hbU, hbB⟩, hb⟩ := hj
  refine ⟨c.symm b, hbB, ?_⟩
  rw [hj'.2 _ hbU.2, hb, c.left_inv hxs, hιe x hxW]

/-- **A smooth local inverse of the limit read** (the inverse function theorem). Near each `x₀`
there are an open `W₁ ∋ x₀`, an open `V ⊆ ℝⁿ`, a compact `K₀ ⊆ N` and a smooth `T : V → K₀`
with `T ∘ θ = id` on `W₁` and, eventually, `θ_j(W₁) ⊆ V` and `Θ_j = ι ∘ T ∘ θ_j` on `W₁`. -/
theorem LocalReadConvergence.exists_local_inverse {Y : Type*} {Θ : ℕ → N → Y} {ι : N → Y}
    (hL : LocalReadConvergence n Θ ι) (x₀ : N) :
    ∃ (W₁ K₀ : Set N) (V : Set (EuclideanSpace ℝ (Fin n))) (T : EuclideanSpace ℝ (Fin n) → N)
      (θ : N → EuclideanSpace ℝ (Fin n)) (θs : ℕ → N → EuclideanSpace ℝ (Fin n)),
      IsOpen W₁ ∧ x₀ ∈ W₁ ∧ IsCompact K₀ ∧ IsOpen V ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ T V ∧ MapsTo T V K₀ ∧
      (∀ y ∈ W₁, θ y ∈ V ∧ T (θ y) = y) ∧
      ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ θ W₁ ∧
      (∀ᶠ j in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (θs j) W₁ ∧
        MapsTo (θs j) W₁ V ∧ ∀ y ∈ W₁, Θ j y = ι (T (θs j y))) ∧
      ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) N,
        MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' W₁)
          (fun j z => θs j (c.symm z)) (fun z => θ (c.symm z)) := by
  obtain ⟨e, W, θ, θs, hW, hx₀W, hθ, hιe, hbij, hev, hconv⟩ := hL x₀
  set ch := chartAt (EuclideanSpace ℝ (Fin n)) x₀ with hchdef
  have hch : ch ∈ atlas (EuclideanSpace ℝ (Fin n)) N := chart_mem_atlas _ x₀
  have hx₀s : x₀ ∈ ch.source := mem_chart_source _ x₀
  set U := ch.target ∩ ch.symm ⁻¹' W with hUdef
  have hU : IsOpen U := ch.isOpen_inter_preimage_symm hW
  have hz₀ : ch x₀ ∈ U := ⟨ch.map_source hx₀s, by simpa [ch.left_inv hx₀s] using hx₀W⟩
  set F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => θ (ch.symm z)
    with hFdef
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_chart_read hθ hch
  obtain ⟨A, hA⟩ := exists_equiv_fderiv_chartAt_read hW hx₀W hθ hbij
  have hFz₀ : ContDiffAt ℝ ∞ F (ch x₀) := hF.contDiffAt (hU.mem_nhds hz₀)
  have hFd : HasFDerivAt F (A : _ →L[ℝ] _) (ch x₀) := by
    have := (hFz₀.differentiableAt (by simp)).hasFDerivAt
    rwa [hA] at this
  set Φ := hFz₀.toOpenPartialHomeomorph F hFd (by simp) with hΦdef
  have hΦF : (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = F := rfl
  have hz₀Φ : ch x₀ ∈ Φ.source := hFz₀.mem_toOpenPartialHomeomorph_source hFd (by simp)
  -- the open set where `DF` is invertible
  set D₀ := (U ∩ Φ.source) ∩ fderiv ℝ F ⁻¹'
    range ((↑) : (EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) with hD₀def
  have hD₀ : IsOpen D₀ :=
    ((hF.continuousOn_fderiv_of_isOpen hU (by simp)).mono inter_subset_left).isOpen_inter_preimage
      (hU.inter Φ.open_source) ContinuousLinearEquiv.isOpen
  have hz₀D : ch x₀ ∈ D₀ := ⟨⟨hz₀, hz₀Φ⟩, A, hA.symm⟩
  obtain ⟨ρ, hρ, hρD⟩ := (nhds_basis_closedBall (x := ch x₀)).mem_iff.1 (hD₀.mem_nhds hz₀D)
  set V := Φ '' (Φ.source ∩ ball (ch x₀) ρ) with hVdef
  have hV : IsOpen V := Φ.isOpen_image_source_inter isOpen_ball
  set T : EuclideanSpace ℝ (Fin n) → N := fun v => ch.symm (Φ.symm v) with hTdef
  have hVmem : ∀ v ∈ V, Φ.symm v ∈ D₀ ∧ Φ.symm v ∈ closedBall (ch x₀) ρ ∧
      F (Φ.symm v) = v := by
    rintro _ ⟨w, ⟨hws, hwb⟩, rfl⟩
    rw [Φ.left_inv hws]
    exact ⟨hρD (ball_subset_closedBall hwb), ball_subset_closedBall hwb, rfl⟩
  set K₀ := ch.symm '' closedBall (ch x₀) ρ with hK₀def
  have hK₀ : IsCompact K₀ := (isCompact_closedBall _ _).image_of_continuousOn
    (ch.continuousOn_symm.mono fun z hz => (hρD hz).1.1.1)
  have hTK : MapsTo T V K₀ := fun v hv => ⟨_, (hVmem v hv).2.1, rfl⟩
  have hTs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ T V := by
    have hsymm : ContDiffOn ℝ ∞ Φ.symm V := by
      intro v hv
      obtain ⟨⟨⟨hwU, -⟩, B, hB⟩, -, -⟩ := hVmem v hv
      have hvt : v ∈ Φ.target := by
        obtain ⟨w, ⟨hws, -⟩, rfl⟩ := hv
        exact Φ.map_source hws
      have hFw : ContDiffAt ℝ ∞ F (Φ.symm v) := hF.contDiffAt (hU.mem_nhds hwU)
      have hFdw : HasFDerivAt F (B : _ →L[ℝ] _) (Φ.symm v) := by
        have := (hFw.differentiableAt (by simp)).hasFDerivAt
        rwa [← hB] at this
      exact (Φ.contDiffAt_symm hvt hFdw hFw).contDiffWithinAt
    exact (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hch)).comp
      (contMDiffOn_iff_contDiffOn.mpr hsymm) fun v hv => (hVmem v hv).1.1.1.1
  -- the neighbourhood `W₁`
  set W₁ := ch.source ∩ ch ⁻¹' ball (ch x₀) (ρ / 2) with hW₁def
  have hW₁ : IsOpen W₁ := ch.isOpen_inter_preimage isOpen_ball
  have hx₀W₁ : x₀ ∈ W₁ := ⟨hx₀s, mem_ball_self (half_pos hρ)⟩
  have hball : ball (ch x₀) (ρ / 2) ⊆ closedBall (ch x₀) ρ :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  have hW₁W : W₁ ⊆ W := fun y hy => by
    have := (hρD (hball hy.2)).1.1.2
    rwa [mem_preimage, ch.left_inv hy.1] at this
  have hFV : ∀ z ∈ closedBall (ch x₀) (ρ / 2), F z ∈ V := fun z hz =>
    ⟨z, ⟨(hρD (closedBall_subset_closedBall (by linarith) hz)).1.2,
      closedBall_subset_ball (by linarith) hz⟩, rfl⟩
  have hθW₁ : ∀ y ∈ W₁, θ y ∈ V ∧ T (θ y) = y := by
    intro y hy
    have hθy : θ y = F (ch y) := by simp only [hFdef, ch.left_inv hy.1]
    refine ⟨hθy ▸ hFV _ (ball_subset_closedBall hy.2), ?_⟩
    rw [hθy, hTdef]
    simp only
    rw [← hΦF, Φ.left_inv (hρD (hball hy.2)).1.2, ch.left_inv hy.1]
  -- `C⁰` convergence on `closedBall (ch x₀) (ρ / 2)`
  have hLU : closedBall (ch x₀) (ρ / 2) ⊆ U := fun z hz =>
    (hρD (closedBall_subset_closedBall (by linarith) hz)).1.1
  obtain ⟨δ, hδ, hδV⟩ := ((isCompact_closedBall (ch x₀) (ρ / 2)).image_of_continuousOn
    (hF.continuousOn.mono hLU)).exists_thickening_subset_open hV
    (by rintro _ ⟨z, hz, rfl⟩; exact hFV z hz)
  obtain ⟨k0, hk0⟩ := hconv ch hch _ (isCompact_closedBall _ _) hLU 0 (δ / 2) (half_pos hδ)
  refine ⟨W₁, K₀, V, T, θ, θs, hW₁, hx₀W₁, hK₀, hV, hTs, hTK, hθW₁, hθ.mono hW₁W, ?_, ?_⟩
  · filter_upwards [hev, eventually_ge_atTop k0] with j hj hjk
    have hmaps : MapsTo (θs j) W₁ V := by
      intro y hy
      have hz : ch y ∈ closedBall (ch x₀) (ρ / 2) := ball_subset_closedBall hy.2
      have h0 := hk0 j hjk 0 le_rfl (ch y) hz
      simp only [mapDerivNorm, norm_iteratedFDeriv_zero, ch.left_inv hy.1] at h0
      refine hδV (mem_thickening_iff.2 ⟨F (ch y), ⟨ch y, hz, rfl⟩, ?_⟩)
      rw [dist_eq_norm]
      have : F (ch y) = θ y := by simp only [hFdef, ch.left_inv hy.1]
      rw [this]
      linarith
    refine ⟨hj.1.mono hW₁W, hmaps, fun y hy => ?_⟩
    have hv := hmaps hy
    obtain ⟨⟨⟨hwU, -⟩, -⟩, -, hFv⟩ := hVmem _ hv
    rw [hj.2 y (hW₁W hy), hιe _ hwU.2]
    exact congrArg e hFv.symm
  · intro c hc K hK hKs p
    exact hconv c hc K hK (hKs.trans fun z hz => ⟨hz.1, hW₁W hz.2⟩) p

/-- **The reparametrizations** (generic). If `Θ_j → ι` through local reads and `ι` is
injective, the maps `h_j = ι⁻¹ ∘ Θ_j` (the identity off `Θ_j⁻¹(ι(N))`) are near-identity
reparametrizations of `N`: on each compact set eventually `Θ_j = ι ∘ h_j` and `h_j` maps it into
a fixed compact set; `h_j` is smooth near each compact set eventually; `h_j` maps chart compacta
into the chart source eventually; and `h_j → id` in `C^∞` in every chart.

Why true. Near `x₀`, `θ` has a smooth local inverse `T` (`exists_local_inverse`); eventually
`Θ_j = ι ∘ T ∘ θ_j` near `x₀`, so `h_j = T ∘ θ_j` there by injectivity of `ι`, and in a chart `c`,
`c ∘ h_j ∘ c⁻¹ = (c ∘ T) ∘ (θ_j ∘ c⁻¹) → c ∘ T ∘ θ ∘ c⁻¹ = id` in `C^∞`. Finitely many such
neighbourhoods cover a compact set. -/
def LocalReadReparamStatement : Prop :=
  ∀ {n : ℕ} (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] (Y : Type v) (Θ : ℕ → N → Y) (ι : N → Y),
    LocalReadConvergence n Θ ι → Function.Injective ι →
    ∃ h : ℕ → N → N,
      (∀ K : Set N, IsCompact K → ∃ K' : Set N, IsCompact K' ∧ ∀ᶠ j in atTop,
        MapsTo (h j) K K' ∧ ∀ x ∈ K, Θ j x = ι (h j x)) ∧
      (∀ K : Set N, IsCompact K → ∃ U : Set N, IsOpen U ∧ K ⊆ U ∧
        ∀ᶠ j in atTop, ContMDiffOn (𝓡 n) (𝓡 n) ∞ (h j) U) ∧
      (∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) N, ∀ K ⊆ c.target, IsCompact K →
        ∀ᶠ j in atTop, ∀ z ∈ K, h j (c.symm z) ∈ c.source) ∧
      ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) N,
        MapCInfConvergenceOnCompacts c.target (fun j z => c (h j (c.symm z))) id

/-- **The reparametrizations** (`LocalReadReparamStatement`). -/
theorem localReadReparam : LocalReadReparamStatement.{u, v} := by
  intro n N _ _ _ Y Θ ι hL hinj
  classical
  set h : ℕ → N → N := fun j x => if hx : ∃ y, ι y = Θ j x then hx.choose else x with hdef
  have hh : ∀ j x y, Θ j x = ι y → h j x = y := fun j x y hxy => by
    have hx : ∃ y, ι y = Θ j x := ⟨y, hxy.symm⟩
    simp only [hdef, hx, dite_true]
    exact hinj (hx.choose_spec.trans hxy)
  choose W₁ K₀ V T θ θs hW₁ hxW₁ hK₀ hV hTs hTK hθW₁ hθs hev hconv using
    hL.exists_local_inverse
  have hle : ∀ p : ℕ, ((p : ℕ∞) : WithTop ℕ∞) ≤ ∞ := fun p => by exact_mod_cast le_top
  -- on `W₁ x`, eventually `h_j = T ∘ θ_j`
  have hloc : ∀ x, ∀ᶠ j in atTop, (∀ y ∈ W₁ x, h j y = T x (θs x j y)) ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ (h j) (W₁ x) := fun x => by
    filter_upwards [hev x] with j hj
    have heq : ∀ y ∈ W₁ x, h j y = T x (θs x j y) := fun y hy => hh j y _ (hj.2.2 y hy)
    exact ⟨heq, ((hTs x).comp hj.1 hj.2.1).congr heq⟩
  refine ⟨h, fun K hK => ?_, fun K hK => ?_, fun c hc K hKt hK => ?_, fun c hc => ?_⟩
  · obtain ⟨t, -, htK⟩ := hK.elim_nhds_subcover W₁ fun x _ => (hW₁ x).mem_nhds (hxW₁ x)
    refine ⟨⋃ x ∈ t, K₀ x, t.isCompact_biUnion fun x _ => hK₀ x, ?_⟩
    filter_upwards [(Finset.eventually_all t).2 fun x _ => hloc x,
      (Finset.eventually_all t).2 fun x _ => hev x] with j hj hj'
    have hy : ∀ y ∈ K, ∃ x ∈ t, y ∈ W₁ x := fun y hy => by
      simpa only [mem_iUnion, exists_prop] using htK hy
    refine ⟨fun y hyK => ?_, fun y hyK => ?_⟩
    · obtain ⟨x, hxt, hyx⟩ := hy y hyK
      rw [(hj x hxt).1 y hyx]
      exact mem_biUnion hxt (hTK x ((hj' x hxt).2.1 hyx))
    · obtain ⟨x, hxt, hyx⟩ := hy y hyK
      rw [(hj x hxt).1 y hyx]
      exact (hj' x hxt).2.2 y hyx
  · obtain ⟨t, -, htK⟩ := hK.elim_nhds_subcover W₁ fun x _ => (hW₁ x).mem_nhds (hxW₁ x)
    refine ⟨⋃ x ∈ t, W₁ x, isOpen_biUnion fun x _ => hW₁ x, htK, ?_⟩
    filter_upwards [(Finset.eventually_all t).2 fun x _ => hloc x] with j hj
    refine contMDiffOn_of_locally_contMDiffOn fun y hy => ?_
    obtain ⟨x, hxt, hyx⟩ : ∃ x ∈ t, y ∈ W₁ x := by
      simpa only [mem_iUnion, exists_prop] using hy
    exact ⟨W₁ x, hW₁ x, hyx, (hj x hxt).2.mono inter_subset_right⟩
  · refine ParamLocalInverse.eventually_forall_mem_of_forall_nhds hK fun z hz => ?_
    set x := c.symm z with hxdef
    have hxs : x ∈ c.source := c.map_target (hKt hz)
    have hQ : IsOpen (V x ∩ T x ⁻¹' c.source) :=
      (hTs x).continuousOn.isOpen_inter_preimage (hV x) c.open_source
    have hθx : θ x x ∈ V x ∩ T x ⁻¹' c.source := by
      refine ⟨(hθW₁ x x (hxW₁ x)).1, ?_⟩
      rw [mem_preimage, (hθW₁ x x (hxW₁ x)).2]
      exact hxs
    obtain ⟨δ, hδ, hδQ⟩ := Metric.isOpen_iff.1 hQ _ hθx
    set R := c.target ∩ c.symm ⁻¹' W₁ x with hRdef
    have hR : IsOpen R := c.isOpen_inter_preimage_symm (hW₁ x)
    have hzR : z ∈ R := ⟨hKt hz, hxW₁ x⟩
    have hcontR : ContinuousOn (fun z' => θ x (c.symm z')) R :=
      (contDiffOn_chart_read (hθs x) hc).continuousOn
    have hnear : {z' | dist (θ x (c.symm z')) (θ x x) < δ / 2} ∈ 𝓝 z := by
      have ht := (hcontR.continuousAt (hR.mem_nhds hzR)).tendsto
      exact ht (ball_mem_nhds _ (half_pos hδ))
    obtain ⟨r, hr, hrsub⟩ :=
      (nhds_basis_closedBall (x := z)).mem_iff.1 (inter_mem (hR.mem_nhds hzR) hnear)
    obtain ⟨k0, hk0⟩ := hconv x c hc (closedBall z r) (isCompact_closedBall z r)
      (fun w hw => (hrsub hw).1) 0 (δ / 2) (half_pos hδ)
    refine ⟨closedBall z r, closedBall_mem_nhds z hr, ?_⟩
    filter_upwards [hloc x, eventually_ge_atTop k0] with j hj hjk z' hz'
    have h0 := hk0 j hjk 0 le_rfl z' hz'
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero] at h0
    have h1 := (hrsub hz').2
    rw [hj.1 (c.symm z') (hrsub hz').1.2]
    have hmem : θs x j (c.symm z') ∈ ball (θ x x) δ := by
      rw [mem_ball]
      calc dist (θs x j (c.symm z')) (θ x x)
          ≤ dist (θs x j (c.symm z')) (θ x (c.symm z')) + dist (θ x (c.symm z')) (θ x x) :=
            dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := by
            rw [dist_eq_norm]
            exact add_lt_add_of_le_of_lt h0 h1
        _ = δ := by ring
    exact (hδQ hmem).2
  · refine MapCInfConvergenceOnCompacts.of_locally_eventually_eqOn_compact c.open_target
      fun z hz => ?_
    set x := c.symm z with hxdef
    set R := c.target ∩ c.symm ⁻¹' W₁ x with hRdef
    have hR : IsOpen R := c.isOpen_inter_preimage_symm (hW₁ x)
    have hzR : z ∈ R := ⟨hz, hxW₁ x⟩
    set Q := V x ∩ T x ⁻¹' c.source with hQdef
    have hQ : IsOpen Q := (hTs x).continuousOn.isOpen_inter_preimage (hV x) c.open_source
    refine ⟨R, fun j z' => c (T x (θs x j (c.symm z'))), hR, hzR, ?_, ?_⟩
    · intro K hK hKR p
      have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c c.source :=
        contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
      have hA : ContDiffOn ℝ ∞ (fun v => c (T x v)) Q := contMDiffOn_iff_contDiffOn.mp
        (hcs.comp ((hTs x).mono inter_subset_left) fun v hv => hv.2)
      have key := mapCPConvergenceOn_comp_of_eventually_contDiffOn (U := R) (V := Q)
        (B := fun j z' => θs x j (c.symm z')) (Binf := fun z' => θ x (c.symm z'))
        (A := fun _ v => c (T x v)) (Ainf := fun v => c (T x v)) hR hQ
        (fun L hL hLR => hconv x c hc L hL hLR p)
        (fun S _ _ ε hε => ⟨0, fun k _ r _ y _ => by
          simp [mapDerivNorm, iteratedFDeriv_fun_zero, hε.le]⟩)
        (fun L hL hLR => ?_) (((contDiffOn_chart_read (hθs x) hc).mono hRdef.le).of_le (hle p))
        (fun S _ hSQ => Eventually.of_forall fun _ => (hA.mono hSQ).of_le (hle p))
        (hA.of_le (hle p)) ?_
        hK hKR
      · refine key.congr_eventually hR hKR (Eventually.of_forall fun _ _ _ => rfl) ?_
        intro z' hz'
        change z' = c (T x (θ x (c.symm z')))
        rw [(hθW₁ x _ hz'.2).2, c.right_inv hz'.1]
      · filter_upwards [hev x] with j hj
        exact ((contDiffOn_chart_read hj.1 hc).mono hLR).of_le (hle p)
      · intro z' hz'
        refine ⟨(hθW₁ x _ hz'.2).1, ?_⟩
        rw [mem_preimage, (hθW₁ x _ hz'.2).2]
        exact c.map_target hz'.1
    · intro K _ hKR
      filter_upwards [hloc x] with j hj z' hz'
      change c (h j (c.symm z')) = c (T x (θs x j (c.symm z')))
      rw [hj.1 _ (hKR hz').2.2]

end RicciFlow.Analysis.Manifold
