/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSliceGlueIdentifyWindowProof
import RicciFlow.Bamler.Structure.CodimTwoConeRadialAtAgeProof
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCoordinateBound
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothComposition

/-! # The metric-pullback child of the window slice-glue identification

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(a));
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5803–5838.

`codimTwoSliceGluePullbackMetric` proves `CodimTwoSliceGluePullbackMetricStatementGen E`: for
glued maps `D` and an isometric embedding `ι : (N, g) → ℛ*` with isometric regular-chart patches
at a time `t`, the row metrics at `T_i + t` pulled back by `D.map_i ∘ ι` converge to `g` in `C^p`
on compacta of every chart of `N`.

Proof. Near `z₀ ∈ c.target` take the patch `(c₁, c₁', W, V, θ)` at `c⁻¹ z₀` and put
`Θ = θ ∘ c⁻¹`, smooth on `S = c.target ∩ c⁻¹⁻¹(W)`. Choose `O ∋ z₀` open with compact closure in
`S`; the compact `ι(c⁻¹(cl O)) ⊆ ℛ*` lies in `D.domain i₀` for some `i₀`. On
`V' = c₁'.target ∩ {y | c₁(c₁'⁻¹ y, t) ∈ D.domain i₀}` the coordinate metrics of
`F_k = D.map_k ∘ c₁(·, t)` converge (`D.slice_metric`) and are smooth for `k ≥ i₀`. With
`λ > 2 sup_{cl O} ‖DΘ‖`, `B(z, v, w) = (Θ z, λ⁻¹ DΘ v, λ⁻¹ DΘ w)` maps `O × B₂ × B₂` into
`V' × B₁ × B₁`, and by the chain rule and bilinearity the coordinate metric of `D.map_k ∘ ι` is
`λ²` times that of `F_k` composed with `B`; the same holds in the limit by the isometry of the
patch. Composition with the fixed smooth `B` preserves `C^∞` convergence (`precomp`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Chain rules for coordinate metrics between charts of different manifolds -/

section ChainRule

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d m : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Chain rule for the coordinate metric across charts**: if `ψ ∘ c⁻¹ = (ψ' ∘ c'⁻¹) ∘ θ`
near `z`, the coordinate metric of `ψ` in `c` at `(z, v, w)` is that of `ψ'` in `c'` at
`(θ z, Dθ v, Dθ w)`. -/
theorem rowSliceMetricCoord_eq_comp_chart (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : N → M)
    (ψ' : N' → M) (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (c' : OpenPartialHomeomorph N' (EuclideanSpace ℝ (Fin m)))
    (θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    {z : EuclideanSpace ℝ (Fin d)} (v w : EuclideanSpace ℝ (Fin d))
    (hid : ∀ᶠ z' in 𝓝 z, ψ (c.symm z') = ψ' (c'.symm (θ z')))
    (hψ' : MDifferentiableAt (𝓡 m) 𝓘(ℝ, E) (ψ' ∘ c'.symm) (θ z))
    (hθ : DifferentiableAt ℝ θ z) :
    rowSliceMetricCoord g ψ c (z, v, w) =
      rowSliceMetricCoord g ψ' c' (θ z, fderiv ℝ θ z v, fderiv ℝ θ z w) := by
  have heq : (ψ ∘ c.symm) =ᶠ[𝓝 z] (ψ' ∘ c'.symm) ∘ θ := hid
  have hmf : mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ ∘ c.symm) z =
      (mfderiv (𝓡 m) 𝓘(ℝ, E) (ψ' ∘ c'.symm) (θ z)).comp (fderiv ℝ θ z) := by
    rw [heq.mfderiv_eq, mfderiv_comp z hψ' (mdifferentiableAt_iff_differentiableAt.mpr hθ),
      mfderiv_eq_fderiv]
    rfl
  change g.inner (ψ (c.symm z)) (mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ ∘ c.symm) z v)
      (mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ ∘ c.symm) z w) =
    g.inner (ψ' (c'.symm (θ z)))
      (mfderiv (𝓡 m) 𝓘(ℝ, E) (ψ' ∘ c'.symm) (θ z) (fderiv ℝ θ z v))
      (mfderiv (𝓡 m) 𝓘(ℝ, E) (ψ' ∘ c'.symm) (θ z) (fderiv ℝ θ z w))
  rw [hmf, hid.self_of_nhds]
  rfl

end ChainRule

section Isometric

variable {d m : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N']
  [IsManifold (𝓡 m) ∞ N']

/-- **The coordinate metric through an isometric chart read**: if `x ↦ c'⁻¹(θ x)` pulls `g'`
back to `g` at `c⁻¹ z`, the coordinate metric of `g` in `c` at `(z, v, w)` is that of `g'` in
`c'` at `(Θ z, DΘ v, DΘ w)`, `Θ = θ ∘ c⁻¹`. -/
theorem sliceMetricCoord_eq_of_isometric (g : SmoothRiemannianMetric (𝓡 d) N)
    (g' : SmoothRiemannianMetric (𝓡 m) N')
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N)
    {c' : OpenPartialHomeomorph N' (EuclideanSpace ℝ (Fin m))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin m)) N')
    (θ : N → EuclideanSpace ℝ (Fin m)) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ c.target)
    (hθ : MDifferentiableAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) θ (c.symm z))
    (hθt : θ (c.symm z) ∈ c'.target)
    (hiso : ∀ v v' : TangentSpace (𝓡 d) (c.symm z),
      g.inner (c.symm z) v v' = g'.inner (c'.symm (θ (c.symm z)))
        (mfderiv (𝓡 d) (𝓡 m) (fun x => c'.symm (θ x)) (c.symm z) v)
        (mfderiv (𝓡 d) (𝓡 m) (fun x => c'.symm (θ x)) (c.symm z) v'))
    (v w : EuclideanSpace ℝ (Fin d)) :
    sliceMetricCoord g c (z, v, w) = sliceMetricCoord g' c'
      (θ (c.symm z), fderiv ℝ (fun y => θ (c.symm y)) z v,
        fderiv ℝ (fun y => θ (c.symm y)) z w) := by
  have hcsm : ContMDiffOn (𝓡 d) (𝓡 d) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hc'sm : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hcs : MDifferentiableAt (𝓡 d) (𝓡 d) c.symm z :=
    (hcsm.contMDiffAt (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hc's : MDifferentiableAt (𝓡 m) (𝓡 m) c'.symm (θ (c.symm z)) :=
    (hc'sm.contMDiffAt (c'.open_target.mem_nhds hθt)).mdifferentiableAt (by simp)
  have hΘ : MDifferentiableAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      (fun y => θ (c.symm y)) z := hθ.comp z hcs
  have h1 : mfderiv (𝓡 d) (𝓡 m) (fun y => c'.symm (θ (c.symm y))) z =
      (mfderiv (𝓡 d) (𝓡 m) (fun x => c'.symm (θ x)) (c.symm z)).comp
        (mfderiv (𝓡 d) (𝓡 d) c.symm z) :=
    mfderiv_comp z (hc's.comp _ hθ) hcs
  have h2 : mfderiv (𝓡 d) (𝓡 m) (fun y => c'.symm (θ (c.symm y))) z =
      (mfderiv (𝓡 m) (𝓡 m) c'.symm (θ (c.symm z))).comp
        (fderiv ℝ (fun y => θ (c.symm y)) z) := by
    rw [show (fun y => c'.symm (θ (c.symm y))) = c'.symm ∘ (fun y => θ (c.symm y)) from rfl,
      mfderiv_comp z hc's hΘ, mfderiv_eq_fderiv]
    rfl
  have e : ∀ u : EuclideanSpace ℝ (Fin d),
      mfderiv (𝓡 d) (𝓡 m) (fun x => c'.symm (θ x)) (c.symm z) (mfderiv (𝓡 d) (𝓡 d) c.symm z u) =
        mfderiv (𝓡 m) (𝓡 m) c'.symm (θ (c.symm z)) (fderiv ℝ (fun y => θ (c.symm y)) z u) :=
    fun u => congrArg (fun L => L u) (h1.symm.trans h2)
  change g.inner (c.symm z) (mfderiv (𝓡 d) (𝓡 d) c.symm z v)
      (mfderiv (𝓡 d) (𝓡 d) c.symm z w) =
    g'.inner (c'.symm (θ (c.symm z)))
      (mfderiv (𝓡 m) (𝓡 m) c'.symm (θ (c.symm z)) (fderiv ℝ (fun y => θ (c.symm y)) z v))
      (mfderiv (𝓡 m) (𝓡 m) c'.symm (θ (c.symm z)) (fderiv ℝ (fun y => θ (c.symm y)) z w))
  rw [hiso, e, e]

end Isometric

/-! ## The metric-pullback child -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Pullback of the metric convergence by an isometric embedding** (Bamler II Theorem
9.31(a)): `CodimTwoSliceGluePullbackMetricStatementGen E`. See the module docstring. -/
theorem codimTwoSliceGluePullbackMetric : CodimTwoSliceGluePullbackMetricStatementGen.{u} E := by
  intro _ Y Z φ R C M w hI hIn hcompat κ D t d N _ _ _ g ι hstar hpatch c hc K hKt hK p
  have hιc : Continuous ι := continuous_of_isRegularSliceIsometricPatch hpatch
  have hcsymm : ContMDiffOn (𝓡 d) (𝓡 d) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hloc : ∀ q ∈ c.target ×ˢ (ball (0 : EuclideanSpace ℝ (Fin d)) 2 ×ˢ ball 0 2),
      ∃ V ∈ 𝓝 q, MapCInfConvergenceOnCompacts V
        (fun i => rowSliceMetricCoord ((Z (φ (κ i))).S.base.metric ((Z (φ (κ i))).T + t))
          (fun x => D.map i (ι x)) c)
        (sliceMetricCoord g c) := by
    rintro ⟨z₀, v₀, w₀⟩ ⟨hz₀, hv₀, hw₀⟩
    obtain ⟨c₁, c₁', hc₁', hint, W, V, θ, hWo, hxW, -, hVt, hθ, hθV, he, hiso⟩ :=
      hpatch (c.symm z₀)
    have hs : t ∈ c₁.times := interior_subset hint
    have hc₁symm : ContMDiffOn (𝓡 c₁.dim) (𝓡 c₁.dim) ∞ c₁'.symm c₁'.target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc₁')
    -- the coordinate read `Θ = θ ∘ c⁻¹` of `ι` in the patch
    set S : Set (EuclideanSpace ℝ (Fin d)) := c.target ∩ c.symm ⁻¹' W with hSdef
    have hSo : IsOpen S := c.continuousOn_symm.isOpen_inter_preimage c.open_target hWo
    have hzS : z₀ ∈ S := ⟨hz₀, hxW⟩
    set Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c₁.dim) :=
      fun z => θ (c.symm z) with hΘdef
    have hΘm : ContMDiffOn (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin c₁.dim)) ∞ Θ S :=
      hθ.comp (hcsymm.mono inter_subset_left) fun z hz => hz.2
    have hΘ : ContDiffOn ℝ ∞ Θ S := contMDiffOn_iff_contDiffOn.mp hΘm
    obtain ⟨O, hO, hzO, hOS, hOc⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton hSo
        (singleton_subset_iff.2 hzS)
    -- the domain `D.domain i₀` containing `ι(c⁻¹(cl O))`
    have hXc : IsCompact ((fun z => ι (c.symm z)) '' closure O) :=
      hOc.image_of_continuousOn
        (hιc.comp_continuousOn (c.continuousOn_symm.mono fun z hz => (hOS hz).1))
    have hXs : (fun z => ι (c.symm z)) '' closure O ⊆
        limitRowStar Z φ R C M w hI hIn hcompat := by
      rintro _ ⟨z, -, rfl⟩
      exact hstar _
    obtain ⟨i0, hi0⟩ := eventually_atTop.1 (D.exhausts _ hXc hXs)
    set x₁ : EuclideanSpace ℝ (Fin c₁.dim) → R.flow.SpaceTime :=
      fun y => c₁.toSpaceTime (c₁'.symm y, ⟨t, hs⟩) with hx₁def
    have hx₁c : ContinuousOn x₁ c₁'.target :=
      c₁.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
        (c₁'.continuousOn_symm.prodMk continuousOn_const)
    set V' : Set (EuclideanSpace ℝ (Fin c₁.dim)) := c₁'.target ∩ x₁ ⁻¹' D.domain i0
      with hV'def
    have hV'o : IsOpen V' := hx₁c.isOpen_inter_preimage c₁'.open_target (D.domain_open i0)
    have hιΘ : ∀ z ∈ S, ι (c.symm z) = x₁ (Θ z) := fun z hz => by
      obtain ⟨h', he'⟩ := he (c.symm z) hz.2
      exact he'
    have hΘV' : ∀ z ∈ closure O, Θ z ∈ V' := fun z hz => by
      refine ⟨hVt (hθV (hOS hz).2), ?_⟩
      change x₁ (Θ z) ∈ D.domain i0
      rw [← hιΘ z (hOS hz)]
      exact hi0 i0 le_rfl ⟨z, hz, rfl⟩
    -- the rescaling constant
    have hDc : ContinuousOn (fun z => fderiv ℝ Θ z) S :=
      hΘ.continuousOn_fderiv_of_isOpen hSo (by simp)
    obtain ⟨Bd, hBd⟩ := hOc.exists_bound_of_continuousOn (hDc.mono hOS)
    set lam : ℝ := 2 * (|Bd| + 1) with hlamdef
    have hlam : 0 < lam := by positivity
    have hsmall : ∀ z ∈ closure O, ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 2,
        lam⁻¹ • fderiv ℝ Θ z v ∈ ball (0 : EuclideanSpace ℝ (Fin c₁.dim)) 1 := by
      intro z hz v hv
      rw [mem_ball_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam, inv_mul_lt_iff₀ hlam]
      have hB : ‖fderiv ℝ Θ z‖ ≤ |Bd| + 1 := by linarith [hBd z hz, le_abs_self Bd]
      calc ‖fderiv ℝ Θ z v‖ ≤ ‖fderiv ℝ Θ z‖ * ‖v‖ := (fderiv ℝ Θ z).le_opNorm v
        _ ≤ (|Bd| + 1) * ‖v‖ := by gcongr
        _ < (|Bd| + 1) * 2 := by gcongr
        _ = lam * 1 := by rw [hlamdef]; ring
    -- the fixed smooth map `B`
    set U0 : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) := O ×ˢ (ball (0 : EuclideanSpace ℝ (Fin d)) 2 ×ˢ ball 0 2)
      with hU0def
    have hU0 : IsOpen U0 := hO.prod (isOpen_ball.prod isOpen_ball)
    set V0 : Set (EuclideanSpace ℝ (Fin c₁.dim) × EuclideanSpace ℝ (Fin c₁.dim) ×
      EuclideanSpace ℝ (Fin c₁.dim)) :=
      V' ×ˢ (ball (0 : EuclideanSpace ℝ (Fin c₁.dim)) 1 ×ˢ ball 0 1) with hV0def
    have hV0 : IsOpen V0 := hV'o.prod (isOpen_ball.prod isOpen_ball)
    set B : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin c₁.dim) × EuclideanSpace ℝ (Fin c₁.dim) ×
          EuclideanSpace ℝ (Fin c₁.dim) :=
      fun q => (Θ q.1, lam⁻¹ • fderiv ℝ Θ q.1 q.2.1, lam⁻¹ • fderiv ℝ Θ q.1 q.2.2) with hBdef
    have hΘO : ContDiffOn ℝ ∞ Θ O := hΘ.mono (subset_closure.trans hOS)
    have hDO : ContDiffOn ℝ ∞ (fun z => fderiv ℝ Θ z) O :=
      (hΘ.fderiv_of_isOpen hSo (by simp)).mono (subset_closure.trans hOS)
    have hfst : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) => q.1) U0 := contDiffOn_fst
    have hmfst : MapsTo (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) => q.1) U0 O := fun q hq => hq.1
    have hBc : ContDiffOn ℝ ∞ B U0 := by
      have hD1 := hDO.comp hfst hmfst
      refine (hΘO.comp hfst hmfst).prodMk (ContDiffOn.prodMk ?_ ?_)
      · exact (hD1.clm_apply (contDiff_fst.comp contDiff_snd).contDiffOn).const_smul _
      · exact (hD1.clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn).const_smul _
    have hBmap : MapsTo B U0 V0 := by
      rintro ⟨z, v, v'⟩ ⟨hz, hv, hv'⟩
      exact ⟨hΘV' z (subset_closure hz), hsmall z (subset_closure hz) v hv,
        hsmall z (subset_closure hz) v' hv'⟩
    -- the coordinate metrics of `F_k = D.map_k ∘ c₁(·, t)` on `V0`
    have hGconv : MapCInfConvergenceOnCompacts V0
        (fun k => rowSliceMetricCoord ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t))
          (fun y => D.map k (c₁.toSpaceTime (y, ⟨t, hs⟩))) c₁')
        (sliceMetricCoord (c₁.metric t) c₁') := by
      intro Q hQ hQV p'
      have hQ1 : IsCompact (Prod.fst '' Q) := hQ.image continuous_fst
      have hQ1t : Prod.fst '' Q ⊆ c₁'.target := by
        rintro _ ⟨q, hq, rfl⟩
        exact (hQV hq).1.1
      refine (D.slice_metric c₁ t hs c₁' hc₁' _ hQ1t hQ1 (fun z hz => ?_) p').mono_set ?_
      · obtain ⟨q, hq, rfl⟩ := hz
        exact D.domain_subset i0 (hQV hq).1.2
      · intro q hq
        exact ⟨⟨q, hq, rfl⟩, ball_subset_closedBall (hQV hq).2.1,
          ball_subset_closedBall (hQV hq).2.2⟩
    have hGsm : ∀ k, i0 ≤ k → ContMDiffOn (𝓡 c₁.dim) 𝓘(ℝ, E) ∞
        ((fun y => D.map k (c₁.toSpaceTime (y, ⟨t, hs⟩))) ∘ c₁'.symm) V' := fun k hk =>
      (D.slice_smooth c₁ k t hs).comp (hc₁symm.mono inter_subset_left) fun y hy =>
        D.domain_mono hk hy.2
    have hGconv' := (mapCInfConvergenceOnCompacts_shift_iff V0 _ _ i0).mpr hGconv
    have hGc : ∀ k, ContDiffOn ℝ ∞
        (rowSliceMetricCoord
          ((Z (φ (κ (k + i0)))).S.base.metric ((Z (φ (κ (k + i0)))).T + t))
          (fun y => D.map (k + i0) (c₁.toSpaceTime (y, ⟨t, hs⟩))) c₁') V0 := fun k =>
      (rowSliceMetricCoord_contDiffOn _ _ c₁' hV'o (hGsm (k + i0) (by omega))).mono
        (prod_mono subset_rfl (subset_univ _))
    have hGinfc : ContDiffOn ℝ ∞ (sliceMetricCoord (c₁.metric t) c₁') V0 :=
      (sliceMetricCoord_contDiffOn (c₁.metric t) hc₁').mono
        (prod_mono inter_subset_left (subset_univ _))
    have hcomp := hGconv'.precomp hU0 hV0 hBc hBmap hGc hGinfc
    have h4 := mapCInfConvergenceOnCompacts_const_mul hU0 hcomp
      (Eventually.of_forall fun k => (hGc k).comp hBc hBmap) (hGinfc.comp hBc hBmap)
      (lam * lam)
    -- the identification with the coordinate metrics of `D.map_k ∘ ι` and of `g`
    have h5 : MapCInfConvergenceOnCompacts U0
        (fun k => rowSliceMetricCoord
          ((Z (φ (κ (k + i0)))).S.base.metric ((Z (φ (κ (k + i0)))).T + t))
          (fun x => D.map (k + i0) (ι x)) c)
        (sliceMetricCoord g c) := by
      refine h4.congr_eventually hU0 (Eventually.of_forall fun k => ?_) ?_
      · rintro ⟨z, v, v'⟩ ⟨hz, hv, hv'⟩
        have hzS' : z ∈ S := hOS (subset_closure hz)
        have hΘz : Θ z ∈ V' := hΘV' z (subset_closure hz)
        have hidz : ∀ᶠ z' in 𝓝 z, D.map (k + i0) (ι (c.symm z')) =
            D.map (k + i0) (c₁.toSpaceTime (c₁'.symm (Θ z'), ⟨t, hs⟩)) := by
          filter_upwards [hSo.mem_nhds hzS'] with z' hz'
          exact congrArg (D.map (k + i0)) (hιΘ z' hz')
        have hce := rowSliceMetricCoord_eq_comp_chart
          ((Z (φ (κ (k + i0)))).S.base.metric ((Z (φ (κ (k + i0)))).T + t))
          (fun x => D.map (k + i0) (ι x))
          (fun y => D.map (k + i0) (c₁.toSpaceTime (y, ⟨t, hs⟩))) c c₁' Θ v v' hidz
          (((hGsm (k + i0) (by omega)).contMDiffAt (hV'o.mem_nhds hΘz)).mdifferentiableAt
            (by simp))
          ((hΘ.contDiffAt (hSo.mem_nhds hzS')).differentiableAt (by simp))
        have hsc := rowSliceMetricCoord_smul_smul
          ((Z (φ (κ (k + i0)))).S.base.metric ((Z (φ (κ (k + i0)))).T + t))
          (fun y => D.map (k + i0) (c₁.toSpaceTime (y, ⟨t, hs⟩))) c₁' (Θ z)
          (lam⁻¹ • fderiv ℝ Θ z v) (lam⁻¹ • fderiv ℝ Θ z v') lam
        rw [smul_inv_smul₀ hlam.ne', smul_inv_smul₀ hlam.ne'] at hsc
        rw [hce, hsc]
      · rintro ⟨z, v, v'⟩ ⟨hz, -, -⟩
        have hzS' : z ∈ S := hOS (subset_closure hz)
        have hθm : MDifferentiableAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin c₁.dim)) θ (c.symm z) :=
          ((hθ _ hzS'.2).contMDiffAt (hWo.mem_nhds hzS'.2)).mdifferentiableAt (by simp)
        have hid := sliceMetricCoord_eq_of_isometric g (c₁.metric t) hc hc₁' θ hzS'.1 hθm
          (hVt (hθV hzS'.2)) (hiso _ hzS'.2) v v'
        have hsc := sliceMetricCoord_smul_smul (c₁.metric t) c₁' (Θ z)
          (lam⁻¹ • fderiv ℝ Θ z v) (lam⁻¹ • fderiv ℝ Θ z v') lam
        rw [smul_inv_smul₀ hlam.ne', smul_inv_smul₀ hlam.ne'] at hsc
        exact hid.trans hsc
    refine ⟨U0, hU0.mem_nhds ⟨hzO (mem_singleton z₀), hv₀, hw₀⟩, ?_⟩
    exact (mapCInfConvergenceOnCompacts_shift_iff U0
      (fun k => rowSliceMetricCoord ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t))
        (fun x => D.map k (ι x)) c) _ i0).mp h5
  exact MapCInfConvergenceOnCompacts.of_nhds hloc _
    (hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
    (prod_mono hKt (prod_mono (closedBall_subset_ball (by norm_num))
      (closedBall_subset_ball (by norm_num)))) p

/-! ## Function limits along a constant index sequence are exact identities

These record why the transfer clause of `CodimTwoSliceWindowLimitEmbedStatementGen` (and of
`CodimTwoSliceGlueIdentifyWindowStatementGen`), which quantifies over every `χ : ℕ → ℕ`, is
not a limit statement: for constant `χ` it asserts an identity at one fixed index. -/

/-- `C^∞` convergence of a constant sequence is equality. -/
theorem eqOn_of_mapCInfConvergenceOnCompacts_const {E' F' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {U : Set E'}
    {f f₀ : E' → F'} (h : MapCInfConvergenceOnCompacts U (fun _ => f) f₀) : EqOn f f₀ U := by
  intro z hz
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨k0, hk⟩ := h {z} isCompact_singleton (singleton_subset_iff.2 hz) 0 ε hε
  have h0 := hk k0 le_rfl 0 le_rfl z rfl
  rw [mapDerivNorm, norm_iteratedFDeriv_zero] at h0
  rw [dist_eq_norm]
  exact h0

/-- A function limit along a constant index sequence `k` is the exact identity
`Q_{φ k} ∘ L.chart k = q`. -/
theorem SliceConvergence.functionLimit_const_eq {Y : ℝ} {X : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (L : SliceConvergence X φ t g)
    {Q : ∀ i, (X i).M → ℝ} {k : ℕ} {q : N → ℝ} (h : L.FunctionLimit Q (fun _ => k) q)
    (x : N) : Q (φ k) (L.chart k x) = q x := by
  have hc : MapCInfConvergenceOnCompacts (chartAt (EuclideanSpace ℝ (Fin d)) x).target
      (fun _ z => Q (φ k) (L.chart k ((chartAt (EuclideanSpace ℝ (Fin d)) x).symm z)))
      (fun z => q ((chartAt (EuclideanSpace ℝ (Fin d)) x).symm z)) :=
    h.2 _ (chart_mem_atlas _ x)
  have he := eqOn_of_mapCInfConvergenceOnCompacts_const hc
    ((chartAt (EuclideanSpace ℝ (Fin d)) x).map_source (mem_chart_source _ x))
  simpa only [(chartAt (EuclideanSpace ℝ (Fin d)) x).left_inv (mem_chart_source _ x)] using he

end RicciFlow.Bamler.Structure
