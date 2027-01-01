/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartLocalChildren
import RicciFlow.Bamler.Structure.Thm1550RowTransplantRegularityProof
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalPullback
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalIsometry
import DifferentialGeometry.Topology.Embedding.CrossModelLinearOCX

/-! # Theorem 15.50 (iv): the row Laplacian identity in a chart, over its children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383.

`Thm1550RowSliceChartLaplacianIdentityStatement` (`Thm1550RowSliceChartLocalChildren.lean`)
is proved here over one open generic child. Write `χ_j = ψ_j ∘ c'⁻¹ : ℝ^{dim c} → M_j`.

* (a) *Model change, proved* (`rlapid_laplacian_localPull_cross`): the Laplacian commutes with
  a local diffeomorphism between manifolds over *different* models, for the local pullback
  metric `localPullMetric`. This is the `ℝ^{dim c} ≃ E` transport: no `dim_eq` cast is needed,
  since `χ_j` is a local diffeomorphism from the model `𝓡 (dim c)` to the model `𝓘(ℝ, E)`.
* (b) *Open, generic* (`RlapidEuclidOpenLaplacianStatement`): on an open `O ⊆ ℝᵈ` with a
  metric `g`, the Laplacian in the standard coordinates is `rsclLap(G, ∂G, ∂F, ∂²F)`,
  `G_ab = g(e_a, e_b)`.
* (c) *Row instance, proved* (`rlapidRowChartLocalDiffeo`): on an open `W ⊇ K`, eventually
  `χ_j` is a local diffeomorphism at every point (`thm1550RTR_eventually_embedding` and the
  chart `c'⁻¹` as a partial diffeomorphism).

The assembly (`rlapid_map_laplacian`): restrict `χ_j` to `O = W`, pull `g_j` back by (a),
and read the result in standard coordinates by (b); `y_j(T_j + s)` is smooth once `T_j + s` is
in the splitting band.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## (a) The Laplacian under a cross-model local pullback (proved) -/

section CrossPull

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {G₁ : Type*} [TopologicalSpace G₁] {J₁ : ModelWithCorners ℝ F₁ G₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace G₁ N₁] [IsManifold J₁ ∞ N₁]
  [SigmaCompactSpace M₁] [T2Space M₁] [SigmaCompactSpace N₁] [T2Space N₁]
  [I₁.Boundaryless] [J₁.Boundaryless]

private theorem rlapid_laplacian_localPull_smooth
    (g : SmoothRiemannianMetric J₁ N₁) (Phi : M₁ → N₁)
    (hPhi : IsLocalDiffeomorph I₁ J₁ ∞ Phi) (f : C^∞⟮J₁, N₁; ℝ⟯) (x : M₁) :
    laplacian (LeviCivita (localPullMetric (I := I₁) (J := J₁) g Phi hPhi))
        (localPullMetric (I := I₁) (J := J₁) g Phi hPhi) (f ∘ Phi) x =
      laplacian (LeviCivita g) g f (Phi x) := by
  classical
  obtain ⟨B, hB⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis
    (I := J₁) g (Phi x)
  let A : TangentSpace I₁ x ≃L[ℝ] TangentSpace J₁ (Phi x) :=
    hPhi.mfderivToContinuousLinearEquiv (by simp) x
  let b := B.map A.symm.toLinearEquiv
  have hA (v : TangentSpace I₁ x) : A v = mfderiv I₁ J₁ Phi x v :=
    congrArg (fun L : TangentSpace I₁ x →L[ℝ] TangentSpace J₁ (Phi x) => L v)
      (hPhi.mfderivToContinuousLinearEquiv_coe (x := x) (by simp))
  have hb_push (j) : mfderiv I₁ J₁ Phi x (b j) = B j := by
    rw [← hA]
    change A (A.symm (B j)) = B j
    exact A.apply_symm_apply _
  have hb : ∀ j k, (localPullMetric (I := I₁) (J := J₁) g Phi hPhi).inner x (b j) (b k) =
      if j = k then (1 : ℝ) else 0 := by
    intro j k
    rw [localPullMetric_inner, hb_push, hb_push]
    exact hB j k
  rw [laplacian_eq_sum_hessFun (localPullMetric (I := I₁) (J := J₁) g Phi hPhi) (f ∘ Phi)
    (f.contMDiff.comp hPhi.contMDiff) x b hb,
    laplacian_eq_sum_hessFun g f f.contMDiff (Phi x) B hB]
  apply Finset.sum_congr rfl
  intro j _
  rw [hessFun_localPull (I := I₁) (J := J₁) g Phi hPhi f x (b j) (b j)]
  simp only [hb_push]

/-- **(a) The Laplacian under a local diffeomorphism between different models.** For the local
pullback metric `Φ^* g` of a local diffeomorphism `Φ : M → N` (models `I`, `J`), and `f`
smooth near `Φ x`, `Δ_{Φ^* g}(f ∘ Φ)(x) = Δ_g f(Φ x)`. -/
theorem rlapid_laplacian_localPull_cross
    (g : SmoothRiemannianMetric J₁ N₁) (Phi : M₁ → N₁)
    (hPhi : IsLocalDiffeomorph I₁ J₁ ∞ Phi)
    {f : N₁ → ℝ} {U : Set N₁} (hU : IsOpen U)
    (hf : ContMDiffOn J₁ 𝓘(ℝ, ℝ) ∞ f U) (x : M₁) (hx : Phi x ∈ U) :
    laplacian (LeviCivita (localPullMetric (I := I₁) (J := J₁) g Phi hPhi))
        (localPullMetric (I := I₁) (J := J₁) g Phi hPhi) (f ∘ Phi) x =
      laplacian (LeviCivita g) g f (Phi x) := by
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  have hfx : ContMDiffAt J₁ 𝓘(ℝ, ℝ) ∞ f (Phi x) := hf.contMDiffAt (hU.mem_nhds hx)
  have hcomp : (F ∘ Phi) =ᶠ[𝓝 x] (f ∘ Phi) :=
    hFf.comp_tendsto hPhi.contMDiff.continuous.continuousAt
  calc
    laplacian (LeviCivita (localPullMetric (I := I₁) (J := J₁) g Phi hPhi))
        (localPullMetric (I := I₁) (J := J₁) g Phi hPhi) (f ∘ Phi) x =
        laplacian (LeviCivita (localPullMetric (I := I₁) (J := J₁) g Phi hPhi))
          (localPullMetric (I := I₁) (J := J₁) g Phi hPhi) (F ∘ Phi) x :=
      (laplacian_congr_of_eventuallyEq
        (LeviCivita (localPullMetric (I := I₁) (J := J₁) g Phi hPhi))
        (localPullMetric (I := I₁) (J := J₁) g Phi hPhi)
        (hF.contMDiffAt.comp x hPhi.contMDiff.contMDiffAt)
        (hfx.comp x hPhi.contMDiff.contMDiffAt) hcomp).symm
    _ = laplacian (LeviCivita g) g F (Phi x) :=
      rlapid_laplacian_localPull_smooth g Phi hPhi ⟨F, hF⟩ x
    _ = laplacian (LeviCivita g) g f (Phi x) :=
      laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt hfx hFf

end CrossPull

/-! ## (b) The Laplacian in standard coordinates on an open subset of `ℝᵈ` (open child) -/

/-- **Generic child (b): Voss–Weyl in standard coordinates.** On an open `O ⊆ ℝᵈ` with a
Riemannian metric `g`, for `F` smooth on `O` and `G(z)_ab = g_z(e_a, e_b)` on `O`,
`Δ_g (F|_O)(z) = rsclLap(G(z), ∂G(z), ∂F(z), ∂²F(z)) = G^{ab}(∂_a∂_b F - Γ^m_ab ∂_m F)`.

*Route.* At `z ∈ O` the chart `chartAt ℝᵈ ⟨z, _⟩` of `O` is the inclusion, so
`laplacian_eq_chart_nondivergence` (or `laplacian_eq_chartVossWeyl_of_contMDiffOn` after
`exists_smooth_germ`) gives the nondivergence form in the basis `chartModelBasis ℝᵈ`, indexed by
`Fin (finrank ℝ ℝᵈ)`. Transport it to the standard basis `rsclE` and to `Fin d`
(`finrank_euclideanSpace_fin`): the expression `G^{ab}(H_ab - Γ^m_ab β_m)` is invariant under a
linear change of coordinates (`G ↦ PᵀGP`, `H ↦ PᵀHP`, `β ↦ Pᵀβ`, and `Γ` transforms as a
`(1,2)`-tensor since `P` is constant); identify `chartChristoffel` with `rsclChristoffel` via
the Koszul formula. About 220 lines.

*Refute note.* `d = 1`, `O = (0, ∞)`, `g = x⁻² dx²`, `F = x`: `G = x⁻²`, `∂G = -2x⁻³`,
`Γ = ½ G⁻¹ ∂G = -x⁻¹`, so `rsclLap = x²(0 + x⁻¹) = x`; intrinsically `t = log x`, `F = eᵗ`,
`ΔF = eᵗ = x`. Verdict: true. -/
def RlapidEuclidOpenLaplacianStatement : Prop :=
  ∀ {d : ℕ} (O : Opens (EuclideanSpace ℝ (Fin d))) [SigmaCompactSpace O]
    (g : SmoothRiemannianMetric (𝓡 d) O) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ),
    ContDiffOn ℝ ∞ F O →
    (∀ z (hz : z ∈ O) (a b : Fin d), G z a b = g.inner ⟨z, hz⟩ (rsclE a) (rsclE b)) →
    ∀ z (hz : z ∈ O),
      laplacian (LeviCivita g) g (F ∘ Subtype.val) ⟨z, hz⟩ =
        rsclLap (G z) (rsclDG G z) (rsclD1 F z) (rsclD2 F z)

/-! ## The generic map identity over (a) and (b) -/

section MapIdentity

variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace F₂ N₂] [IsManifold 𝓘(ℝ, F₂) ∞ N₂]
  [SigmaCompactSpace N₂] [T2Space N₂]

/-- **The Laplacian through a local diffeomorphism `χ : ℝᵈ → N`.** If `χ` is a local
diffeomorphism at every point of an open `W`, then for `z ∈ W` and smooth `f`,
`Δ_h f(χ z) = rsclLap(G, ∂G, ∂(f ∘ χ), ∂²(f ∘ χ))(z)`, `G_ab = h(dχ e_a, dχ e_b)`. -/
theorem rlapid_map_laplacian (hb : RlapidEuclidOpenLaplacianStatement) {d : ℕ}
    (h : SmoothRiemannianMetric 𝓘(ℝ, F₂) N₂) (χ : EuclideanSpace ℝ (Fin d) → N₂)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W)
    (hχ : ∀ z ∈ W, IsLocalDiffeomorphAt (𝓡 d) 𝓘(ℝ, F₂) ∞ χ z)
    {f : N₂ → ℝ} (hf : ContMDiff 𝓘(ℝ, F₂) 𝓘(ℝ, ℝ) ∞ f) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ W) :
    laplacian (LeviCivita h) h f (χ z) =
      rsclLap (fun a b => h.inner (χ z) (mfderiv (𝓡 d) 𝓘(ℝ, F₂) χ z (rsclE a))
          (mfderiv (𝓡 d) 𝓘(ℝ, F₂) χ z (rsclE b)))
        (rsclDG (fun z' a b => h.inner (χ z') (mfderiv (𝓡 d) 𝓘(ℝ, F₂) χ z' (rsclE a))
          (mfderiv (𝓡 d) 𝓘(ℝ, F₂) χ z' (rsclE b))) z)
        (rsclD1 (f ∘ χ) z) (rsclD2 (f ∘ χ) z) := by
  let O : Opens (EuclideanSpace ℝ (Fin d)) := ⟨W, hW⟩
  let _ : SigmaCompactSpace O :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 d) hW)
  let PhiO : O → N₂ := fun w => χ (w : EuclideanSpace ℝ (Fin d))
  have hPhiO : IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, F₂) ∞ PhiO :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open O (fun w => hχ w w.2)
  have hD (w : O) (v : TangentSpace (𝓡 d) w) :
      mfderiv (𝓡 d) 𝓘(ℝ, F₂) PhiO w v =
        mfderiv (𝓡 d) 𝓘(ℝ, F₂) χ (w : EuclideanSpace ℝ (Fin d)) v := by
    have hc := mfderiv_comp_apply w ((hχ w w.2).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓡 d) (U := O) (n := ∞)).mdifferentiable (by simp) w) v
    have hi : mfderiv (𝓡 d) (𝓡 d) (fun w' : O => (w' : EuclideanSpace ℝ (Fin d))) w v = v :=
      mfderiv_subtype_val_apply (I := 𝓡 d) O w v
    exact hc.trans (congrArg (mfderiv (𝓡 d) 𝓘(ℝ, F₂) χ (w : EuclideanSpace ℝ (Fin d))) hi)
  have hχsm : ContMDiffOn (𝓡 d) 𝓘(ℝ, F₂) ∞ χ W := fun w hw =>
    (hχ w hw).contMDiffAt.contMDiffWithinAt
  have hF : ContDiffOn ℝ ∞ (f ∘ χ) O :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn hχsm)
  let zO : O := ⟨z, hz⟩
  have h1 := rlapid_laplacian_localPull_cross h PhiO hPhiO isOpen_univ hf.contMDiffOn zO
    (mem_univ _)
  have h2 := hb O (localPullMetric (I := 𝓡 d) (J := 𝓘(ℝ, F₂)) h PhiO hPhiO) (f ∘ χ)
    (fun z' a b => h.inner (χ z') (mfderiv (𝓡 d) 𝓘(ℝ, F₂) χ z' (rsclE a))
      (mfderiv (𝓡 d) 𝓘(ℝ, F₂) χ z' (rsclE b))) hF
    (fun z' hz' a b => by
      have e := localPullMetric_inner (I := 𝓡 d) (J := 𝓘(ℝ, F₂)) h PhiO hPhiO ⟨z', hz'⟩
        (rsclE a) (rsclE b)
      refine Eq.trans ?_ e.symm
      exact congrArg₂ (fun v w => h.inner (χ z') v w) (hD ⟨z', hz'⟩ (rsclE a)).symm
        (hD ⟨z', hz'⟩ (rsclE b)).symm) z hz
  exact h1.symm.trans h2

end MapIdentity

/-! ## (c) The row instance: eventual local diffeomorphism near `K` (proved) -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Row child (c): `ψ_j ∘ c'⁻¹` is eventually a local diffeomorphism near `K`.** For a
compact `K ⊆ c'.target` there is an open `W ⊇ K` such that eventually `χ_j = ψ_j ∘ c'⁻¹` is a
local diffeomorphism `𝓡 (dim c) → 𝓘(ℝ, E)` at every point of `W`. -/
def RlapidRowChartLocalDiffeoStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
        (∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ thm1550Reg R.flow a) →
        ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        ∀ K ⊆ c'.target, IsCompact K →
          ∃ W : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen W ∧ K ⊆ W ∧
            ∀ᶠ j in atTop, ∀ z ∈ W,
              IsLocalDiffeomorphAt (𝓡 c.dim) 𝓘(ℝ, E) ∞ (thm1550SliceMap D j c hs ∘ c'.symm) z

/-- **(c), proved.** `thm1550RTR_eventually_embedding` on `c'⁻¹ K`, composed with `c'⁻¹`
viewed as a partial diffeomorphism (`chartPartialDiffeomorph_OCX`). -/
theorem rlapidRowChartLocalDiffeo : RlapidRowChartLocalDiffeoStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hS hI hIn hcompat D c s hs hpts c' hc' K hKt hK
  have hstar : ∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
    fun p => thm1550Reg_subset_limitRowStar (limitRowRegularStar E) hlim hZ hS hI hIn hcompat
      (hpts p)
  have hK' : IsCompact (c'.symm '' K) := hK.image_of_continuousOn (c'.continuousOn_symm.mono hKt)
  obtain ⟨V, hV, hKV, hev⟩ := thm1550RTR_eventually_embedding D c hs hstar hK'
  refine ⟨c'.target ∩ c'.symm ⁻¹' V, c'.isOpen_inter_preimage_symm hV,
    fun z hz => ⟨hKt hz, hKV ⟨z, hz, rfl⟩⟩, ?_⟩
  filter_upwards [hev] with j hj z hz
  let Φ := Manifold.chartPartialDiffeomorph_OCX (I := 𝓡 c.dim) c'
    (IsManifold.subset_maximalAtlas hc')
  have h1 : IsLocalDiffeomorphAt (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm z :=
    ⟨Φ.symm, hz.1, fun _ _ => rfl⟩
  exact IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, E)) (hf := h1) (hg := hj.2.2.1 _ hz.2)

/-! ## The statement over the children -/

private theorem rlapid_eventually_mem_band {Y : ℝ} {X : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) {t : ℝ} (ht : t < 0) :
    ∀ᶠ i in atTop, (X i).T + t ∈
      Icc (splittingStart (X i).T (X i).tolerance 1) (splittingEnd (X i).T (X i).tolerance 1) := by
  have hnt : 0 < -t := neg_pos.mpr ht
  filter_upwards [hlim.eventually (ge_mem_nhds hnt),
    hlim.eventually (ge_mem_nhds (inv_pos.mpr hnt))] with i h1 h2
  have hε := (X i).tolerance_mem.1
  have h3 : -t ≤ (X i).tolerance⁻¹ := (le_inv_comm₀ hε hnt).mp h2
  simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Icc]
  constructor <;> linarith

/-- **`Thm1550RowSliceChartLaplacianIdentityStatement` over its children**: for `z ∈ K ⊆ W`,
`rlapid_map_laplacian` with `χ_j = ψ_j ∘ c'⁻¹` (child (c)) and `f = y_j(T_j + s)`, smooth once
`T_j + s` lies in the splitting band (`s < 0` from `thm1550Reg`). -/
theorem thm1550RowSliceChartLaplacianIdentity_of_children {k : ℕ}
    (hb : RlapidEuclidOpenLaplacianStatement)
    (hc : RlapidRowChartLocalDiffeoStatement.{u} E) :
    Thm1550RowSliceChartLaplacianIdentityStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M _ hS hI hIn hcompat D ξ hξ c s hs hpts l c' hc' K hKt hK
  rcases K.eq_empty_or_nonempty with hK0 | ⟨z₀, hz₀⟩
  · exact Eventually.of_forall fun _ z hz => absurd hz (by simp [hK0])
  have hs0 : s < 0 := (hpts (c'.symm z₀)).2.2
  obtain ⟨W, hW, hKW, hev⟩ := hc Y Z hlim φ R C hZ a M hS hI hIn hcompat D c s hs hpts c' hc'
    K hKt hK
  have hmono : StrictMono (φ ∘ ξ) := hZ.1.comp hξ
  have hband := hmono.tendsto_atTop.eventually (rlapid_eventually_mem_band hlim hs0)
  filter_upwards [hξ.tendsto_atTop.eventually hev, hband] with j hj hbj z hz
  have hysm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y (φ (ξ j)) l ((Z (φ (ξ j))).T + s)) :=
    splitting_component_contMDiff ((hy (φ (ξ j))).smooth l) hbj
  exact rlapid_map_laplacian hb ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s))
    (thm1550SliceMap D (ξ j) c hs ∘ c'.symm) hW hj hysm (hKW hz)

/-- **The statement over the single open generic child (b)**, with (a) and (c) proved. -/
theorem thm1550RowSliceChartLaplacianIdentity_of_euclid {k : ℕ}
    (hb : RlapidEuclidOpenLaplacianStatement) :
    Thm1550RowSliceChartLaplacianIdentityStatement.{u} E k :=
  thm1550RowSliceChartLaplacianIdentity_of_children hb rlapidRowChartLocalDiffeo

end RicciFlow.Bamler.Structure
