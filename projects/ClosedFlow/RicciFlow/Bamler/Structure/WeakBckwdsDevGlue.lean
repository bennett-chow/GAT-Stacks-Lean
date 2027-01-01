/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChildren

/-! # Gluing developments: `WeakBckwdsDevGlueStatement` over local rigidity

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7297 ("uniqueness of isometric
embeddings into `ℝⁿ` up to Euclidean motions"). Child (4) of
`weakBckwdsFlatDevelopmentWA_of_children` (`WeakBckwdsDevChildren.lean`).

The parent `WeakBckwdsDevGlueStatement` is closed here over one open child,
`WeakBckwdsDevLocalRigidityStatement` (local `1`-jet rigidity of smooth local isometries
into `ℝⁿ`). The other steps are proved:

* `weakBckwdsDev_eqOn_of_jet`: `1`-jet rigidity on a connected open set, from the local
  child by an open–closed argument;
* `weakBckwdsDev_exists_admissible`: every point of a connected open `S` lies, together with
  `x₀`, in a connected open set with compact closure in `S`;
* `weakBckwdsDev_normalize`: a Euclidean motion matches the `1`-jet at `x₀` of a development
  with that of a reference development;
* `weakBckwdsDevGlue_of_localRigidity`: the gluing. No exhaustion is needed: the union of two
  admissible sets through `x₀` is admissible, so normalized developments agree on overlaps.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (4a): local `1`-jet rigidity of developments.** If `G` and `G'` are smooth local
isometries of an open set `V` of a Riemannian `n`-manifold into `ℝⁿ`, then every `p ∈ V` has
a neighbourhood `U` such that, if `G` and `G'` have the same value and differential at one
point of `U`, they agree on `U`.

*Why true.* `dG(p)` is an isometry for the positive definite `g(p)`, hence injective, hence
invertible (dimension `n`). By the inverse function theorem take `U` a connected open
neighbourhood of `p` in `V` mapped by `G` diffeomorphically onto an open ball `B`. Then
`h = G' ∘ (G|_U)⁻¹ : B → ℝⁿ` is smooth with orthogonal differential, because `dG` and `dG'`
induce the same metric `g`. Such an `h` is affine on the connected `B`: differentiating
`⟪∂ᵤh, ∂ᵥh⟫ = ⟪u, v⟫` gives a trilinear form `⟪∂²_{w u}h, ∂ᵥh⟫`, symmetric in `(w, u)`
and antisymmetric in `(u, v)`, hence zero, so `D²h = 0`. Equal `1`-jets at `q ∈ U` give
`h` the identity `1`-jet at `G q`, so `h = id` on `B` and `G' = G` on `U`. -/
def WeakBckwdsDevLocalRigidityStatement : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (g : SmoothRiemannianMetric (𝓡 n) M) (V : Set M), IsOpen V →
  ∀ G G' : M → EuclideanSpace ℝ (Fin n), WeakBckwdsDevIsFlatChartOn g V G →
    WeakBckwdsDevIsFlatChartOn g V G' → ∀ p ∈ V, ∃ U ∈ 𝓝 p, ∀ q ∈ U, G q = G' q →
      @Eq (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G q)
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G' q) → EqOn G G' U

section Glue

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- A development restricts to a smaller set. -/
theorem WeakBckwdsDevIsFlatChartOn.mono [IsManifold (𝓡 n) ∞ M]
    {g : SmoothRiemannianMetric (𝓡 n) M} {V U : Set M} {G : M → EuclideanSpace ℝ (Fin n)}
    (h : WeakBckwdsDevIsFlatChartOn g V G) (hUV : U ⊆ V) : WeakBckwdsDevIsFlatChartOn g U G :=
  ⟨h.1.mono hUV, fun x hx => h.2 x (hUV hx)⟩

/-- **`1`-jet rigidity on a connected open set**, from local rigidity: the set of points near
which `G = G'` is open, contains `x₀`, and is relatively closed in `V`. -/
theorem weakBckwdsDev_eqOn_of_jet [IsManifold (𝓡 n) ∞ M]
    (hL : WeakBckwdsDevLocalRigidityStatement.{u}) (g : SmoothRiemannianMetric (𝓡 n) M)
    {V : Set M} (hV : IsOpen V) (hVc : IsPreconnected V) {G G' : M → EuclideanSpace ℝ (Fin n)}
    (hG : WeakBckwdsDevIsFlatChartOn g V G) (hG' : WeakBckwdsDevIsFlatChartOn g V G')
    {x₀ : M} (hx₀ : x₀ ∈ V) (h0 : G x₀ = G' x₀)
    (h1 : @Eq (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G x₀)
      (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G' x₀)) :
    EqOn G G' V := by
  let u : Set M := V ∩ {q | G =ᶠ[𝓝 q] G'}
  have hu : IsOpen u := by
    refine isOpen_iff_mem_nhds.2 fun q hq => ?_
    filter_upwards [hV.mem_nhds hq.1, hq.2.eventually_nhds] with r hr hr'
    exact ⟨hr, hr'⟩
  have hjet : ∀ r ∈ u, G r = G' r ∧
      @Eq (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G r)
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G' r) := by
    intro r hr
    have hd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G' r :=
      (hG'.1.contMDiffAt (hV.mem_nhds hr.1)).mdifferentiableAt (by simp)
    exact ⟨hr.2.eq_of_nhds, (hd.hasMFDerivAt.congr_of_eventuallyEq_abuse hr.2).mfderiv⟩
  have hx₀u : x₀ ∈ u := by
    obtain ⟨U, hU, hEq⟩ := hL n M g V hV G G' hG hG' x₀ hx₀
    exact ⟨hx₀, eventuallyEq_of_mem hU (hEq x₀ (mem_of_mem_nhds hU) h0 h1)⟩
  have hsub : V ⊆ u := by
    refine hVc.subset_of_closure_inter_subset hu ⟨x₀, hx₀, hx₀u⟩ ?_
    rintro q ⟨hq, hqV⟩
    obtain ⟨U, hU, hEq⟩ := hL n M g V hV G G' hG hG' q hqV
    obtain ⟨r, hrU, hru⟩ := mem_closure_iff_nhds.1 hq U hU
    obtain ⟨hr0, hr1⟩ := hjet r hru
    exact ⟨hqV, eventuallyEq_of_mem hU (hEq r hrU hr0 hr1)⟩
  exact fun q hq => (hsub hq).2.eq_of_nhds

/-- **Admissible neighbourhoods.** In a Hausdorff manifold, every point `x` of a connected
open `S ∋ x₀` lies, with `x₀`, in a connected open set with compact closure inside `S`: a
path from `x₀` to `x` in `S`, an open set with compact closure between it and `S`, and the
component of that set through `x₀`. -/
theorem weakBckwdsDev_exists_admissible {H X : Type*} [TopologicalSpace H]
    [LocallyCompactSpace H] [LocallyPathConnectedSpace H] [TopologicalSpace X]
    [ChartedSpace H X] [T2Space X] {S : Set X} (hS : IsOpen S)
    (hSc : IsPreconnected S) {x₀ x : X} (hx₀ : x₀ ∈ S) (hx : x ∈ S) :
    ∃ V : Set X, IsOpen V ∧ IsPreconnected V ∧ x₀ ∈ V ∧ x ∈ V ∧ IsCompact (closure V) ∧
      closure V ⊆ S := by
  have := ChartedSpace.locallyCompactSpace H X
  have := ChartedSpace.locallyPathConnectedSpace H X
  have hpc : IsPathConnected S := hS.isConnected_iff_isPathConnected.1 ⟨⟨x₀, hx₀⟩, hSc⟩
  have hj := hpc.joinedIn x₀ hx₀ x hx
  let γ := hj.somePath
  have hKc : IsCompact (range γ) := isCompact_range γ.continuous
  have hKS : range γ ⊆ S := by
    rintro _ ⟨t, rfl⟩
    exact hj.somePath_mem t
  have hx₀K : x₀ ∈ range γ := ⟨0, γ.source⟩
  have hxK : x ∈ range γ := ⟨1, γ.target⟩
  obtain ⟨W, hWo, hKW, hWS, hWc⟩ := exists_open_between_and_isCompact_closure hKc hS hKS
  have hKV : range γ ⊆ connectedComponentIn W x₀ :=
    (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn hx₀K hKW
  have hcl : closure (connectedComponentIn W x₀) ⊆ closure W :=
    closure_mono (connectedComponentIn_subset _ _)
  exact ⟨connectedComponentIn W x₀, hWo.connectedComponentIn, isPreconnected_connectedComponentIn,
    hKV hx₀K, hKV hxK, hWc.of_isClosed_subset isClosed_closure hcl, hcl.trans hWS⟩

/-- Two linear maps of `ℝⁿ` with the same Gram form differ by a linear isometry. -/
theorem weakBckwdsDev_exists_linearIsometry_comp
    (P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : ∀ v w, @inner ℝ _ _ (P v) (P w) = @inner ℝ _ _ (Q v) (Q w)) :
    ∃ L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), ∀ v, L (P v) = Q v := by
  have hnorm : ∀ v, ‖Q v‖ = ‖P v‖ := by
    intro v
    have hv := h v v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hv
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hv.symm
  let P' : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := P
  let Q' : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Q
  have hker : LinearMap.ker P' ≤ LinearMap.ker Q' := by
    intro v hv
    have hv' : P v = 0 := hv
    change Q v = 0
    rw [← norm_eq_zero, hnorm v, hv', norm_zero]
  let φ₀ : LinearMap.range P' →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Submodule.liftQ _ Q' hker) ∘ₗ P'.quotKerEquivRange.symm.toLinearMap
  have hφ₀ : ∀ v, φ₀ ⟨P' v, LinearMap.mem_range_self P' v⟩ = Q v := by
    intro v
    simp only [φ₀, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
    rfl
  let φ : LinearMap.range P' →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := φ₀
      norm_map' := by
        rintro ⟨_, v, rfl⟩
        rw [← Submodule.norm_coe, hφ₀ v]
        exact hnorm v }
  refine ⟨φ.extend, fun v => ?_⟩
  have := φ.extend_apply ⟨P' v, LinearMap.mem_range_self P' v⟩
  exact this.trans (hφ₀ v)

/-- **Normalization.** A development `G` of an open `V ∋ x₀`, composed with a Euclidean
motion, matches the `1`-jet at `x₀` of a reference development `G₀` of an open `V₀ ∋ x₀`. -/
theorem weakBckwdsDev_normalize [IsManifold (𝓡 n) ∞ M] (g : SmoothRiemannianMetric (𝓡 n) M)
    {V V₀ : Set M} (hV : IsOpen V) {G G₀ : M → EuclideanSpace ℝ (Fin n)}
    (hG : WeakBckwdsDevIsFlatChartOn g V G) (hG₀ : WeakBckwdsDevIsFlatChartOn g V₀ G₀)
    {x₀ : M} (hx : x₀ ∈ V) (hx₀ : x₀ ∈ V₀) :
    ∃ H : M → EuclideanSpace ℝ (Fin n), WeakBckwdsDevIsFlatChartOn g V H ∧ H x₀ = G₀ x₀ ∧
      @Eq (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) H x₀)
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G₀ x₀) := by
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G x₀
  let Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G₀ x₀
  obtain ⟨L, hLPQ⟩ := weakBckwdsDev_exists_linearIsometry_comp P Q fun v w =>
    (hG.2 x₀ hx v w).trans (hG₀.2 x₀ hx₀ v w).symm
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := L.toContinuousLinearMap
  let c : EuclideanSpace ℝ (Fin n) := G₀ x₀ - L (G x₀)
  let a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => A z + c
  have ha : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ a :=
    contMDiff_iff_contDiff.2 (A.contDiff.add contDiff_const)
  have hder : ∀ y ∈ V, HasMFDerivAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (a ∘ G) y
      (A.comp (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G y)) := by
    intro y hy
    have hGy : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G y :=
      (hG.1.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp)
    have haG : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) a
        (G y) A := (A.hasFDerivAt.add_const c).hasMFDerivAt
    exact haG.comp y hGy.hasMFDerivAt
  refine ⟨a ∘ G, ⟨ha.comp_contMDiffOn hG.1, fun y hy v w => ?_⟩, ?_, ?_⟩
  · rw [(hder y hy).mfderiv]
    exact (L.inner_map_map _ _).trans (hG.2 y hy v w)
  · simp [a, c, A]
  · rw [(hder x₀ hx).mfderiv]
    exact ContinuousLinearMap.ext fun v => hLPQ v

/-- **`WeakBckwdsDevGlueStatement` over local rigidity.** Fix a reference development `G₀` of
an admissible set through `x₀` (connected, open, compact closure in `S`). For `x ∈ S` choose
an admissible `W x ∋ x₀, x` and a development normalized to the `1`-jet of `G₀` at `x₀`. Two
such developments agree on `W x ∩ W y`: both agree with the normalized development of the
admissible `W x ∪ W y` (`1`-jet rigidity). So `F y = H y y` equals `H x` near each `x`. -/
theorem weakBckwdsDevGlue_of_localRigidity (hL : WeakBckwdsDevLocalRigidityStatement.{u}) :
    WeakBckwdsDevGlueStatement.{u} := by
  intro n M _ _ _ _ _ g S hS hSc x₀ hx₀ hdev
  classical
  have hadm : ∀ x ∈ S, ∃ V : Set M, IsOpen V ∧ IsPreconnected V ∧ x₀ ∈ V ∧ x ∈ V ∧
      IsCompact (closure V) ∧ closure V ⊆ S := fun x hx =>
    weakBckwdsDev_exists_admissible (H := EuclideanSpace ℝ (Fin n)) hS hSc hx₀ hx
  choose! W hWo hWc hW₀ hWx hWk hWS using hadm
  obtain ⟨G₀, hG₀⟩ := hdev (W x₀) (hWo x₀ hx₀) (hWc x₀ hx₀) (hW₀ x₀ hx₀) (hWk x₀ hx₀)
    (hWS x₀ hx₀)
  have hnorm : ∀ V : Set M, IsOpen V → IsPreconnected V → x₀ ∈ V → IsCompact (closure V) →
      closure V ⊆ S → ∃ H : M → EuclideanSpace ℝ (Fin n), WeakBckwdsDevIsFlatChartOn g V H ∧
        H x₀ = G₀ x₀ ∧ @Eq (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
          (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) H x₀)
          (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G₀ x₀) := by
    intro V hVo hVc hV0 hVk hVS
    obtain ⟨G, hG⟩ := hdev V hVo hVc hV0 hVk hVS
    exact weakBckwdsDev_normalize g hVo hG hG₀ hV0 (hW₀ x₀ hx₀)
  choose! H hH using fun x (hx : x ∈ S) =>
    hnorm (W x) (hWo x hx) (hWc x hx) (hW₀ x hx) (hWk x hx) (hWS x hx)
  have hagree : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ W x, z ∈ W y → H x z = H y z := by
    intro x hx y hy z hzx hzy
    obtain ⟨K, hK, hK0, hK1⟩ := hnorm (W x ∪ W y) ((hWo x hx).union (hWo y hy))
      (IsPreconnected.union x₀ (hW₀ x hx) (hW₀ y hy) (hWc x hx) (hWc y hy))
      (Or.inl (hW₀ x hx))
      (by rw [closure_union]; exact (hWk x hx).union (hWk y hy))
      (by rw [closure_union]; exact union_subset (hWS x hx) (hWS y hy))
    have ex := weakBckwdsDev_eqOn_of_jet hL g (hWo x hx) (hWc x hx) (hH x hx).1
      (hK.mono subset_union_left) (hW₀ x hx) ((hH x hx).2.1.trans hK0.symm)
      ((hH x hx).2.2.trans hK1.symm)
    have ey := weakBckwdsDev_eqOn_of_jet hL g (hWo y hy) (hWc y hy) (hH y hy).1
      (hK.mono subset_union_right) (hW₀ y hy) ((hH y hy).2.1.trans hK0.symm)
      ((hH y hy).2.2.trans hK1.symm)
    exact (ex hzx).trans (ey hzy).symm
  have hloc : ∀ x ∈ S, (fun y => H y y) =ᶠ[𝓝 x] H x := by
    intro x hx
    filter_upwards [(hWo x hx).mem_nhds (hWx x hx), hS.mem_nhds hx] with y hy hyS
    exact (hagree x hx y hyS y hy (hWx y hyS)).symm
  refine ⟨fun y => H y y, fun x hx => ?_, fun x hx v w => ?_⟩
  · exact (((hH x hx).1.1.contMDiffAt ((hWo x hx).mem_nhds (hWx x hx))).congr_of_eventuallyEq
      (hloc x hx)).contMDiffWithinAt
  · have hd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (H x) x :=
      ((hH x hx).1.1.contMDiffAt ((hWo x hx).mem_nhds (hWx x hx))).mdifferentiableAt (by simp)
    rw [(hd.hasMFDerivAt.congr_of_eventuallyEq_abuse (hloc x hx)).mfderiv]
    exact (hH x hx).1.2 x (hWx x hx) v w

end Glue

end RicciFlow.Bamler.Structure
