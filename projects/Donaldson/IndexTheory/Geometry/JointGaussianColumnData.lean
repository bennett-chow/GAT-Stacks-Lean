import DifferentialGeometry.Geometry.Exponential.BranchTrivialization
import DifferentialGeometry.Geometry.Comparison.Volume.RadialTransport
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-! # Centre-uniform geometric data for the cut-off Gaussian column

This is the centre-uniform version, without coefficients, of the fixed-centre
data of `IndexTheory.Geometry.RadialGaussianColumnData`. For a diagonal inverse
branch `B` of the exponential map near `(c, c)` and an open set `D₀ ∋ (c, c)`
of pairs, `exists_jointGaussianColumnData` constructs

* an open neighbourhood `U` of `c` with compact closure, all of whose centres
  have a zero-containing fixed branch `B.fixed p`;
* one smooth compactly supported cutoff `χ`, equal to one near every centre in
  `closure U`, with the star-convex branch condition for every such centre and
  with `closure U ×ˢ tsupport χ ⊆ D₀`;
* a global energy `e p q`, jointly smooth for `p` in an open `U' ⊇ closure U`
  and all `q`, nonnegative, vanishing on the diagonal over `closure U`, and
  equal to the branch energy of `B.fixed p` on the support of `χ`;
* an open set `W` of pairs on which `χ` is locally one and `e` locally is the
  branch energy, a closed near-diagonal set `K₁ ⊆ W` and a closed off-diagonal
  set `K₂` covering `closure U ×ˢ univ`, with a positive lower bound of `e` on
  the part of `K₂` over `closure U`.

The construction mirrors the data part of the scalar joint theorem
`DiagonalInverseBranch.exists_cutoffHeatParametrix_residual_le_rpow` of the
pinned library. No heat coefficient and no estimate is involved.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology

namespace IndexTheory

section Interpolation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem contMDiffOn_cutoff_interpolation_prod {ψ : M → ℝ} {f : M × M → ℝ}
    {V : Set M} {G : Set (M × M)} (hG : IsOpen G)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hs : V ×ˢ tsupport ψ ⊆ G)
    (hf : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ f G) :
    ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : M × M => ψ z.2 * f z + (1 - ψ z.2)) (V ×ˢ univ) := by
  have hψ2 : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z : M × M => ψ z.2) :=
    hψ.comp contMDiff_snd
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  have hmul : ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z : M × M => ψ z.2 * f z) z := by
    by_cases hq : z.2 ∈ tsupport ψ
    · exact hψ2.contMDiffAt.mul
        (hf.contMDiffAt (hG.mem_nhds (hs (show z ∈ V ×ˢ tsupport ψ from ⟨hz.1, hq⟩))))
    · have hzero := notMem_tsupport_iff_eventuallyEq.mp hq
      have hzero' := (continuous_snd.tendsto z).eventually hzero
      have h0 : ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun _ : M × M => (0 : ℝ)) z :=
        contMDiffAt_const
      apply h0.congr_of_eventuallyEq
      filter_upwards [hzero'] with w hw
      change ψ w.2 = 0 at hw
      rw [hw, zero_mul]
  exact hmul.add (contMDiffAt_const.sub hψ2.contMDiffAt)

private theorem interpolation_nonneg {ψ f : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ ≤ 1) (hf : 0 ≤ f) :
    0 ≤ ψ * f + (1 - ψ) := by
  have hm := mul_nonneg h0 hf
  linarith

private theorem interpolation_pos {ψ f : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ ≤ 1) (hf : 0 < f) :
    0 < ψ * f + (1 - ψ) := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h]
    linarith
  · have hm := mul_nonneg h0 hf.le
    linarith

end Interpolation

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem branchEnergy_nonneg
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (q : M) : 0 ≤ branchEnergy g B q := by
  change 0 ≤ (1 / 2 : ℝ) * g.inner p
    ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv q))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv q))
  apply mul_nonneg (by norm_num)
  by_cases hv : (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv q) = 0
  · simp only [hv, map_zero]; exact le_rfl
  · exact (g.pos p _ hv).le

private theorem branchEnergy_pos_of_ne
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {q : M} (hq : q ∈ B.dom) (hne : q ≠ p) :
    0 < branchEnergy g B q := by
  change 0 < (1 / 2 : ℝ) * g.inner p
    ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv q))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv q))
  apply mul_pos (by norm_num) (g.pos p _ ?_)
  intro hv
  have he := B.right_inv hq
  rw [hv, expMapIntrinsic_zero] at he
  exact hne he.symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiff_tangentEnergy (g : SmoothRiemannianMetric I M) :
    ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞
      (fun v : TangentBundle I M => (1 / 2 : ℝ) * g.inner v.proj v.snd v.snd) := by
  have hproj : ContMDiff I.tangent I ∞ (π E (TangentSpace I : M → Type _)) :=
    Bundle.contMDiff_proj (TangentSpace I)
  have hg := g.contMDiff.comp hproj
  have hv : ContMDiff I.tangent I.tangent ∞
      (fun v : TangentBundle I M => (⟨v.proj, v.snd⟩ : TangentBundle I M)) :=
    contMDiff_id
  have hi : ContMDiff I.tangent (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun v : TangentBundle I M => (⟨v.proj, g.inner v.proj v.snd v.snd⟩ :
        TotalSpace ℝ (Bundle.Trivial M ℝ))) :=
    ContMDiff.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (b := fun v : TangentBundle I M => v.proj) hg hv hv
  have hs : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞
      (fun v : TangentBundle I M => g.inner v.proj v.snd v.snd) := by
    intro v
    have h := hi v
    rw [Bundle.contMDiffAt_totalSpace] at h
    exact h.2
  exact contMDiff_const.mul hs

private theorem contMDiffOn_branchEnergy_fixed
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {c : M}
    (B : DiagonalInverseBranch g hEnorm c) :
    ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : M × M => branchEnergy g (B.fixed z.1) z.2) B.dom := by
  have he := (contMDiff_tangentEnergy g).comp_contMDiffOn B.inv_contMDiffOn
  apply he.congr
  intro z hz
  change (1 / 2 : ℝ) * g.inner z.1
      ((tangentSpaceModelContinuousLinearEquiv (I := I) z.1).symm ((B.fixed z.1).inv z.2))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) z.1).symm ((B.fixed z.1).inv z.2)) =
    (1 / 2 : ℝ) * g.inner (B.inv z).proj (B.inv z).snd (B.inv z).snd
  rw [B.proj_eq hz]
  rfl

/-- Centre-uniform geometric data for the cut-off Gaussian column near a
diagonal point `(c, c)`: a compact family of centres `closure U`, one cutoff
`χ`, a jointly smooth global energy `e` extending the branch energies, and a
near-diagonal / off-diagonal decomposition with a uniform energy gap. -/
theorem exists_jointGaussianColumnData
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {c : M}
    (B : DiagonalInverseBranch g hEnorm c) {D₀ : Set (M × M)} (hD₀ : IsOpen D₀)
    (hcD₀ : (c, c) ∈ D₀) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ IsCompact (closure U) ∧
      (∀ p ∈ closure U, (0 : E) ∈ (B.fixed p).hom.source) ∧
      ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
        (∀ p ∈ closure U, χ =ᶠ[𝓝 p] 1) ∧ range χ ⊆ Icc 0 1 ∧
        (∀ p ∈ closure U, ∀ q ∈ tsupport χ, ∃ S : Set E, IsOpen S ∧ StarConvex ℝ 0 S ∧
          S ⊆ (B.fixed p).hom.source ∧ q ∈ (B.fixed p).dom ∩ (B.fixed p).inv ⁻¹' S) ∧
        (∀ p ∈ closure U, ∀ q ∈ tsupport χ, (p, q) ∈ D₀) ∧
        ∃ (U' : Set M) (e : M → M → ℝ), IsOpen U' ∧ closure U ⊆ U' ∧
          ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (U' ×ˢ univ) ∧
          (∀ p ∈ U', ∀ q, 0 ≤ e p q) ∧ (∀ p ∈ closure U, e p p = 0) ∧
          (∀ p ∈ closure U, ∀ q ∈ tsupport χ, e p q = branchEnergy g (B.fixed p) q) ∧
          ∃ (W K₁ K₂ : Set (M × M)) (c₀ : ℝ), IsOpen W ∧ IsClosed K₁ ∧ K₁ ⊆ W ∧
            IsClosed K₂ ∧ closure U ×ˢ univ ⊆ K₁ ∪ K₂ ∧ (∀ p ∈ closure U, (p, p) ∈ K₁) ∧
            0 < c₀ ∧ (∀ z ∈ K₂, z.1 ∈ closure U → c₀ ≤ e z.1 z.2) ∧
            ∀ z ∈ W, z ∈ D₀ ∧ χ =ᶠ[𝓝 z.2] 1 ∧
              ∀ᶠ y in 𝓝 z.2, e z.1 y = branchEnergy g (B.fixed z.1) y := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨Vs, hVs, hcVs, hVsB, hstar⟩ := B.exists_starConvex_fixed_source_domain
  have hn : Vs ∩ D₀ ∈ 𝓝 (c, c) := (hVs.inter hD₀).mem_nhds ⟨hcVs, hcD₀⟩
  rw [nhds_prod_eq] at hn
  obtain ⟨S₁, hS₁, S₂, hS₂, hS⟩ := Filter.mem_prod_iff.mp hn
  obtain ⟨V₁, hV₁S, hV₁, hcV₁⟩ := mem_nhds_iff.mp hS₁
  obtain ⟨V₂, hV₂S, hV₂, hcV₂⟩ := mem_nhds_iff.mp hS₂
  let Z : Set M := (zeroSection E (TangentSpace I)) ⁻¹' B.hom.source
  have hZ : IsOpen Z := B.hom.open_source.preimage
    (Bundle.contMDiff_zeroSection (IB := I) (F := E) (n := ∞) ℝ (TangentSpace I)).continuous
  have hcZ : c ∈ Z := B.zero_mem
  let V := (V₁ ∩ V₂) ∩ Z
  have hV : IsOpen V := (hV₁.inter hV₂).inter hZ
  have hcV : c ∈ V := ⟨⟨hcV₁, hcV₂⟩, hcZ⟩
  have hVV : ∀ p ∈ V, ∀ q ∈ V, (p, q) ∈ Vs ∩ D₀ := fun p hp q hq =>
    hS (show (p, q) ∈ S₁ ×ˢ S₂ from ⟨hV₁S hp.1.1, hV₂S hq.1.2⟩)
  obtain ⟨L, hL, hcL, hLV⟩ := exists_compact_between isCompact_singleton hV
    (singleton_subset_iff.mpr hcV)
  have hcLi : c ∈ interior L := hcL (mem_singleton c)
  obtain ⟨χ, hχ, hcχ, hχone, hsχ, hrχ⟩ := DifferentialGeometry.Analysis.exists_mfd_bump
    (I := I) hL hV hLV
  have hLone : L ⊆ interior {y | χ y = 1} := by
    apply subset_interior_iff_mem_nhdsSet.mpr
    filter_upwards [hχone] with y hy
    simpa only [Pi.one_apply] using hy
  obtain ⟨ψ, hψ, -, hψone, hsψ, hrψ⟩ := DifferentialGeometry.Analysis.exists_mfd_bump
    (I := I) hcχ.isCompact hV hsχ
  have hψts : ∀ y ∈ tsupport χ, ψ y = 1 := fun y hy => by
    have h := hψone.self_of_nhdsSet hy
    simpa only [Pi.one_apply] using h
  have hψ01 : ∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1 := fun q => hrψ (mem_range_self q)
  obtain ⟨L₀, hL₀, hcL₀, hL₀L⟩ := exists_compact_between isCompact_singleton isOpen_interior
    (singleton_subset_iff.mpr hcLi)
  have hUL₀ : closure (interior L₀) ⊆ L₀ := closure_minimal interior_subset hL₀.isClosed
  have hULi : closure (interior L₀) ⊆ interior L := hUL₀.trans hL₀L
  have hUL : closure (interior L₀) ⊆ L := hULi.trans interior_subset
  have hUc : IsCompact (closure (interior L₀)) :=
    hL₀.of_isClosed_subset isClosed_closure hUL₀
  have hUV : closure (interior L₀) ⊆ V := hUL.trans hLV
  have hWsub : interior {y | χ y = 1} ⊆ {y | χ y = 1} := interior_subset
  have hW1 : ∀ q ∈ interior {y | χ y = 1}, χ q = 1 := fun q hq => hWsub hq
  have hWts : interior {y | χ y = 1} ⊆ tsupport χ := fun q hq =>
    subset_tsupport χ (by rw [Function.mem_support, hW1 q hq]; exact one_ne_zero)
  have hχW : ∀ q ∈ interior {y | χ y = 1}, χ =ᶠ[𝓝 q] 1 := fun q hq =>
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hq) fun y hy => by
      change χ y = 1
      exact hW1 y hy
  have hUts : closure (interior L₀) ⊆ tsupport χ := fun p hp => hWts (hLone (hUL hp))
  have hzero : ∀ p ∈ closure (interior L₀), (0 : E) ∈ (B.fixed p).hom.source :=
    fun p hp => (hUV hp).2
  have hsource : ∀ p ∈ closure (interior L₀), ∀ q ∈ tsupport χ, ∃ S : Set E, IsOpen S ∧
      StarConvex ℝ 0 S ∧ S ⊆ (B.fixed p).hom.source ∧
      q ∈ (B.fixed p).dom ∩ (B.fixed p).inv ⁻¹' S := fun p hp q hq => by
    have hpq : (p, q) ∈ Vs := (hVV p (hUV hp) q (hsχ hq)).1
    obtain ⟨S, hS', hstarS, hsub, hinv⟩ := hstar (p, q) hpq
    exact ⟨S, hS', hstarS, hsub, hVsB hpq, hinv⟩
  have hsm : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : M × M => ψ z.2 * branchEnergy g (B.fixed z.1) z.2 + (1 - ψ z.2))
      (V ×ˢ univ) :=
    contMDiffOn_cutoff_interpolation_prod (I := I) (V := V) (G := B.dom) B.hom.open_target hψ
      (fun z hz => hVsB (hVV z.1 hz.1 z.2 (hsψ hz.2)).1) (contMDiffOn_branchEnergy_fixed B)
  have he0 : ∀ p q, 0 ≤ ψ q * branchEnergy g (B.fixed p) q + (1 - ψ q) := fun p q =>
    interpolation_nonneg (hψ01 q).1 (hψ01 q).2 (branchEnergy_nonneg (B.fixed p) q)
  have hets : ∀ p, ∀ q ∈ tsupport χ,
      ψ q * branchEnergy g (B.fixed p) q + (1 - ψ q) = branchEnergy g (B.fixed p) q :=
    fun p q hq => by
      rw [hψts q hq]
      ring
  have hediag : ∀ p ∈ closure (interior L₀),
      ψ p * branchEnergy g (B.fixed p) p + (1 - ψ p) = 0 := fun p hp => by
    rw [hets p p (hUts hp)]
    exact branchEnergy_center (B.fixed p) (hzero p hp)
  have hepos : ∀ p ∈ closure (interior L₀), ∀ q, q ∉ interior L →
      0 < ψ q * branchEnergy g (B.fixed p) q + (1 - ψ q) := fun p hp q hq => by
    by_cases hqψ : q ∈ tsupport ψ
    · have hdom : q ∈ (B.fixed p).dom := hVsB (hVV p (hUV hp) q (hsψ hqψ)).1
      have hne : q ≠ p := fun h => hq (by rw [h]; exact hULi hp)
      exact interpolation_pos (hψ01 q).1 (hψ01 q).2
        (branchEnergy_pos_of_ne (B.fixed p) hdom hne)
    · rw [image_eq_zero_of_notMem_tsupport hqψ, zero_mul, zero_add, sub_zero]
      exact one_pos
  have hK₂c : IsCompact (closure (interior L₀) ×ˢ (interior L)ᶜ) :=
    hUc.prod isOpen_interior.isClosed_compl.isCompact
  obtain ⟨c₀, hc₀, hc₀le⟩ := hK₂c.exists_forall_le'
    (f := fun z : M × M => ψ z.2 * branchEnergy g (B.fixed z.1) z.2 + (1 - ψ z.2))
    (hsm.continuousOn.mono fun z hz => ⟨hUV hz.1, mem_univ _⟩)
    (a := 0) (fun z hz => hepos z.1 hz.1 z.2 hz.2)
  refine ⟨interior L₀, isOpen_interior, hcL₀ (mem_singleton c), hUc, hzero, χ, hχ, hcχ,
    fun p hp => hχW p (hLone (hUL hp)), hrχ, hsource,
    fun p hp q hq => (hVV p (hUV hp) q (hsχ hq)).2,
    V, fun p q => ψ q * branchEnergy g (B.fixed p) q + (1 - ψ q), hV, hUV, hsm,
    fun p _ q => he0 p q, hediag, fun p _ q hq => hets p q hq,
    V ×ˢ interior {y | χ y = 1}, closure (interior L₀) ×ˢ L, univ ×ˢ (interior L)ᶜ, c₀,
    hV.prod isOpen_interior, isClosed_closure.prod hL.isClosed, prod_mono hUV hLone,
    isClosed_univ.prod isOpen_interior.isClosed_compl, ?_, fun p hp => ⟨hp, hUL hp⟩, hc₀,
    fun z hz hzU => hc₀le z ⟨hzU, hz.2⟩, ?_⟩
  · intro z hz
    by_cases h : z.2 ∈ L
    · exact Or.inl ⟨hz.1, h⟩
    · exact Or.inr ⟨mem_univ _, fun hi => h (interior_subset hi)⟩
  · intro z hz
    refine ⟨(hVV z.1 hz.1 z.2 (hsχ (hWts hz.2))).2, hχW z.2 hz.2, ?_⟩
    exact Filter.eventually_of_mem (isOpen_interior.mem_nhds hz.2) fun y hy =>
      hets z.1 y (hWts hy)

end Geometry

end IndexTheory
