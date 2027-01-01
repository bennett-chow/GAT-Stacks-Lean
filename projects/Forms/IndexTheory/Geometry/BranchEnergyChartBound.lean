import IndexTheory.Geometry.JointGaussianColumnData

/-!
# A quadratic chart lower bound for the branch energy near the diagonal

For a diagonal inverse branch `B` of the exponential map at `c` there is an open set `D₁ ∋ (c, c)`
of pairs such that on every compact `K ⊆ D₁` the branch energy of the centre dominates the squared
chart distance: `c₁ ‖κ x − κ p‖² ≤ branchEnergy g (B.fixed p) x` with `κ = extChartAt I c`.
-/

noncomputable section

namespace IndexTheory


section BranchEnergyChartBound
open Bundle Manifold Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev beTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [beTangentContinuity (I := I) (M := M)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [CompactSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [beTangentContinuity (I := I) (M := M)] in
private theorem continuous_tangentQuad (g : SmoothRiemannianMetric I M) :
    Continuous (fun v : TangentBundle I M => g.inner v.proj v.snd v.snd) := by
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
  exact hs.continuous

private theorem branchEnergy_fixed_eq_quad {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm g} {c : M} (B : DiagonalInverseBranch g hEnorm c)
    {z : M × M} (hz : z ∈ B.dom) :
    branchEnergy g (B.fixed z.1) z.2 =
      (1 / 2 : ℝ) * g.inner (B.inv z).proj (B.inv z).snd (B.inv z).snd := by
  change (1 / 2 : ℝ) * g.inner z.1
      ((tangentSpaceModelContinuousLinearEquiv (I := I) z.1).symm ((B.fixed z.1).inv z.2))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) z.1).symm ((B.fixed z.1).inv z.2)) =
    (1 / 2 : ℝ) * g.inner (B.inv z).proj (B.inv z).snd (B.inv z).snd
  rw [B.proj_eq hz]
  rfl

/-- **Quadratic chart lower bound for the branch energy.** -/
theorem exists_branchEnergy_ge_chart_sq
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) {c : M}
    (B : DiagonalInverseBranch g hEnorm c) :
    ∃ D₁ : Set (M × M), IsOpen D₁ ∧ (c, c) ∈ D₁ ∧ D₁ ⊆ B.dom ∧
      (∀ z ∈ D₁, z.1 ∈ (chartAt H c).source) ∧
      ∀ K : Set (M × M), IsCompact K → K ⊆ D₁ → ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ z ∈ K,
        c₁ * ‖extChartAt I c z.2 - extChartAt I c z.1‖ ^ 2 ≤
          branchEnergy g (B.fixed z.1) z.2 := by
  classical
  let et := trivializationAt E (TangentSpace I : M → Type _) c
  have hbase : et.baseSet = (chartAt H c).source := TangentBundle.trivializationAt_baseSet c
  let Θ : M × E → TangentBundle I M := fun pv => ⟨pv.1, et.symm pv.1 pv.2⟩
  let ex : TangentBundle I M → M := fun u => expMapIntrinsic g hEnorm u.proj u.snd
  have hex : Continuous ex := (intrinsicExp_smooth g hEnorm).continuous
  let Fm : M × E → M := fun pv => ex (Θ pv)
  have htarget : et.target = et.baseSet ×ˢ univ := et.target_eq
  have hΘc : ContinuousOn Θ et.target := by rw [htarget]; exact et.continuousOn_symm
  have hFm : ContinuousOn Fm et.target := hex.comp_continuousOn hΘc
  -- the zero vector
  have hΘ0 : ∀ p ∈ et.baseSet, Fm (p, 0) = p := by
    intro p hp
    have h2 : et.symm p 0 = 0 := by
      rw [← et.symmL_apply (R := ℝ) hp]; exact map_zero _
    change expMapIntrinsic g hEnorm p (et.symm p 0) = p
    rw [h2]
    exact expMapIntrinsic_zero g hEnorm p
  -- fibre coordinate of the inverse branch
  let w : M × M → E := fun z => (et (B.inv z)).2
  have hmem : ∀ z ∈ B.dom, z.1 ∈ et.baseSet → B.inv z ∈ et.source := by
    intro z hz hb
    rw [et.mem_source, B.proj_eq hz]; exact hb
  have hΘw : ∀ z ∈ B.dom, z.1 ∈ et.baseSet → Θ (z.1, w z) = B.inv z := by
    intro z hz hb
    have h1 : et (B.inv z) = (z.1, w z) := by
      ext
      · rw [et.coe_fst (hmem z hz hb), B.proj_eq hz]
      · rfl
    change (⟨z.1, et.symm z.1 (w z)⟩ : TangentBundle I M) = B.inv z
    rw [et.mk_symm hb, ← h1]
    exact et.toOpenPartialHomeomorph.left_inv (hmem z hz hb)
  have hFw : ∀ z ∈ B.dom, z.1 ∈ et.baseSet → Fm (z.1, w z) = z.2 := by
    intro z hz hb
    simp only [Fm, ex]
    rw [hΘw z hz hb, B.proj_eq hz]
    exact B.exp_eq hz
  -- quadratic form in fibre coordinates
  let Q : M × E → ℝ := fun pv => g.inner (Θ pv).proj (Θ pv).snd (Θ pv).snd
  have hQc : ContinuousOn Q et.target := (continuous_tangentQuad g).comp_continuousOn hΘc
  have hQeq : ∀ p ∈ et.baseSet, ∀ v : E, Q (p, v) = g.inner p (et.symmL ℝ p v) (et.symmL ℝ p v) := by
    intro p hp v
    change g.inner p (et.symm p v) (et.symm p v) = _
    rw [et.symmL_apply (R := ℝ) hp]
  have hQhom : ∀ p ∈ et.baseSet, ∀ (s : ℝ) (v : E), Q (p, s • v) = s ^ 2 * Q (p, v) := by
    intro p hp s v
    rw [hQeq p hp, hQeq p hp, map_smul, map_smul, map_smul, smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  have hQpos : ∀ p ∈ et.baseSet, ∀ v : E, v ≠ 0 → 0 < Q (p, v) := by
    intro p hp v hv
    rw [hQeq p hp]
    apply g.pos p
    intro h0
    apply hv
    have := et.continuousLinearMapAt_symmL (R := ℝ) hp v
    rw [h0, map_zero] at this
    exact this.symm
  -- a product neighbourhood of (c, 0) mapped into the chart
  let U₀ : Set (M × E) := et.target ∩ Fm ⁻¹' (chartAt H c).source
  have hU₀ : IsOpen U₀ := hFm.isOpen_inter_preimage et.open_target (chartAt H c).open_source
  have hcb : c ∈ et.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) c
  have hcU₀ : (c, (0 : E)) ∈ U₀ := by
    refine ⟨by rw [htarget]; exact ⟨hcb, mem_univ _⟩, ?_⟩
    change Fm (c, 0) ∈ (chartAt H c).source
    rw [hΘ0 c hcb]; exact mem_chart_source H c
  obtain ⟨S₁, hS₁, T₁, hT₁, hST⟩ := mem_nhds_prod_iff.mp (hU₀.mem_nhds hcU₀)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hT₁
  obtain ⟨S₀, hS₀S, hS₀, hcS₀⟩ := mem_nhds_iff.mp
    (inter_mem hS₁ (et.open_baseSet.mem_nhds hcb))
  -- the open set of pairs
  have hwc : ContinuousOn w (B.dom ∩ (et.baseSet ×ˢ univ)) := by
    have hinv : ContinuousOn B.inv B.dom := B.inv_contMDiffOn.continuousOn
    have h2 : ContinuousOn (fun z => et (B.inv z)) (B.dom ∩ (et.baseSet ×ˢ univ)) :=
      et.continuousOn.comp (hinv.mono inter_subset_left)
        (fun z hz => hmem z hz.1 hz.2.1)
    exact continuous_snd.comp_continuousOn h2
  let D₁ : Set (M × M) := (B.dom ∩ (S₀ ×ˢ univ)) ∩ w ⁻¹' Metric.ball 0 r₀
  have hdomS : B.dom ∩ (S₀ ×ˢ univ) ⊆ B.dom ∩ (et.baseSet ×ˢ univ) :=
    fun z hz => ⟨hz.1, (hS₀S hz.2.1).2, mem_univ _⟩
  have hD₁ : IsOpen D₁ :=
    (hwc.mono hdomS).isOpen_inter_preimage (B.hom.open_target.inter (hS₀.prod isOpen_univ))
      Metric.isOpen_ball
  have hw0 : w (c, c) = 0 := by
    simp only [w]
    rw [B.center_inv]
    rw [← et.continuousLinearMapAt_apply_of_mem (R := ℝ) hcb]
    exact map_zero _
  refine ⟨D₁, hD₁, ⟨⟨B.center_mem, hcS₀, mem_univ _⟩, by simp [hw0, hr₀]⟩,
    fun z hz => hz.1.1, fun z hz => by rw [← hbase]; exact (hS₀S hz.1.2.1).2, ?_⟩
  intro K hK hKD
  -- lower bound of the quadratic form
  let Kp : Set M := Prod.fst '' K
  have hKp : IsCompact Kp := hK.image continuous_fst
  have hKpb : Kp ⊆ et.baseSet := by
    rintro _ ⟨z, hz, rfl⟩; exact (hS₀S (hKD hz).1.2.1).2
  have hsph : IsCompact (Kp ×ˢ Metric.sphere (0 : E) 1) := hKp.prod (isCompact_sphere 0 1)
  obtain ⟨lam₀, hlam₀, hlam⟩ := hsph.exists_forall_le' (a := 0)
    (hQc.mono (fun pv hpv => by rw [htarget]; exact ⟨hKpb hpv.1, mem_univ _⟩))
    (fun pv hpv => hQpos pv.1 (hKpb hpv.1) pv.2
      (fun h0 => by
        have h := hpv.2
        rw [h0] at h
        simp at h))
  have hlow : ∀ p ∈ Kp, ∀ v : E, lam₀ * ‖v‖ ^ 2 ≤ Q (p, v) := by
    intro p hp v
    by_cases hv : v = 0
    · subst hv
      rw [norm_zero, sq, mul_zero, mul_zero, ← zero_smul ℝ (0 : E), hQhom p (hKpb hp), zero_pow
        two_ne_zero, zero_mul]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have h1 := hlam (p, ‖v‖⁻¹ • v) ⟨hp, by rw [mem_sphere_zero_iff_norm]; exact hu⟩
      have hv' : v = ‖v‖ • (‖v‖⁻¹ • v) := by
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      rw [hv', hQhom p (hKpb hp), ← hv']
      calc lam₀ * ‖v‖ ^ 2 = ‖v‖ ^ 2 * lam₀ := by ring
        _ ≤ ‖v‖ ^ 2 * Q (p, ‖v‖⁻¹ • v) := mul_le_mul_of_nonneg_left h1 (by positivity)
  -- the chart map in coordinates
  let κ := extChartAt I c
  let Gc : E × E → E := fun yv => κ (Fm (κ.symm yv.1, yv.2))
  let O : Set (E × E) := (κ.target ×ˢ univ) ∩
    (fun yv : E × E => (κ.symm yv.1, yv.2)) ⁻¹' U₀
  have hO : IsOpen O := by
    have hc1 : ContinuousOn (fun yv : E × E => (κ.symm yv.1, yv.2)) (κ.target ×ˢ univ) :=
      ((continuousOn_extChartAt_symm c).comp continuousOn_fst (fun yv hyv => hyv.1)).prodMk
        continuousOn_snd
    exact hc1.isOpen_inter_preimage ((isOpen_extChartAt_target c).prod isOpen_univ) hU₀
  have hGc : ContDiffOn ℝ ∞ Gc O := by
    have hsymm : ContMDiffOn 𝓘(ℝ, E × E) I ∞ (fun yv : E × E => κ.symm yv.1) O :=
      (contMDiffOn_extChartAt_symm c).comp ((contDiff_fst.contMDiff).contMDiffOn (s := O))
        (fun yv hyv => hyv.1.1)
    have hpair : ContMDiffOn 𝓘(ℝ, E × E) (I.prod 𝓘(ℝ, E)) ∞
        (fun yv : E × E => (κ.symm yv.1, yv.2)) O :=
      hsymm.prodMk ((contDiff_snd.contMDiff).contMDiffOn)
    have hΘs : ContMDiffOn (I.prod 𝓘(ℝ, E)) I.tangent ∞ Θ et.target :=
      et.contMDiffOn_symm.congr (fun pv hpv => by
        rw [htarget] at hpv
        exact et.mk_symm hpv.1 pv.2)
    have hFms : ContMDiffOn 𝓘(ℝ, E × E) I ∞ (fun yv : E × E => Fm (κ.symm yv.1, yv.2)) O :=
      (intrinsicExp_smooth g hEnorm).comp_contMDiffOn
        (hΘs.comp hpair (fun yv hyv => hyv.2.1))
    have hκ : ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ Gc O :=
      (contMDiffOn_extChartAt (I := I) (x := c)).comp hFms (fun yv hyv => hyv.2.2)
    exact contMDiffOn_iff_contDiffOn.mp hκ
  have hfd : ContinuousOn (fderiv ℝ Gc) O := hGc.continuousOn_fderiv_of_isOpen hO (by simp)
  -- the compact set of segment points
  let seg : (M × M) × ℝ → E × E := fun zs => (κ zs.1.1, zs.2 • w zs.1)
  have hsegc : ContinuousOn seg (K ×ˢ Icc 0 1) := by
    have h1 : ContinuousOn (fun zs : (M × M) × ℝ => κ zs.1.1) (K ×ˢ Icc 0 1) :=
      (continuousOn_extChartAt c).comp (continuous_fst.fst.continuousOn)
        (fun zs hzs => by rw [extChartAt_source, ← hbase]; exact (hS₀S (hKD hzs.1).1.2.1).2)
    have h2 : ContinuousOn (fun zs : (M × M) × ℝ => w zs.1) (K ×ˢ Icc 0 1) :=
      hwc.comp continuous_fst.continuousOn
        (fun zs hzs => hdomS ⟨(hKD hzs.1).1.1, (hKD hzs.1).1.2⟩)
    exact h1.prodMk (continuous_snd.continuousOn.smul h2)
  have hKseg : IsCompact (seg '' (K ×ˢ Icc 0 1)) := (hK.prod isCompact_Icc).image_of_continuousOn hsegc
  have hsegO : seg '' (K ×ˢ Icc 0 1) ⊆ O := by
    rintro _ ⟨zs, hzs, rfl⟩
    have hz := hKD hzs.1
    have hzc : zs.1.1 ∈ (chartAt H c).source := hbase ▸ (hS₀S hz.1.2.1).2
    have hzs' : zs.1.1 ∈ κ.source := by simpa only [κ, extChartAt_source] using hzc
    refine ⟨⟨κ.map_source hzs', mem_univ _⟩, ?_⟩
    change (κ.symm (κ zs.1.1), zs.2 • w zs.1) ∈ U₀
    rw [κ.left_inv hzs']
    apply hST
    refine ⟨(hS₀S hz.1.2.1).1, hball ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hzs.2.1]
    have hw' : ‖w zs.1‖ < r₀ := by simpa [dist_zero_right] using hz.2
    calc zs.2 * ‖w zs.1‖ ≤ 1 * ‖w zs.1‖ := mul_le_mul_of_nonneg_right hzs.2.2 (norm_nonneg _)
      _ < r₀ := by rw [one_mul]; exact hw'
  obtain ⟨L, hL⟩ := hKseg.exists_bound_of_continuousOn (f := fderiv ℝ Gc) (hfd.mono hsegO)
  set L' := max L 1 with hL'
  have hL'pos : 0 < L' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨lam₀ / (2 * L' ^ 2), by positivity, fun z hz => ?_⟩
  have hzD := hKD hz
  have hzdom : z ∈ B.dom := hzD.1.1
  have hzb : z.1 ∈ et.baseSet := (hS₀S hzD.1.2.1).2
  have hzc : z.1 ∈ (chartAt H c).source := hbase ▸ hzb
  have hzs' : z.1 ∈ κ.source := by simpa only [κ, extChartAt_source] using hzc
  -- mean value estimate along the segment
  let y := κ z.1
  let f : E → E := fun v => Gc (y, v)
  have hsegm : ∀ v ∈ segment ℝ (0 : E) (w z), (y, v) ∈ seg '' (K ×ˢ Icc 0 1) := by
    intro v hv
    rw [segment_eq_image] at hv
    obtain ⟨θ, hθ, rfl⟩ := hv
    refine ⟨(z, θ), ⟨hz, hθ⟩, ?_⟩
    simp only [seg, smul_zero, zero_add]
    rfl
  have hderiv : ∀ v ∈ segment ℝ (0 : E) (w z),
      HasFDerivWithinAt f ((fderiv ℝ Gc (y, v)).comp (ContinuousLinearMap.inr ℝ E E))
        (segment ℝ (0 : E) (w z)) v := by
    intro v hv
    have hO' : (y, v) ∈ O := hsegO (hsegm v hv)
    have hd : DifferentiableAt ℝ Gc (y, v) :=
      (hGc.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hO')
    exact (hd.hasFDerivAt.comp v (hasFDerivAt_prodMk_right y v)).hasFDerivWithinAt
  have hbound : ∀ v ∈ segment ℝ (0 : E) (w z),
      ‖(fderiv ℝ Gc (y, v)).comp (ContinuousLinearMap.inr ℝ E E)‖ ≤ L' := by
    intro v hv
    have h1 : ‖fderiv ℝ Gc (y, v)‖ ≤ L' := (hL _ (hsegm v hv)).trans (le_max_left _ _)
    refine ContinuousLinearMap.opNorm_le_bound _ hL'pos.le (fun u => ?_)
    calc ‖(fderiv ℝ Gc (y, v)) ((0 : E), u)‖ ≤ ‖fderiv ℝ Gc (y, v)‖ * ‖((0 : E), u)‖ :=
          (fderiv ℝ Gc (y, v)).le_opNorm _
      _ ≤ L' * ‖u‖ := by
          apply mul_le_mul h1 (by simp [Prod.norm_def]) (norm_nonneg _) hL'pos.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound (convex_segment _ _)
    (left_mem_segment ℝ (0 : E) (w z)) (right_mem_segment ℝ (0 : E) (w z))
  have hf1 : f (w z) = κ z.2 := by
    simp only [f, Gc, y]
    rw [κ.left_inv hzs', hFw z hzdom hzb]
  have hf0 : f 0 = κ z.1 := by
    simp only [f, Gc, y]
    rw [κ.left_inv hzs', hΘ0 z.1 hzb]
  rw [hf1, hf0, sub_zero] at hmvt
  -- energy in fibre coordinates
  have hBE : branchEnergy g (B.fixed z.1) z.2 = (1 / 2 : ℝ) * Q (z.1, w z) := by
    rw [branchEnergy_fixed_eq_quad B hzdom]
    simp only [Q]
    rw [hΘw z hzdom hzb]
  have hQl := hlow z.1 ⟨z, hz, rfl⟩ (w z)
  rw [hBE]
  have hsq : ‖κ z.2 - κ z.1‖ ^ 2 ≤ L' ^ 2 * ‖w z‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hmvt 2
  calc lam₀ / (2 * L' ^ 2) * ‖κ z.2 - κ z.1‖ ^ 2
      ≤ lam₀ / (2 * L' ^ 2) * (L' ^ 2 * ‖w z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (1 / 2 : ℝ) * (lam₀ * ‖w z‖ ^ 2) := by field_simp
    _ ≤ (1 / 2 : ℝ) * Q (z.1, w z) := mul_le_mul_of_nonneg_left hQl (by norm_num)

end BranchEnergyChartBound

end IndexTheory
