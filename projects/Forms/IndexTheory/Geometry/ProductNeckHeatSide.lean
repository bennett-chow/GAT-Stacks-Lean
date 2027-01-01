import IndexTheory.Geometry.ClosedHodgeHeatPiece
import IndexTheory.Geometry.CollarHeatPiece
import IndexTheory.Geometry.ProductNeckInteriorCutoffs
import IndexTheory.Geometry.ProductNeckInteriorWeightSmooth
import IndexTheory.Geometry.CollarNeckCutoffDerivatives
import IndexTheory.Geometry.APSCoreSeparation
import IndexTheory.Geometry.HeatSidePieces

/-! # Product-neck heat sides with one shared partition and actual APS cores -/
noncomputable section
open Set Filter Topology MeasureTheory Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BoundedContinuousFunction
namespace IndexTheory.A4Geom
open Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  [T2Space (TangentBundle (𝓡 4) M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
private abbrev neckHeatTangentContinuity :=
  IsContinuousRiemannianBundle Euclidean4 (fun x : M => TangentSpace (𝓡 4) x)
variable [neckHeatTangentContinuity (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)
  (K : Set M) [CompactSpace K]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "volM" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g

private theorem interior_neck_plus (hEnorm : IsMetricNorm g)
    {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    {s : ℝ} (hs : 0 < s) (hsε : s / 2 < ε)
    {T cap : ℝ} (hTc : T < cap) (hcap : 0 < cap) (hcap1 : cap < 1)
    (N : K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n)
    (hNS : ∀ p ∈ apsPlusCore W K g o h oY c χ hχ, ∀ x, N x (p.1 x) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ Nonempty (LeviHeat.InteriorPiece
      (Measure.comap (Subtype.val : K → M) volM) (fun x : K => augPair W g x)
      (apsPlusCore W K g o h oY c χ hχ) T C 1 (3 / 4)
      (heatTimeExtend cap (B08.interiorKernel W (closedHodgeHeatKernels W g o)
        (projPlusW W g o)
        (K.indicator (fun z => 1-neckWeight c (neckChi (s/16)) z))
        (K.indicator (fun z => 1-neckWeight c (neckChi (s/4)) z)) K))
      (fun x : K => K.indicator (fun z => 1-neckWeight c (neckChi (s/4)) z) x) N
      {x : K | (x : M) ∈ c '' (univ ×ˢ (Icc (-(s/16)) (-(s/32)) ∪ Icc (s/32) (s/16)))}) := by
  have hK : IsClosed K := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  let ψ : C^∞⟮(𝓡 4), M; ℝ⟯ := ⟨K.indicator (fun z => 1-neckWeight c (neckChi (s/16)) z),
    contMDiff_indicator_complement_neckChi c hK hε hsrc hside hfr (by positivity) (by linarith)⟩
  let ϕ : C^∞⟮(𝓡 4), M; ℝ⟯ := ⟨K.indicator (fun z => 1-neckWeight c (neckChi (s/4)) z),
    contMDiff_indicator_complement_neckChi c hK hε hsrc hside hfr (by positivity) (by linarith)⟩
  have hψi : tsupport ψ ⊆ _root_.interior K :=
    tsupport_indicator_one_sub_neckWeight_subset_interior c hK hε hsrc hside hfr
      (neckChi_eventually_eq_one (by positivity) (by constructor <;> linarith))
  have hϕi : tsupport ϕ ⊆ _root_.interior K :=
    tsupport_indicator_one_sub_neckWeight_subset_interior c hK hε hsrc hside hfr
      (neckChi_eventually_eq_one (by positivity) (by constructor <;> linarith))
  let A := c '' ((univ : Set Y) ×ˢ (Icc (-(s/64)) (-(s/128)) ∪ Icc (s/128) (s/64)))
  have hAS : (univ : Set Y) ×ˢ (Icc (-(s/64)) (-(s/128)) ∪ Icc (s/128) (s/64)) ⊆ c.source := by
    intro p hp
    apply hsrc
    rcases hp.2 with hp | hp <;> exact ⟨mem_univ _,by linarith [hp.1],by linarith [hp.2]⟩
  have hA : IsClosed A :=
    ((isCompact_univ.prod (isCompact_Icc.union isCompact_Icc)).image_of_continuousOn
      (c.contMDiffOn.continuousOn.mono hAS)).isClosed
  refine exists_interiorPlusPiece W g o h oY c χ hχ K hEnorm ψ ϕ
    (hψi.trans interior_subset) (hϕi.trans interior_subset) ?_ ?_ ?_ hA
    (disjoint_neckChi_inner_transition_source c hs hsε hsrc) ?_
    hTc hcap hcap1 N hNS _ ?_ ?_
  · intro y hy
    exact indicator_complement_neckChi_eq_one_on_tsupport c hK hs (subset_tsupport ϕ hy)
  · intro y
    exact hsrc ⟨mem_univ _,by constructor <;> linarith⟩
  · intro y hy
    have hf : c (y,0) ∈ frontier K := by
      rw [frontier_productNeckDomain c hε hsrc hK hside hfr]
      exact ⟨y,rfl⟩
    exact hf.2 (hψi hy)
  · intro x hx
    apply indicator_complement_neckChi_locally_constant_off_transition c hK hε hsrc hside hfr
      (show 0 < s/16 by positivity) (show (s/16)/2 < ε by linarith)
    simpa only [show (s/16)/4=s/64 by ring,show (s/16)/8=s/128 by ring] using hx
  · intro z hz
    exact ⟨1,indicator_complement_neckChi_eventually_one_on_source_transition c hK hε hsrc hside hfr
      hs hsε z.property hz⟩
  · intro z hz
    apply indicator_complement_neckChi_locally_constant_off_transition c hK hε hsrc hside hfr
      (show 0 < s/4 by positivity) (show (s/4)/2 < ε by linarith)
    simpa only [show (s/4)/4=s/16 by ring,show (s/4)/8=s/32 by ring,Set.mem_ofPred_eq] using hz

private theorem interior_neck_minus (hEnorm : IsMetricNorm g)
    {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    {s : ℝ} (hs : 0 < s) (hsε : s / 2 < ε)
    {T cap : ℝ} (hTc : T < cap) (hcap : 0 < cap) (hcap1 : cap < 1)
    (N : K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n)
    (hNS : ∀ p ∈ apsMinusCore W K g o h oY c χ hχ, ∀ x, N x (p.1 x) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ Nonempty (LeviHeat.InteriorPiece
      (Measure.comap (Subtype.val : K → M) volM) (fun x : K => augPair W g x)
      (apsMinusCore W K g o h oY c χ hχ) T C 1 (3 / 4)
      (heatTimeExtend cap (B08.interiorKernel W (closedHodgeHeatKernels W g o)
        (projMinusW W g o)
        (K.indicator (fun z => 1-neckWeight c (neckChi (s/16)) z))
        (K.indicator (fun z => 1-neckWeight c (neckChi (s/4)) z)) K))
      (fun x : K => K.indicator (fun z => 1-neckWeight c (neckChi (s/4)) z) x) N
      {x : K | (x : M) ∈ c '' (univ ×ˢ (Icc (-(s/16)) (-(s/32)) ∪ Icc (s/32) (s/16)))}) := by
  have hK : IsClosed K := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  let ψ : C^∞⟮(𝓡 4), M; ℝ⟯ := ⟨K.indicator (fun z => 1-neckWeight c (neckChi (s/16)) z),
    contMDiff_indicator_complement_neckChi c hK hε hsrc hside hfr (by positivity) (by linarith)⟩
  let ϕ : C^∞⟮(𝓡 4), M; ℝ⟯ := ⟨K.indicator (fun z => 1-neckWeight c (neckChi (s/4)) z),
    contMDiff_indicator_complement_neckChi c hK hε hsrc hside hfr (by positivity) (by linarith)⟩
  have hψi : tsupport ψ ⊆ _root_.interior K :=
    tsupport_indicator_one_sub_neckWeight_subset_interior c hK hε hsrc hside hfr
      (neckChi_eventually_eq_one (by positivity) (by constructor <;> linarith))
  have hϕi : tsupport ϕ ⊆ _root_.interior K :=
    tsupport_indicator_one_sub_neckWeight_subset_interior c hK hε hsrc hside hfr
      (neckChi_eventually_eq_one (by positivity) (by constructor <;> linarith))
  let A := c '' ((univ : Set Y) ×ˢ (Icc (-(s/64)) (-(s/128)) ∪ Icc (s/128) (s/64)))
  have hAS : (univ : Set Y) ×ˢ (Icc (-(s/64)) (-(s/128)) ∪ Icc (s/128) (s/64)) ⊆ c.source := by
    intro p hp
    apply hsrc
    rcases hp.2 with hp | hp <;> exact ⟨mem_univ _,by linarith [hp.1],by linarith [hp.2]⟩
  have hA : IsClosed A :=
    ((isCompact_univ.prod (isCompact_Icc.union isCompact_Icc)).image_of_continuousOn
      (c.contMDiffOn.continuousOn.mono hAS)).isClosed
  refine exists_interiorMinusPiece W g o h oY c χ hχ K hEnorm ψ ϕ
    (hψi.trans interior_subset) (hϕi.trans interior_subset) ?_ ?_ ?_ hA
    (disjoint_neckChi_inner_transition_source c hs hsε hsrc) ?_
    hTc hcap hcap1 N hNS _ ?_ ?_
  · intro y hy
    exact indicator_complement_neckChi_eq_one_on_tsupport c hK hs (subset_tsupport ϕ hy)
  · intro y
    exact hsrc ⟨mem_univ _,by constructor <;> linarith⟩
  · intro y hy
    have hf : c (y,0) ∈ frontier K := by
      rw [frontier_productNeckDomain c hε hsrc hK hside hfr]
      exact ⟨y,rfl⟩
    exact hf.2 (hψi hy)
  · intro x hx
    apply indicator_complement_neckChi_locally_constant_off_transition c hK hε hsrc hside hfr
      (show 0 < s/16 by positivity) (show (s/16)/2 < ε by linarith)
    simpa only [show (s/16)/4=s/64 by ring,show (s/16)/8=s/128 by ring] using hx
  · intro z hz
    exact ⟨1,indicator_complement_neckChi_eventually_one_on_source_transition c hK hε hsrc hside hfr
      hs hsε z.property hz⟩
  · intro z hz
    apply indicator_complement_neckChi_locally_constant_off_transition c hK hε hsrc hside hfr
      (show 0 < s/4 by positivity) (show (s/4)/2 < ε by linarith)
    simpa only [show (s/4)/4=s/16 by ring,show (s/4)/8=s/32 by ring,Set.mem_ofPred_eq] using hz

omit [T2Space (TangentBundle (𝓡 4) M)]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
    [neckHeatTangentContinuity (M := M)] in
private theorem collar_neck_plus (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
    {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
    (hc : IsometricNeckOn c h oY g o (univ ×ˢ Ioo (-ε) ε))
    (hχV : tsupport χ ⊆ univ ×ˢ Ioo (-ε) ε)
    (hχU : ∀ p ∈ univ ×ˢ Ioo (-(ε/4)) (ε/4), χ p = 1)
    {T cap : ℝ} (hTc : T < cap) (hcap : 0 < cap) (hcap1 : cap < 1)
    (N : K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n)
    (hNS : ∀ p ∈ apsPlusCore W K g o h oY c χ hχ, ∀ x, N x (p.1 x) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ Nonempty (LeviHeat.InteriorPiece
      (Measure.comap (Subtype.val : K → M) volM) (fun x : K => augPair W g x)
      (apsPlusCore W K g o h oY c χ hχ) T C 1 (3 / 4)
      (heatTimeExtend cap (B08.collarKernel W c (Collar.cylKernel4 WY W h oY c c.symm)
        (projPlusW W g o) (neckChi (ε/2)) (neckChi ((ε/2)/4)) K))
      (fun x : K => neckWeight c (neckChi ((ε/2)/4)) x) N
      {x : K | (x : M) ∈ c '' (univ ×ˢ
        (Icc (-((ε/2)/16)) (-((ε/2)/32)) ∪ Icc ((ε/2)/32) ((ε/2)/16)))}) := by
  have hs : 0 < ε/2 := half_pos hε
  have hwS : (univ : Set Y) ×ˢ Icc (-(ε/4)/2) (ε/2) ⊆ c.source := by
    intro p hp
    exact hsrc ⟨mem_univ _,by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have hwV : (univ : Set Y) ×ˢ Icc (-(ε/4)/2) (ε/2) ⊆ univ ×ˢ Ioo (-ε) ε := by
    intro p hp
    exact ⟨mem_univ _,by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have hAS : (univ : Set Y) ×ˢ Ioc (-(ε/4)) 0 ⊆ univ ×ˢ Ioo (-(ε/4)) (ε/4) := by
    intro p hp
    exact ⟨mem_univ _,hp.2.1,by linarith [hp.2.2]⟩
  have hAV : (univ : Set Y) ×ˢ Ioc (-(ε/4)) 0 ⊆ univ ×ˢ Ioo (-ε) ε := by
    intro p hp
    exact ⟨mem_univ _,by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have hUS : (univ : Set Y) ×ˢ Ioo (-(ε/4)) (ε/4) ⊆ c.source := by
    intro p hp
    exact hsrc ⟨mem_univ _,by linarith [hp.2.1],by linarith [hp.2.2]⟩
  obtain ⟨B,hB,hder⟩ := exists_bound_deriv_neckChi hs 4
  refine Collar.exists_collarPlusPiece WY W (χ := χ) (hχ := hχ) hc
    (isOpen_univ.prod isOpen_Ioo) hsrc hχV (isOpen_univ.prod isOpen_Ioo) hUS hχU
    (R := ε/4) (ε := ε/2) (by positivity) hs hAS hAV hwS hwV K ?_ ?_
    (contDiff_neckChi _) (contDiff_neckChi _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (B := B) (δ := (ε/2)/32) (a := 3*(ε/2)/32) (c₀ := (ε/2)/16)
    ?_ (by positivity) (by linarith) ?_ ?_ hTc hcap hcap1 N hNS _ ?_ ?_
  · rintro _ ⟨p,hp,rfl⟩
    exact (hside p.1 p.2 (hAV hp).2).mpr hp.2.2
  · intro p hp hpK hlow hhigh
    exact (hside p.1 p.2 ⟨by linarith,by linarith⟩).mp hpK
  · intro u hu
    exact neckChi_eq_zero_of_ge hs (by linarith)
  · intro u hu
    exact neckChi_eq_zero_of_le hs (by linarith)
  · intro u hu
    exact neckChi_eq_zero_of_ge (show 0 < (ε/2)/4 by positivity) (by linarith)
  · intro u hu
    exact neckChi_eq_zero_of_le (show 0 < (ε/2)/4 by positivity) (by linarith)
  · exact neckChi_eventually_eq_one hs (by constructor <;> linarith)
  · exact neckChi_eventually_eq_one (by positivity) (by constructor <;> linarith)
  · intro u
    rw [abs_of_nonneg (neckChi_mem _ _).1]
    exact (neckChi_mem _ _).2
  · intro u
    rw [abs_of_nonneg (neckChi_mem _ _).1]
    exact (neckChi_mem _ _).2
  · exact (neckChi_nested_transition hs).1
  · intro j hj u
    exact hder j (Finset.mem_Icc.mp hj).2 u
  · intro u hu hua j hj
    rw [← iteratedDeriv_eq_iterate]
    exact iteratedDeriv_neckChi_eq_zero_of_mem_plateau hs
      ⟨by linarith,by linarith⟩ (by have := (Finset.mem_Icc.mp hj).1; omega)
  · intro u hu
    exact neckChi_eq_zero_of_ge (show 0 < (ε/2)/4 by positivity) (by linarith)
  · intro z hz
    have H j (hj : 0 < j) := neckWeight_iterate_deriv_neckChi_eq_zero_on_source_transition c
      hs (show (ε/2)/2 < ε by linarith) hsrc hz hj
    exact ⟨by simpa only [Function.iterate_one] using H 1 (by decide),
      by simpa only [Function.iterate_succ_apply',Function.iterate_one,Function.iterate_zero_apply] using H 2 (by decide)⟩
  · intro z hz
    have H j (hj : 0 < j) := neckWeight_iterate_deriv_neckChi_eq_zero_off_transition c
      (show 0 < (ε/2)/4 by positivity) (x := (z : M))
      (by simpa only [show ((ε/2)/4)/4=(ε/2)/16 by ring,
        show ((ε/2)/4)/8=(ε/2)/32 by ring,Set.mem_ofPred_eq] using hz) hj
    exact ⟨by simpa only [Function.iterate_one] using H 1 (by decide),
      by simpa only [Function.iterate_succ_apply',Function.iterate_one,Function.iterate_zero_apply] using H 2 (by decide)⟩

omit [T2Space (TangentBundle (𝓡 4) M)]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
    [neckHeatTangentContinuity (M := M)] in
private theorem collar_neck_minus (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
    {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
    (hc : IsometricNeckOn c h oY g o (univ ×ˢ Ioo (-ε) ε))
    (hχV : tsupport χ ⊆ univ ×ˢ Ioo (-ε) ε)
    (hχU : ∀ p ∈ univ ×ˢ Ioo (-(ε/4)) (ε/4), χ p = 1)
    {T cap : ℝ} (hTc : T < cap) (hcap : 0 < cap) (hcap1 : cap < 1)
    (N : K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n)
    (hNS : ∀ p ∈ apsMinusCore W K g o h oY c χ hχ, ∀ x, N x (p.1 x) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ Nonempty (LeviHeat.InteriorPiece
      (Measure.comap (Subtype.val : K → M) volM) (fun x : K => augPair W g x)
      (apsMinusCore W K g o h oY c χ hχ) T C 1 (3 / 4)
      (heatTimeExtend cap (B08.collarKernel W c (Collar.cylKernel4Minus WY W h oY c c.symm)
        (projMinusW W g o) (neckChi (ε/2)) (neckChi ((ε/2)/4)) K))
      (fun x : K => neckWeight c (neckChi ((ε/2)/4)) x) N
      {x : K | (x : M) ∈ c '' (univ ×ˢ
        (Icc (-((ε/2)/16)) (-((ε/2)/32)) ∪ Icc ((ε/2)/32) ((ε/2)/16)))}) := by
  have hs : 0 < ε/2 := half_pos hε
  have hwS : (univ : Set Y) ×ˢ Icc (-(ε/4)/2) (ε/2) ⊆ c.source := by
    intro p hp
    exact hsrc ⟨mem_univ _,by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have hwV : (univ : Set Y) ×ˢ Icc (-(ε/4)/2) (ε/2) ⊆ univ ×ˢ Ioo (-ε) ε := by
    intro p hp
    exact ⟨mem_univ _,by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have hAS : (univ : Set Y) ×ˢ Ioc (-(ε/4)) 0 ⊆ univ ×ˢ Ioo (-(ε/4)) (ε/4) := by
    intro p hp
    exact ⟨mem_univ _,hp.2.1,by linarith [hp.2.2]⟩
  have hAV : (univ : Set Y) ×ˢ Ioc (-(ε/4)) 0 ⊆ univ ×ˢ Ioo (-ε) ε := by
    intro p hp
    exact ⟨mem_univ _,by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have hUS : (univ : Set Y) ×ˢ Ioo (-(ε/4)) (ε/4) ⊆ c.source := by
    intro p hp
    exact hsrc ⟨mem_univ _,by linarith [hp.2.1],by linarith [hp.2.2]⟩
  obtain ⟨B,hB,hder⟩ := exists_bound_deriv_neckChi hs 4
  refine Collar.exists_collarMinusPiece WY W (χ := χ) (hχ := hχ) hc
    (isOpen_univ.prod isOpen_Ioo) hsrc hχV (isOpen_univ.prod isOpen_Ioo) hUS hχU
    (R := ε/4) (ε := ε/2) (by positivity) hs hAS hAV hwS hwV K ?_ ?_
    (contDiff_neckChi _) (contDiff_neckChi _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (B := B) (δ := (ε/2)/32) (a := 3*(ε/2)/32) (c₀ := (ε/2)/16)
    ?_ (by positivity) (by linarith) ?_ ?_ hTc hcap hcap1 N hNS _ ?_ ?_
  · rintro _ ⟨p,hp,rfl⟩
    exact (hside p.1 p.2 (hAV hp).2).mpr hp.2.2
  · intro p hp hpK hlow hhigh
    exact (hside p.1 p.2 ⟨by linarith,by linarith⟩).mp hpK
  · intro u hu
    exact neckChi_eq_zero_of_ge hs (by linarith)
  · intro u hu
    exact neckChi_eq_zero_of_le hs (by linarith)
  · intro u hu
    exact neckChi_eq_zero_of_ge (show 0 < (ε/2)/4 by positivity) (by linarith)
  · intro u hu
    exact neckChi_eq_zero_of_le (show 0 < (ε/2)/4 by positivity) (by linarith)
  · exact neckChi_eventually_eq_one hs (by constructor <;> linarith)
  · exact neckChi_eventually_eq_one (by positivity) (by constructor <;> linarith)
  · intro u
    rw [abs_of_nonneg (neckChi_mem _ _).1]
    exact (neckChi_mem _ _).2
  · intro u
    rw [abs_of_nonneg (neckChi_mem _ _).1]
    exact (neckChi_mem _ _).2
  · exact (neckChi_nested_transition hs).1
  · intro j hj u
    exact hder j (Finset.mem_Icc.mp hj).2 u
  · intro u hu hua j hj
    rw [← iteratedDeriv_eq_iterate]
    exact iteratedDeriv_neckChi_eq_zero_of_mem_plateau hs
      ⟨by linarith,by linarith⟩ (by have := (Finset.mem_Icc.mp hj).1; omega)
  · intro u hu
    exact neckChi_eq_zero_of_ge (show 0 < (ε/2)/4 by positivity) (by linarith)
  · intro z hz
    have H j (hj : 0 < j) := neckWeight_iterate_deriv_neckChi_eq_zero_on_source_transition c
      hs (show (ε/2)/2 < ε by linarith) hsrc hz hj
    exact ⟨by simpa only [Function.iterate_one] using H 1 (by decide),
      by simpa only [Function.iterate_succ_apply',Function.iterate_one,Function.iterate_zero_apply] using H 2 (by decide)⟩
  · intro z hz
    have H j (hj : 0 < j) := neckWeight_iterate_deriv_neckChi_eq_zero_off_transition c
      (show 0 < (ε/2)/4 by positivity) (x := (z : M))
      (by simpa only [show ((ε/2)/4)/4=(ε/2)/16 by ring,
        show ((ε/2)/4)/8=(ε/2)/32 by ring,Set.mem_ofPred_eq] using hz) hj
    exact ⟨by simpa only [Function.iterate_one] using H 1 (by decide),
      by simpa only [Function.iterate_succ_apply',Function.iterate_one,Function.iterate_zero_apply] using H 2 (by decide)⟩

private local instance neckFinDimDegree (k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin W.n)))).finiteDimensional_of_finite
private local instance neckFinDimFull : FiniteDimensional ℝ (Whitney.FormFibre4 W.n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 3]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 4]→L[ℝ] ℝ)))
private local instance : IsFiniteMeasure (Measure.comap (Subtype.val : K → M) volM) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let := IsFiniteMeasureOnCompacts.comap' volM
    (continuous_subtype_val : Continuous (Subtype.val : K → M))
    (MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet)
  infer_instance

private def assembleActualCores
    {T AC₁ AI₁ AC₂ AI₂ : ℝ}
    {Np Nm : K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n}
    {Zt : Set K}
    {QC₁ QI₁ QC₂ QI₂ : ℝ → K → K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n}
    {wC wI : K → ℝ}
    (C₁ : LeviHeat.InteriorPiece (Measure.comap (Subtype.val : K → M) volM)
      (fun x : K => augPair W g x) (apsPlusCore W K g o h oY c χ hχ)
      T AC₁ 1 (3/4) QC₁ wC Np Zt)
    (I₁ : LeviHeat.InteriorPiece (Measure.comap (Subtype.val : K → M) volM)
      (fun x : K => augPair W g x) (apsPlusCore W K g o h oY c χ hχ)
      T AI₁ 1 (3/4) QI₁ wI Np Zt)
    (C₂ : LeviHeat.InteriorPiece (Measure.comap (Subtype.val : K → M) volM)
      (fun x : K => augPair W g x) (apsMinusCore W K g o h oY c χ hχ)
      T AC₂ 1 (3/4) QC₂ wC Nm Zt)
    (I₂ : LeviHeat.InteriorPiece (Measure.comap (Subtype.val : K → M) volM)
      (fun x : K => augPair W g x) (apsMinusCore W K g o h oY c χ hχ)
      T AI₂ 1 (3/4) QI₂ wI Nm Zt)
    (hT : 0 < T) (hAC₁ : 0 ≤ AC₁) (hAI₁ : 0 ≤ AI₁)
    (hAC₂ : 0 ≤ AC₂) (hAI₂ : 0 ≤ AI₂)
    (hw : ∀ y, wC y + wI y = 1)
    (hsep₁ : ∀ v : K →ᵇ Whitney.FormFibre4 W.n, (∀ x, Np x (v x) = 0) →
      (∀ p ∈ apsPlusCore W K g o h oY c χ hχ,
        ∫ x, augPair W g x (v x) (p.1 x) ∂(Measure.comap (Subtype.val : K → M) volM) = 0) → v = 0)
    (hsep₂ : ∀ v : K →ᵇ Whitney.FormFibre4 W.n, (∀ x, Nm x (v x) = 0) →
      (∀ p ∈ apsMinusCore W K g o h oY c χ hχ,
        ∫ x, augPair W g x (v x) (p.1 x) ∂(Measure.comap (Subtype.val : K → M) volM) = 0) → v = 0) :
    B08.HeatSide K (Measure.comap (Subtype.val : K → M) volM) := by
  exact B08.HeatSide.ofPieces C₁ I₁ C₂ I₂
    (posPairing_augPair W g continuous_subtype_val) (posPairing_augPair W g continuous_subtype_val)
    hT hAC₁ hAI₁ (by norm_num) (by norm_num) (by norm_num) hAC₂ hAI₂
    (by norm_num) (by norm_num) (by norm_num) hw
    (fun p hp q hq => (apsPlusCore W K g o h oY c χ hχ).add_mem hp hq)
    (fun p hp q hq => (apsMinusCore W K g o h oY c χ hχ).add_mem hp hq)
    hsep₁ hsep₂


section AnnihilatorSelection
variable {ε : ℝ} (hε : 0 < ε)
  (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))

private def neckAnnihilatorPlus : K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n :=
  Classical.choose (exists_annihilator_apsPlusCore W K g o h oY c hε hsrc hside hfr χ hχ)

omit [T2Space (TangentBundle (𝓡 4) M)]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
    [neckHeatTangentContinuity (M := M)] in
private theorem neckAnnihilatorPlus_core :
    ∀ p ∈ apsPlusCore W K g o h oY c χ hχ, ∀ x,
      neckAnnihilatorPlus W g o h oY c χ hχ K hε hsrc hside hfr x (p.1 x) = 0 := by
  intro p hp x
  exact ((Classical.choose_spec (exists_annihilator_apsPlusCore W K g o h oY c hε hsrc hside hfr χ hχ)).1 x (p.1 x)).mpr ⟨p,hp,rfl⟩

omit [T2Space (TangentBundle (𝓡 4) M)]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
    [neckHeatTangentContinuity (M := M)] in
private theorem neckAnnihilatorPlus_sep :
    ∀ u : K →ᵇ Whitney.FormFibre4 W.n,
      (∀ x, neckAnnihilatorPlus W g o h oY c χ hχ K hε hsrc hside hfr x (u x) = 0) →
      (∀ p ∈ apsPlusCore W K g o h oY c χ hχ,
        ∫ x : K, augPair W g x (u x) (p.1 x)
          ∂(Measure.comap (Subtype.val : K → M) volM) = 0) → u = 0 :=
  (Classical.choose_spec (exists_annihilator_apsPlusCore W K g o h oY c hε hsrc hside hfr χ hχ)).2

private def neckAnnihilatorMinus : K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n :=
  Classical.choose (exists_annihilator_apsMinusCore W K g o h oY c hε hsrc hside hfr χ hχ)

omit [T2Space (TangentBundle (𝓡 4) M)]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
    [neckHeatTangentContinuity (M := M)] in
private theorem neckAnnihilatorMinus_core :
    ∀ p ∈ apsMinusCore W K g o h oY c χ hχ, ∀ x,
      neckAnnihilatorMinus W g o h oY c χ hχ K hε hsrc hside hfr x (p.1 x) = 0 := by
  intro p hp x
  exact ((Classical.choose_spec (exists_annihilator_apsMinusCore W K g o h oY c hε hsrc hside hfr χ hχ)).1 x (p.1 x)).mpr ⟨p,hp,rfl⟩

omit [T2Space (TangentBundle (𝓡 4) M)]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
    [neckHeatTangentContinuity (M := M)] in
private theorem neckAnnihilatorMinus_sep :
    ∀ u : K →ᵇ Whitney.FormFibre4 W.n,
      (∀ x, neckAnnihilatorMinus W g o h oY c χ hχ K hε hsrc hside hfr x (u x) = 0) →
      (∀ p ∈ apsMinusCore W K g o h oY c χ hχ,
        ∫ x : K, augPair W g x (u x) (p.1 x)
          ∂(Measure.comap (Subtype.val : K → M) volM) = 0) → u = 0 :=
  (Classical.choose_spec (exists_annihilator_apsMinusCore W K g o h oY c hε hsrc hside hfr χ hχ)).2

end AnnihilatorSelection

private def neckHeatSideOfAnnihilators (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
    (hEnorm : IsMetricNorm g) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    (hc : IsometricNeckOn c h oY g o (univ ×ˢ Ioo (-ε) ε))
    (hχV : tsupport χ ⊆ univ ×ˢ Ioo (-ε) ε)
    (hχU : ∀ p ∈ univ ×ˢ Ioo (-(ε/4)) (ε/4), χ p = 1)
    (Np Nm : K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n)
    (hNp : ∀ p ∈ apsPlusCore W K g o h oY c χ hχ, ∀ x, Np x (p.1 x) = 0)
    (hNm : ∀ p ∈ apsMinusCore W K g o h oY c χ hχ, ∀ x, Nm x (p.1 x) = 0)
    (hsepP : ∀ u : K →ᵇ Whitney.FormFibre4 W.n, (∀ x, Np x (u x) = 0) →
      (∀ p ∈ apsPlusCore W K g o h oY c χ hχ,
        ∫ x : K, augPair W g x (u x) (p.1 x) ∂(Measure.comap (Subtype.val : K → M) volM) = 0) → u = 0)
    (hsepM : ∀ u : K →ᵇ Whitney.FormFibre4 W.n, (∀ x, Nm x (u x) = 0) →
      (∀ p ∈ apsMinusCore W K g o h oY c χ hχ,
        ∫ x : K, augPair W g x (u x) (p.1 x) ∂(Measure.comap (Subtype.val : K → M) volM) = 0) → u = 0) :
    B08.HeatSide K (Measure.comap (Subtype.val : K → M) volM) := by
  classical
  have cp := collar_neck_plus W g o h oY c χ hχ K WY hε hsrc hside hc hχV hχU
    (T := 1/4) (cap := 1/2) (by norm_num) (by norm_num) (by norm_num) Np hNp
  have cm := collar_neck_minus W g o h oY c χ hχ K WY hε hsrc hside hc hχV hχU
    (T := 1/4) (cap := 1/2) (by norm_num) (by norm_num) (by norm_num) Nm hNm
  have ip := interior_neck_plus W g o h oY c χ hχ K hEnorm hε hsrc hside hfr
    (s := ε/2) (half_pos hε) (by linarith) (T := 1/4) (cap := 1/2)
    (by norm_num) (by norm_num) (by norm_num) Np hNp
  have im := interior_neck_minus W g o h oY c χ hχ K hEnorm hε hsrc hside hfr
    (s := ε/2) (half_pos hε) (by linarith) (T := 1/4) (cap := 1/2)
    (by norm_num) (by norm_num) (by norm_num) Nm hNm
  let C₁ := Classical.choice (Classical.choose_spec cp).2
  let I₁ := Classical.choice (Classical.choose_spec ip).2
  let C₂ := Classical.choice (Classical.choose_spec cm).2
  let I₂ := Classical.choice (Classical.choose_spec im).2
  exact assembleActualCores (W := W) (g := g) (o := o) (h := h) (oY := oY)
    (c := c) (χ := χ) (hχ := hχ) (K := K) C₁ I₁ C₂ I₂
    (by norm_num) (Classical.choose_spec cp).1 (Classical.choose_spec ip).1
    (Classical.choose_spec cm).1 (Classical.choose_spec im).1
    (fun y => neckWeight_add_indicator_complement c _ y.property)
    hsepP hsepM

/-- The two actual squared-APS heat sides of a compact product-neck domain.
The collar and interior use one nested partition and one transition zone. Both
annihilators are constructed from the actual core value spaces. Time is extended
by the same cap `1/2`; the parametrix evolution interval is `0<t<1/4`. -/
def productNeckHeatSide (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
    (hEnorm : IsMetricNorm g) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    (hc : IsometricNeckOn c h oY g o (univ ×ˢ Ioo (-ε) ε))
    (hχV : tsupport χ ⊆ univ ×ˢ Ioo (-ε) ε)
    (hχU : ∀ p ∈ univ ×ˢ Ioo (-(ε/4)) (ε/4), χ p = 1) :
    B08.HeatSide K (Measure.comap (Subtype.val : K → M) volM) := by
  exact neckHeatSideOfAnnihilators W g o h oY c χ hχ K WY hEnorm
    hε hsrc hside hfr hc hχV hχU
    (neckAnnihilatorPlus W g o h oY c χ hχ K hε hsrc hside hfr)
    (neckAnnihilatorMinus W g o h oY c χ hχ K hε hsrc hside hfr)
    (neckAnnihilatorPlus_core W g o h oY c χ hχ K hε hsrc hside hfr)
    (neckAnnihilatorMinus_core W g o h oY c χ hχ K hε hsrc hside hfr)
    (neckAnnihilatorPlus_sep W g o h oY c χ hχ K hε hsrc hside hfr)
    (neckAnnihilatorMinus_sep W g o h oY c χ hχ K hε hsrc hside hfr)

section Equations
variable (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (hEnorm : IsMetricNorm g) {ε : ℝ} (hε : 0 < ε)
  (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
  (hc : IsometricNeckOn c h oY g o (univ ×ˢ Ioo (-ε) ε))
  (hχV : tsupport χ ⊆ univ ×ˢ Ioo (-ε) ε)
  (hχU : ∀ p ∈ univ ×ˢ Ioo (-(ε/4)) (ε/4), χ p = 1)
local notation "Hs" => productNeckHeatSide W g o h oY c χ hχ K WY hEnorm hε hsrc hside hfr hc hχV hχU

/-- Below the common cap, the positive heat-side kernel is exactly the supplied
collar kernel plus the actual closed Hodge heat kernel with the fixed nested partition. -/
theorem productNeckHeatSide_kernel_plus {t : ℝ} (ht : 0 < t) (ht' : t < 1/4) (x y : K) :
    (Hs).Q₁ t x y =
      B08.collarKernel W c (Collar.cylKernel4 WY W h oY c c.symm)
        (projPlusW W g o) (neckChi (ε/2)) (neckChi ((ε/2)/4)) K t x y +
      B08.interiorKernel W (closedHodgeHeatKernels W g o) (projPlusW W g o)
        (K.indicator (fun z => 1-neckWeight c (neckChi ((ε/2)/16)) z))
        (K.indicator (fun z => 1-neckWeight c (neckChi ((ε/2)/4)) z)) K t x y := by
  change ((heatTimeExtend (1/2) _ t : K → K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n) x y +
    (heatTimeExtend (1/2) _ t : K → K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n) x y) = _
  rw [heatTimeExtend_of_pos_of_le _ ht (show t ≤ 1/2 by linarith),
    heatTimeExtend_of_pos_of_le _ ht (show t ≤ 1/2 by linarith)]

/-- The negative heat-side kernel uses the genuine adjoint collar kernel, including
its Neumann zero mode, and the same interior source partition. -/
theorem productNeckHeatSide_kernel_minus {t : ℝ} (ht : 0 < t) (ht' : t < 1/4) (x y : K) :
    (Hs).Q₂ t x y =
      B08.collarKernel W c (Collar.cylKernel4Minus WY W h oY c c.symm)
        (projMinusW W g o) (neckChi (ε/2)) (neckChi ((ε/2)/4)) K t x y +
      B08.interiorKernel W (closedHodgeHeatKernels W g o) (projMinusW W g o)
        (K.indicator (fun z => 1-neckWeight c (neckChi ((ε/2)/16)) z))
        (K.indicator (fun z => 1-neckWeight c (neckChi ((ε/2)/4)) z)) K t x y := by
  change ((heatTimeExtend (1/2) _ t : K → K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n) x y +
    (heatTimeExtend (1/2) _ t : K → K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n) x y) = _
  rw [heatTimeExtend_of_pos_of_le _ ht (show t ≤ 1/2 by linarith),
    heatTimeExtend_of_pos_of_le _ ht (show t ≤ 1/2 by linarith)]

end Equations

end IndexTheory.A4Geom
