import IndexTheory.Index.H1GraphMollifier
import IndexTheory.Index.FirstJetScalarMultiplier

/-! The existing weighted local equation and smooth-test conjugation produce
one actual unweighted smooth graph family with convergence of both first jets.
The reciprocal is fixed on the union of the original support and its buffer. -/
noncomputable section
set_option maxHeartbeats 5000000
namespace IndexTheory.Index.UnweightedH1GraphAdapter
open MeasureTheory Filter Set
open FirstOrderGraphMollification L2ApproximateIdentity CoefficientExtension
open UnweightedGraphAdapter FirstJetScalarMultiplier
open scoped ContDiff Topology ENNReal
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

/-- The true weighted local weak equation gives supported unweighted smooth
approximants whose value AND actual operator image converge with every first
jet. The geometric conjugation identity is the same explicit universal smooth
test input as in the established L2 adapter. -/
theorem exists_unweighted_local_h1_graph_mollification
    (a aT : Fin d → E → V →L[ℝ] W) (b bT : E → V →L[ℝ] W)
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (haT : ∀ j, ContDiffOn ℝ ∞ (aT j) Ω) (hbT : ContDiffOn ℝ ∞ bT Ω)
    {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) (hpos : ∀ x ∈ Ω, 0 < w x)
    (hconj : ∀ ψ : E → V, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      firstOrder aT bT dirs (fun x => w x • ψ x) = fun x => w x • firstOrder a b dirs ψ x)
    (U WU : Lp V 2 (volume : Measure E)) (Uj WUj : Fin d → Lp V 2 (volume : Measure E))
    (F WF : Lp W 2 (volume : Measure E)) (Fj WFj : Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : ∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fj j x)) (fun x => L (F x)) Set.univ)
    (hWU : ∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (WUj j x)) (fun x => L (WU x)) Set.univ)
    (hWF : ∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (WFj j x)) (fun x => L (WF x)) Set.univ)
    (hUK : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    (hFK : ∀ᵐ x ∂volume, x ∉ K → F x = 0)
    (hWUeq : (⇑WU : E → V) =ᵐ[volume] fun x => w x • U x)
    (hWFeq : (⇑WF : E → W) =ᵐ[volume] fun x => w x • F x)
    (hWUjeq : ∀ j, (⇑(WUj j) : E → V) =ᵐ[volume]
      fun x => fderiv ℝ w x (dirs j) • U x + w x • Uj j x)
    (hWFjeq : ∀ j, (⇑(WFj j) : E → W) =ᵐ[volume]
      fun x => fderiv ℝ w x (dirs j) • F x + w x • Fj j x)
    (hEq : WeightedFirstOrderDistribution.WeakEquationOn volume Ω aT bT dirs WU WF)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ L : Set E, ∃ hL : IsCompact L, ∃ hLΩ : L ⊆ Ω,
      K ⊆ L ∧
      let r := compactExtension hL hΩ hLΩ (fun x => (w x)⁻¹)
      let ψ := fun ε x => r x • mollify volume ρ ε WU x
      (∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ContDiff ℝ ∞ (ψ ε) ∧ HasCompactSupport (ψ ε) ∧ tsupport (ψ ε) ⊆ L ∧
        ContDiff ℝ ∞ (firstOrder a b dirs (ψ ε)) ∧
        HasCompactSupport (firstOrder a b dirs (ψ ε)) ∧
        tsupport (firstOrder a b dirs (ψ ε)) ⊆ L ∧
        firstOrder a b dirs (ψ ε) =
          (fun x => r x • firstOrder aT bT dirs (mollify volume ρ ε WU) x) ∧
        MemLp (ψ ε) 2 volume ∧ MemLp (firstOrder a b dirs (ψ ε)) 2 volume ∧
        ∀ j, MemLp (fun x => fderiv ℝ (ψ ε) x (dirs j)) 2 volume ∧
          MemLp (fun x => fderiv ℝ (firstOrder a b dirs (ψ ε)) x (dirs j)) 2 volume) ∧
      Tendsto (fun ε : ℝ => eLpNorm (ψ ε - ⇑U) 2 volume) (𝓝[>] 0) (𝓝 0) ∧
      (∀ j, Tendsto (fun ε : ℝ => eLpNorm
        ((fun x => fderiv ℝ (ψ ε) x (dirs j)) - ⇑(Uj j)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
      Tendsto (fun ε : ℝ => eLpNorm (firstOrder a b dirs (ψ ε) - ⇑F) 2 volume)
        (𝓝[>] 0) (𝓝 0) ∧
      (∀ j, Tendsto (fun ε : ℝ => eLpNorm
        ((fun x => fderiv ℝ (firstOrder a b dirs (ψ ε)) x (dirs j)) - ⇑(Fj j))
          2 volume) (𝓝[>] 0) (𝓝 0)) := by
  have hWUK : ∀ᵐ x ∂volume, x ∉ K → WU x = 0 := by
    filter_upwards [hWUeq,hUK] with x he hs
    intro hx
    rw [he,hs hx,smul_zero]
  have hWFK : ∀ᵐ x ∂volume, x ∉ K → WF x = 0 := by
    filter_upwards [hWFeq,hFK] with x he hs
    intro hx
    rw [he,hs hx,smul_zero]
  obtain ⟨⟨ε₀,hε₀,L₀,hL₀,hL₀Ω,hbuf⟩,hv,hvj,hf,hfj⟩ :=
    H1GraphMollifier.exists_supported_local_h1_graph_mollification
      WU WUj WF WFj hWU hWF hK hΩ hKΩ haT hbT hWUK hWFK hEq hρ hc hn hm
  let L := K ∪ L₀
  have hL : IsCompact L := hK.union hL₀
  have hLΩ : L ⊆ Ω := union_subset hKΩ hL₀Ω
  let r := compactExtension hL hΩ hLΩ (fun x => (w x)⁻¹)
  let ψ := fun ε x => r x • mollify volume ρ ε WU x
  have hr : ContDiff ℝ ∞ r := contDiff_compactExtension hL hΩ hLΩ
    (hw.inv fun x hx => (hpos x hx).ne')
  have hUK' : ∀ᵐ x ∂volume, x ∉ L → U x = 0 :=
    hUK.mono fun x hx hn => hx (fun h => hn (Or.inl h))
  have hFK' : ∀ᵐ x ∂volume, x ∉ L → F x = 0 :=
    hFK.mono fun x hx hn => hx (fun h => hn (Or.inl h))
  have hUjK (j) : ∀ᵐ x ∂volume, x ∉ L → Uj j x = 0 :=
    WeakPartialSupport.ae_zero_off_closed_of_weak_partial j U (Uj j) (hU j) hL.isClosed hUK'
  have hFjK (j) : ∀ᵐ x ∂volume, x ∉ L → Fj j x = 0 :=
    WeakPartialSupport.ae_zero_off_closed_of_weak_partial j F (Fj j) (hF j) hL.isClosed hFK'
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < ε₀ :=
    eventually_mem_nhdsWithin.and ((eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds)
  have htests (ε : ℝ) (hε : 0 < ε) (hεlt : ε < ε₀) :
      ContDiff ℝ ∞ (ψ ε) ∧ HasCompactSupport (ψ ε) ∧ tsupport (ψ ε) ⊆ L ∧
      ContDiff ℝ ∞ (firstOrder a b dirs (ψ ε)) ∧
      HasCompactSupport (firstOrder a b dirs (ψ ε)) ∧
      tsupport (firstOrder a b dirs (ψ ε)) ⊆ L ∧
      firstOrder a b dirs (ψ ε) =
        (fun x => r x • firstOrder aT bT dirs (mollify volume ρ ε WU) x) ∧
      MemLp (ψ ε) 2 volume ∧ MemLp (firstOrder a b dirs (ψ ε)) 2 volume ∧
      ∀ j, MemLp (fun x => fderiv ℝ (ψ ε) x (dirs j)) 2 volume ∧
        MemLp (fun x => fderiv ℝ (firstOrder a b dirs (ψ ε)) x (dirs j)) 2 volume := by
    obtain ⟨hs,hfs,hsv,_,_⟩ := hbuf ε hε hεlt
    obtain ⟨hψ,hψL,hψc,_,hP⟩ := smooth_unweight_of_test_conjugation a b aT bT dirs
      hL hΩ hLΩ hw hpos hs (hsv.2.trans subset_union_right) hconj
    have hfsm : ContDiff ℝ ∞ (firstOrder a b dirs (ψ ε)) := by
      rw [hP]
      exact hr.smul hfs
    have hfL : tsupport (firstOrder a b dirs (ψ ε)) ⊆ L :=
      (SupportedMollification.tsupport_firstOrder_subset a b dirs _).trans hψL
    have hfc : HasCompactSupport (firstOrder a b dirs (ψ ε)) :=
      hL.of_isClosed_subset (isClosed_tsupport _) hfL
    refine ⟨hψ,hψc,hψL,hfsm,hfc,hfL,hP,hψ.continuous.memLp_of_hasCompactSupport hψc,
      hfsm.continuous.memLp_of_hasCompactSupport hfc,?_⟩
    intro j
    exact ⟨((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hψc.fderiv_apply ℝ (dirs j)),
      ((hfsm.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hfc.fderiv_apply ℝ (dirs j))⟩
  have hPv : ∀ᶠ ε : ℝ in 𝓝[>] 0, firstOrder a b dirs (ψ ε) =
      (fun x => r x • firstOrder aT bT dirs (mollify volume ρ ε WU) x) :=
    hevent.mono fun ε he => (htests ε he.1 he.2).2.2.2.2.2.2.1
  have hsjet (j) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ContDiff ℝ 1 (mollify volume ρ ε WU) ∧ MemLp (mollify volume ρ ε WU) 2 volume ∧
        MemLp (fun x => fderiv ℝ (mollify volume ρ ε WU) x (dirs j)) 2 volume := by
    filter_upwards [hevent] with ε he
    have hh := hbuf ε he.1 he.2
    exact ⟨hh.1.of_le (by simp),hh.2.2.1.1,(hh.2.2.2.2 j).1.1⟩
  have hfjet (j) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ContDiff ℝ 1 (firstOrder aT bT dirs (mollify volume ρ ε WU)) ∧
        MemLp (firstOrder aT bT dirs (mollify volume ρ ε WU)) 2 volume ∧
        MemLp (fun x => fderiv ℝ (firstOrder aT bT dirs (mollify volume ρ ε WU)) x (dirs j))
          2 volume := by
    filter_upwards [hevent] with ε he
    have hh := hbuf ε he.1 he.2
    exact ⟨hh.2.1.of_le (by simp),hh.2.2.2.1.1,(hh.2.2.2.2 j).2.1⟩
  have hvw : Tendsto (fun ε : ℝ => eLpNorm
      (mollify volume ρ ε WU - (fun x => w x • U x)) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    hv.congr fun _ => eLpNorm_congr_ae (EventuallyEq.rfl.sub hWUeq)
  have hfw : Tendsto (fun ε : ℝ => eLpNorm
      (firstOrder aT bT dirs (mollify volume ρ ε WU) - (fun x => w x • F x)) 2 volume)
      (𝓝[>] 0) (𝓝 0) :=
    hf.congr fun _ => eLpNorm_congr_ae (EventuallyEq.rfl.sub hWFeq)
  refine ⟨ε₀,hε₀,L,hL,hLΩ,subset_union_left,htests,?_,?_,?_,?_⟩
  · exact tendsto_inverseExtension_eLpNorm volume hL hΩ hLΩ hw hpos (Lp.memLp U) hUK'
      (hevent.mono fun ε he => (hbuf ε he.1 he.2).2.2.1.1) hvw
  · intro j
    exact (tendsto_inverseExtension_firstJet volume hL hΩ hLΩ hw hpos (dirs j)
      U (Uj j) WU (WUj j) hUK' (hUjK j) hWUeq (hWUjeq j) (hsjet j) hv (hvj j)).2
  · have hh := tendsto_inverseExtension_eLpNorm volume hL hΩ hLΩ hw hpos (Lp.memLp F) hFK'
      (hevent.mono fun ε he => (hbuf ε he.1 he.2).2.2.2.1.1) hfw
    apply hh.congr'
    filter_upwards [hPv] with ε he
    rw [he]
  · intro j
    have hh := (tendsto_inverseExtension_firstJet volume hL hΩ hLΩ hw hpos (dirs j)
      F (Fj j) WF (WFj j) hFK' (hFjK j) hWFeq (hWFjeq j) (hfjet j) hf (hfj j)).2
    apply hh.congr'
    filter_upwards [hPv] with ε he
    rw [he]

/-- Choose one actual sequence from the SAME positive-scale mollifier family,
retaining one common compact support and all four value/first-jet limits. -/
theorem exists_unweighted_local_h1_graph_sequence
    (a aT : Fin d → E → V →L[ℝ] W) (b bT : E → V →L[ℝ] W)
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (haT : ∀ j, ContDiffOn ℝ ∞ (aT j) Ω) (hbT : ContDiffOn ℝ ∞ bT Ω)
    {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) (hpos : ∀ x ∈ Ω, 0 < w x)
    (hconj : ∀ ψ : E → V, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      firstOrder aT bT dirs (fun x => w x • ψ x) = fun x => w x • firstOrder a b dirs ψ x)
    (U WU : Lp V 2 (volume : Measure E)) (Uj WUj : Fin d → Lp V 2 (volume : Measure E))
    (F WF : Lp W 2 (volume : Measure E)) (Fj WFj : Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : ∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fj j x)) (fun x => L (F x)) Set.univ)
    (hWU : ∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (WUj j x)) (fun x => L (WU x)) Set.univ)
    (hWF : ∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (WFj j x)) (fun x => L (WF x)) Set.univ)
    (hUK : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    (hFK : ∀ᵐ x ∂volume, x ∉ K → F x = 0)
    (hWUeq : (⇑WU : E → V) =ᵐ[volume] fun x => w x • U x)
    (hWFeq : (⇑WF : E → W) =ᵐ[volume] fun x => w x • F x)
    (hWUjeq : ∀ j, (⇑(WUj j) : E → V) =ᵐ[volume]
      fun x => fderiv ℝ w x (dirs j) • U x + w x • Uj j x)
    (hWFjeq : ∀ j, (⇑(WFj j) : E → W) =ᵐ[volume]
      fun x => fderiv ℝ w x (dirs j) • F x + w x • Fj j x)
    (hEq : WeightedFirstOrderDistribution.WeakEquationOn volume Ω aT bT dirs WU WF)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    ∃ L : Set E, IsCompact L ∧ L ⊆ Ω ∧ K ⊆ L ∧ ∃ ψ : ℕ → E → V,
      (∀ n, ContDiff ℝ ∞ (ψ n) ∧ HasCompactSupport (ψ n) ∧ tsupport (ψ n) ⊆ L ∧
        ContDiff ℝ ∞ (firstOrder a b dirs (ψ n)) ∧
        HasCompactSupport (firstOrder a b dirs (ψ n)) ∧
        tsupport (firstOrder a b dirs (ψ n)) ⊆ L) ∧
      Tendsto (fun n => eLpNorm (ψ n - ⇑U) 2 volume) atTop (𝓝 0) ∧
      (∀ j, Tendsto (fun n => eLpNorm
        ((fun x => fderiv ℝ (ψ n) x (dirs j)) - ⇑(Uj j)) 2 volume) atTop (𝓝 0)) ∧
      Tendsto (fun n => eLpNorm (firstOrder a b dirs (ψ n) - ⇑F) 2 volume) atTop (𝓝 0) ∧
      (∀ j, Tendsto (fun n => eLpNorm
        ((fun x => fderiv ℝ (firstOrder a b dirs (ψ n)) x (dirs j)) - ⇑(Fj j)) 2 volume)
          atTop (𝓝 0)) := by
  obtain ⟨ε₀,hε₀,L,hL,hLΩ,hKL,ht,hv,hvj,hf,hfj⟩ :=
    exists_unweighted_local_h1_graph_mollification a aT b bT hK hΩ hKΩ haT hbT hw hpos hconj
      U WU Uj WUj F WF Fj WFj hU hF hWU hWF hUK hFK hWUeq hWFeq hWUjeq hWFjeq hEq hρ hc hn hm
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < ε₀ :=
    eventually_mem_nhdsWithin.and ((eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε,hε,hεall⟩ := Filter.exists_seq_forall_of_frequently hevent.frequently
  let ψ := fun n x => compactExtension hL hΩ hLΩ (fun y => (w y)⁻¹) x •
    mollify volume ρ (ε n) WU x
  refine ⟨L,hL,hLΩ,hKL,ψ,?_,hv.comp hε,fun j => (hvj j).comp hε,
    hf.comp hε,fun j => (hfj j).comp hε⟩
  intro n
  have hh := ht (ε n) (hεall n).1 (hεall n).2
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1⟩

end IndexTheory.Index.UnweightedH1GraphAdapter
