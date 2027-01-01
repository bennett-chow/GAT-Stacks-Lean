import IndexTheory.Index.H4GraphSupport
import IndexTheory.Index.FourthJetReciprocal
import IndexTheory.Index.ThirdJetScalarMultiplier
import IndexTheory.Index.SecondJetScalarMultiplier

/-! The existing weighted local equation and smooth-test conjugation produce
one actual unweighted smooth graph family with convergence of all ordered fourth jets.
The reciprocal is fixed on the union of the original support and its buffer. -/
noncomputable section
set_option maxHeartbeats 5000000
namespace IndexTheory.Index.UnweightedH4GraphAdapter
open MeasureTheory Filter Set
open FirstOrderGraphMollification L2ApproximateIdentity CoefficientExtension
open UnweightedGraphAdapter FirstJetScalarMultiplier SecondJetScalarMultiplier
open ThirdMatrixProduct (directional orderedJets)
open scoped ContDiff Topology ENNReal
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

/-- The true weighted local weak equation gives supported unweighted smooth
approximants whose value AND actual operator image converge with every first, second, third
and ordered fourth jet. The geometric conjugation identity is the same explicit universal smooth
test input as in the established L2 adapter. -/
theorem exists_unweighted_local_h4_graph_mollification
    (a aT : Fin d → E → V →L[ℝ] W) (b bT : E → V →L[ℝ] W)
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (haT : ∀ j, ContDiffOn ℝ ∞ (aT j) Ω) (hbT : ContDiffOn ℝ ∞ bT Ω)
    {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) (hpos : ∀ x ∈ Ω, 0 < w x)
    (hconj : ∀ ψ : E → V, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      firstOrder aT bT dirs (fun x => w x • ψ x) = fun x => w x • firstOrder a b dirs ψ x)
    (U WU : Lp V 2 (volume : Measure E)) (Uj WUj : Fin d → Lp V 2 (volume : Measure E))
    (Urr WUrr : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 WU3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U4 WU4 : Fin d → Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (F WF : Lp W 2 (volume : Measure E)) (Fj WFj : Fin d → Lp W 2 (volume : Measure E))
    (Frr WFrr : Fin d → Fin d → Lp W 2 (volume : Measure E))
    (F3 WF3 : Fin d → Fin d → Fin d → Lp W 2 (volume : Measure E))
    (F4 WF4 : Fin d → Fin d → Fin d → Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : ∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fj j x)) (fun x => L (F x)) Set.univ)
    (hWU : ∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (WUj j x)) (fun x => L (WU x)) Set.univ)
    (hWF : ∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (WFj j x)) (fun x => L (WF x)) Set.univ)
    (hU2 : ∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Urr i j x)) (fun x => L (Uj i x)) Set.univ)
    (hF2 : ∀ i j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Frr i j x)) (fun x => L (Fj i x)) Set.univ)
    (hWU2 : ∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (WUrr i j x)) (fun x => L (WUj i x)) Set.univ)
    (hWF2 : ∀ i j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (WFrr i j x)) (fun x => L (WFj i x)) Set.univ)
    (hU3 : ∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (U3 i j k x)) (fun x => L (Urr i j x)) Set.univ)
    (hF3 : ∀ i j k (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (F3 i j k x)) (fun x => L (Frr i j x)) Set.univ)
    (hWU3 : ∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (WU3 i j k x)) (fun x => L (WUrr i j x)) Set.univ)
    (hWF3 : ∀ i j k (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (WF3 i j k x)) (fun x => L (WFrr i j x)) Set.univ)
    (hU4 : ∀ i j k l (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (U4 i j k l x)) (fun x => L (U3 i j k x)) Set.univ)
    (hF4 : ∀ i j k l (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (F4 i j k l x)) (fun x => L (F3 i j k x)) Set.univ)
    (hWU4 : ∀ i j k l (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (WU4 i j k l x)) (fun x => L (WU3 i j k x)) Set.univ)
    (hWF4 : ∀ i j k l (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (WF4 i j k l x)) (fun x => L (WF3 i j k x)) Set.univ)
    (hUK : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    (hFK : ∀ᵐ x ∂volume, x ∉ K → F x = 0)
    (hWUeq : (⇑WU : E → V) =ᵐ[volume] fun x => w x • U x)
    (hWFeq : (⇑WF : E → W) =ᵐ[volume] fun x => w x • F x)
    (hWUjeq : ∀ j, (⇑(WUj j) : E → V) =ᵐ[volume]
      fun x => fderiv ℝ w x (dirs j) • U x + w x • Uj j x)
    (hWFjeq : ∀ j, (⇑(WFj j) : E → W) =ᵐ[volume]
      fun x => fderiv ℝ w x (dirs j) • F x + w x • Fj j x)
    (hWUrreq : ∀ i j, (⇑(WUrr i j) : E → V) =ᵐ[volume] fun x =>
      fderiv ℝ (fun y => fderiv ℝ w y (dirs i)) x (dirs j) • U x +
        fderiv ℝ w x (dirs i) • Uj j x + fderiv ℝ w x (dirs j) • Uj i x +
          w x • Urr i j x)
    (hWFrreq : ∀ i j, (⇑(WFrr i j) : E → W) =ᵐ[volume] fun x =>
      fderiv ℝ (fun y => fderiv ℝ w y (dirs i)) x (dirs j) • F x +
        fderiv ℝ w x (dirs i) • Fj j x + fderiv ℝ w x (dirs j) • Fj i x +
          w x • Frr i j x)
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
        (∀ j, MemLp (fun x => fderiv ℝ (ψ ε) x (dirs j)) 2 volume ∧
          MemLp (fun x => fderiv ℝ (firstOrder a b dirs (ψ ε)) x (dirs j)) 2 volume) ∧
        ∀ i j, MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ (ψ ε) y (dirs i)) x (dirs j)) 2 volume ∧
          MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ (firstOrder a b dirs (ψ ε)) y (dirs i)) x (dirs j)) 2 volume) ∧
      Tendsto (fun ε : ℝ => eLpNorm (ψ ε - ⇑U) 2 volume) (𝓝[>] 0) (𝓝 0) ∧
      (∀ j, Tendsto (fun ε : ℝ => eLpNorm
        ((fun x => fderiv ℝ (ψ ε) x (dirs j)) - ⇑(Uj j)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ i j, Tendsto (fun ε : ℝ => eLpNorm
        ((fun x => fderiv ℝ (fun y => fderiv ℝ (ψ ε) y (dirs i)) x (dirs j)) - ⇑(Urr i j))
          2 volume) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ i j k, Tendsto (fun ε : ℝ => eLpNorm
        (directional (dirs k) (directional (dirs j) (directional (dirs i) (ψ ε))) - ⇑(U3 i j k))
          2 volume) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ i j k l, Tendsto (fun ε : ℝ => eLpNorm
        (directional (dirs l) (directional (dirs k) (directional (dirs j) (directional (dirs i)
          (ψ ε)))) - ⇑(U4 i j k l)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
      Tendsto (fun ε : ℝ => eLpNorm (firstOrder a b dirs (ψ ε) - ⇑F) 2 volume)
        (𝓝[>] 0) (𝓝 0) ∧
      (∀ j, Tendsto (fun ε : ℝ => eLpNorm
        ((fun x => fderiv ℝ (firstOrder a b dirs (ψ ε)) x (dirs j)) - ⇑(Fj j))
          2 volume) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ i j, Tendsto (fun ε : ℝ => eLpNorm
        ((fun x => fderiv ℝ (fun y => fderiv ℝ (firstOrder a b dirs (ψ ε)) y (dirs i)) x (dirs j)) - ⇑(Frr i j))
          2 volume) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ i j k, Tendsto (fun ε : ℝ => eLpNorm
        (directional (dirs k) (directional (dirs j) (directional (dirs i)
          (firstOrder a b dirs (ψ ε)))) - ⇑(F3 i j k)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ i j k l, Tendsto (fun ε : ℝ => eLpNorm
        (directional (dirs l) (directional (dirs k) (directional (dirs j) (directional (dirs i)
          (firstOrder a b dirs (ψ ε))))) - ⇑(F4 i j k l)) 2 volume) (𝓝[>] 0) (𝓝 0)) := by
  have hWUK : ∀ᵐ x ∂volume, x ∉ K → WU x = 0 := by
    filter_upwards [hWUeq,hUK] with x he hs
    intro hx
    rw [he,hs hx,smul_zero]
  have hWFK : ∀ᵐ x ∂volume, x ∉ K → WF x = 0 := by
    filter_upwards [hWFeq,hFK] with x he hs
    intro hx
    rw [he,hs hx,smul_zero]
  obtain ⟨⟨ε₀,hε₀,L₀,hL₀,hL₀Ω,hbuf⟩,hv,hvj,hvrr,hv3,hv4,hf,hfj,hfrr,hf3,hf4⟩ :=
    H4GraphSupport.exists_supported_local_h4_graph_mollification
      WU WUj WUrr WU3 WU4 WF WFj WFrr WF3 WF4 hWU hWU2 hWU3 hWU4 hWF hWF2 hWF3 hWF4
      hK hΩ hKΩ haT hbT hWUK hWFK hEq hρ hc hn hm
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
  have hUrrK (i j) : ∀ᵐ x ∂volume, x ∉ L → Urr i j x = 0 :=
    WeakPartialSupport.ae_zero_off_closed_of_weak_partial j (Uj i) (Urr i j)
      (hU2 i j) hL.isClosed (hUjK i)
  have hFrrK (i j) : ∀ᵐ x ∂volume, x ∉ L → Frr i j x = 0 :=
    WeakPartialSupport.ae_zero_off_closed_of_weak_partial j (Fj i) (Frr i j)
      (hF2 i j) hL.isClosed (hFjK i)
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
      (∀ j, MemLp (fun x => fderiv ℝ (ψ ε) x (dirs j)) 2 volume ∧
        MemLp (fun x => fderiv ℝ (firstOrder a b dirs (ψ ε)) x (dirs j)) 2 volume) ∧
      ∀ i j, MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ (ψ ε) y (dirs i)) x (dirs j)) 2 volume ∧
        MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ (firstOrder a b dirs (ψ ε)) y (dirs i)) x (dirs j)) 2 volume := by
    obtain ⟨hs,hfs,hsv,_,_,_⟩ := hbuf ε hε hεlt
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
      hfsm.continuous.memLp_of_hasCompactSupport hfc,?_,?_⟩
    · intro j
      exact ⟨((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          (hψc.fderiv_apply ℝ (dirs j)),
        ((hfsm.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          (hfc.fderiv_apply ℝ (dirs j))⟩
    · intro i j
      have hs1 : ContDiff ℝ ∞ (fun y => fderiv ℝ (ψ ε) y (dirs i)) := (hψ.fderiv_right (by simp)).clm_apply (contDiff_const (c := dirs i))
      have hf1 : ContDiff ℝ ∞ (fun y => fderiv ℝ (firstOrder a b dirs (ψ ε)) y (dirs i)) := (hfsm.fderiv_right (by simp)).clm_apply (contDiff_const (c := dirs i))
      exact ⟨((hs1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          ((hψc.fderiv_apply ℝ (dirs i)).fderiv_apply ℝ (dirs j)),
        ((hf1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          ((hfc.fderiv_apply ℝ (dirs i)).fderiv_apply ℝ (dirs j))⟩
  have hPv : ∀ᶠ ε : ℝ in 𝓝[>] 0, firstOrder a b dirs (ψ ε) =
      (fun x => r x • firstOrder aT bT dirs (mollify volume ρ ε WU) x) :=
    hevent.mono fun ε he => (htests ε he.1 he.2).2.2.2.2.2.2.1
  have hsjet (j) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ContDiff ℝ 1 (mollify volume ρ ε WU) ∧ MemLp (mollify volume ρ ε WU) 2 volume ∧
        MemLp (fun x => fderiv ℝ (mollify volume ρ ε WU) x (dirs j)) 2 volume := by
    filter_upwards [hevent] with ε he
    have hh := hbuf ε he.1 he.2
    exact ⟨hh.1.of_le (by simp),hh.2.2.1.1,(hh.2.2.2.2.1 j).1.1⟩
  have hfjet (j) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ContDiff ℝ 1 (firstOrder aT bT dirs (mollify volume ρ ε WU)) ∧
        MemLp (firstOrder aT bT dirs (mollify volume ρ ε WU)) 2 volume ∧
        MemLp (fun x => fderiv ℝ (firstOrder aT bT dirs (mollify volume ρ ε WU)) x (dirs j))
          2 volume := by
    filter_upwards [hevent] with ε he
    have hh := hbuf ε he.1 he.2
    exact ⟨hh.2.1.of_le (by simp),hh.2.2.2.1.1,(hh.2.2.2.2.1 j).2.1⟩
  have hsjet2 (i j) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ContDiff ℝ ∞ (mollify volume ρ ε WU) ∧ MemLp (mollify volume ρ ε WU) 2 volume ∧
        MemLp (fun x => fderiv ℝ (mollify volume ρ ε WU) x (dirs i)) 2 volume ∧
        MemLp (fun x => fderiv ℝ (mollify volume ρ ε WU) x (dirs j)) 2 volume ∧
        MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ (mollify volume ρ ε WU) y (dirs i)) x (dirs j)) 2 volume := by
    filter_upwards [hevent] with ε he
    have hh := hbuf ε he.1 he.2
    exact ⟨hh.1,hh.2.2.1.1,(hh.2.2.2.2.1 i).1.1,
      (hh.2.2.2.2.1 j).1.1,(hh.2.2.2.2.2.1 i j).1.1⟩
  have hfjet2 (i j) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ContDiff ℝ ∞ (firstOrder aT bT dirs (mollify volume ρ ε WU)) ∧ MemLp (firstOrder aT bT dirs (mollify volume ρ ε WU)) 2 volume ∧
        MemLp (fun x => fderiv ℝ (firstOrder aT bT dirs (mollify volume ρ ε WU)) x (dirs i)) 2 volume ∧
        MemLp (fun x => fderiv ℝ (firstOrder aT bT dirs (mollify volume ρ ε WU)) x (dirs j)) 2 volume ∧
        MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ (firstOrder aT bT dirs (mollify volume ρ ε WU)) y (dirs i)) x (dirs j)) 2 volume := by
    filter_upwards [hevent] with ε he
    have hh := hbuf ε he.1 he.2
    exact ⟨hh.2.1,hh.2.2.2.1.1,(hh.2.2.2.2.1 i).2.1,
      (hh.2.2.2.2.1 j).2.1,(hh.2.2.2.2.2.1 i j).2.1⟩
  have hsjet3 (i j k) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ContDiff ℝ ∞ (mollify volume ρ ε WU) ∧
      ∀ p, MemLp (orderedJets (dirs i) (dirs j) (dirs k) (mollify volume ρ ε WU) p) 2 volume := by
    filter_upwards [hevent] with ε he
    have hh := hbuf ε he.1 he.2
    refine ⟨hh.1,fun p => ?_⟩
    fin_cases p
    · exact hh.2.2.1.1
    · exact (hh.2.2.2.2.1 i).1.1
    · exact (hh.2.2.2.2.1 j).1.1
    · exact (hh.2.2.2.2.1 k).1.1
    · exact (hh.2.2.2.2.2.1 i j).1.1
    · exact (hh.2.2.2.2.2.1 i k).1.1
    · exact (hh.2.2.2.2.2.1 j k).1.1
    · exact (hh.2.2.2.2.2.2.1 i j k).1.1
  have hfjet3 (i j k) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ContDiff ℝ ∞ (firstOrder aT bT dirs (mollify volume ρ ε WU)) ∧
      ∀ p, MemLp (orderedJets (dirs i) (dirs j) (dirs k) (firstOrder aT bT dirs (mollify volume ρ ε WU)) p) 2 volume := by
    filter_upwards [hevent] with ε he
    have hh := hbuf ε he.1 he.2
    refine ⟨hh.2.1,fun p => ?_⟩
    fin_cases p
    · exact hh.2.2.2.1.1
    · exact (hh.2.2.2.2.1 i).2.1
    · exact (hh.2.2.2.2.1 j).2.1
    · exact (hh.2.2.2.2.1 k).2.1
    · exact (hh.2.2.2.2.2.1 i j).2.1
    · exact (hh.2.2.2.2.2.1 i k).2.1
    · exact (hh.2.2.2.2.2.1 j k).2.1
    · exact (hh.2.2.2.2.2.2.1 i j k).2.1
  have hsjet4 (i j k l) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ContDiff ℝ ∞ (mollify volume ρ ε WU) ∧
      ∀ p, MemLp (FourthMatrixProduct.orderedJets (dirs i) (dirs j) (dirs k) (dirs l) (mollify volume ρ ε WU) p) 2 volume := by
    filter_upwards [hevent] with ε he
    have hh := hbuf ε he.1 he.2
    refine ⟨hh.1,fun p => ?_⟩
    fin_cases p
    · exact hh.2.2.1.1
    · exact (hh.2.2.2.2.1 i).1.1
    · exact (hh.2.2.2.2.1 j).1.1
    · exact (hh.2.2.2.2.1 k).1.1
    · exact (hh.2.2.2.2.2.1 i j).1.1
    · exact (hh.2.2.2.2.2.1 i k).1.1
    · exact (hh.2.2.2.2.2.1 j k).1.1
    · exact (hh.2.2.2.2.2.2.1 i j k).1.1
    · exact (hh.2.2.2.2.1 l).1.1
    · exact (hh.2.2.2.2.2.1 i l).1.1
    · exact (hh.2.2.2.2.2.1 j l).1.1
    · exact (hh.2.2.2.2.2.1 k l).1.1
    · exact (hh.2.2.2.2.2.2.1 i j l).1.1
    · exact (hh.2.2.2.2.2.2.1 i k l).1.1
    · exact (hh.2.2.2.2.2.2.1 j k l).1.1
    · exact (hh.2.2.2.2.2.2.2 i j k l).1.1
  have hfjet4 (i j k l) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ContDiff ℝ ∞ (firstOrder aT bT dirs (mollify volume ρ ε WU)) ∧
      ∀ p, MemLp (FourthMatrixProduct.orderedJets (dirs i) (dirs j) (dirs k) (dirs l) (firstOrder aT bT dirs (mollify volume ρ ε WU)) p) 2 volume := by
    filter_upwards [hevent] with ε he
    have hh := hbuf ε he.1 he.2
    refine ⟨hh.2.1,fun p => ?_⟩
    fin_cases p
    · exact hh.2.2.2.1.1
    · exact (hh.2.2.2.2.1 i).2.1
    · exact (hh.2.2.2.2.1 j).2.1
    · exact (hh.2.2.2.2.1 k).2.1
    · exact (hh.2.2.2.2.2.1 i j).2.1
    · exact (hh.2.2.2.2.2.1 i k).2.1
    · exact (hh.2.2.2.2.2.1 j k).2.1
    · exact (hh.2.2.2.2.2.2.1 i j k).2.1
    · exact (hh.2.2.2.2.1 l).2.1
    · exact (hh.2.2.2.2.2.1 i l).2.1
    · exact (hh.2.2.2.2.2.1 j l).2.1
    · exact (hh.2.2.2.2.2.1 k l).2.1
    · exact (hh.2.2.2.2.2.2.1 i j l).2.1
    · exact (hh.2.2.2.2.2.2.1 i k l).2.1
    · exact (hh.2.2.2.2.2.2.1 j k l).2.1
    · exact (hh.2.2.2.2.2.2.2 i j k l).2.1
  have hvw : Tendsto (fun ε : ℝ => eLpNorm
      (mollify volume ρ ε WU - (fun x => w x • U x)) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    hv.congr fun _ => eLpNorm_congr_ae (EventuallyEq.rfl.sub hWUeq)
  have hfw : Tendsto (fun ε : ℝ => eLpNorm
      (firstOrder aT bT dirs (mollify volume ρ ε WU) - (fun x => w x • F x)) 2 volume)
      (𝓝[>] 0) (𝓝 0) :=
    hf.congr fun _ => eLpNorm_congr_ae (EventuallyEq.rfl.sub hWFeq)
  refine ⟨ε₀,hε₀,L,hL,hLΩ,subset_union_left,htests,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact tendsto_inverseExtension_eLpNorm volume hL hΩ hLΩ hw hpos (Lp.memLp U) hUK'
      (hevent.mono fun ε he => (hbuf ε he.1 he.2).2.2.1.1) hvw
  · intro j
    exact (tendsto_inverseExtension_firstJet volume hL hΩ hLΩ hw hpos (dirs j)
      U (Uj j) WU (WUj j) hUK' (hUjK j) hWUeq (hWUjeq j) (hsjet j) hv (hvj j)).2
  · intro i j
    exact tendsto_inverseExtension_secondJet volume hL hΩ hLΩ hw hpos (dirs i) (dirs j)
      U (Uj i) (Uj j) (Urr i j) WU (WUj i) (WUj j) (WUrr i j)
      hUK' (hUjK i) (hUjK j) (hUrrK i j) hWUeq (hWUjeq i) (hWUjeq j) (hWUrreq i j)
      (hsjet2 i j) hv (hvj i) (hvj j) (hvrr i j)
  · intro i j k
    apply ThirdJetScalarMultiplier.tendsto_inverseExtension_thirdJet
      U WU Uj WUj Urr WUrr U3 WU3 hU hU2 hU3 hWU hWU2 hWU3
      hL hΩ hLΩ hUK' hw hpos hWUeq i j k (hsjet3 i j k)
    intro p
    fin_cases p
    · exact hv
    · exact hvj i
    · exact hvj j
    · exact hvj k
    · exact hvrr i j
    · exact hvrr i k
    · exact hvrr j k
    · exact hv3 i j k
  · intro i j k l
    have hh := FourthJetReciprocal.tendsto_inverseExtension_fourthJet
      U WU Uj WUj Urr WUrr U3 WU3 U4 WU4 hU hU2 hU3 hU4 hWU hWU2 hWU3 hWU4
      hL hΩ hLΩ hUK' hw hpos hWUeq i j k l (hsjet4 i j k l)
    have hl : ∀ p : Fin 16, Tendsto (fun ε : ℝ => eLpNorm
        (FourthMatrixProduct.orderedJets (dirs i) (dirs j) (dirs k) (dirs l)
          (mollify volume ρ ε WU) p - ![⇑WU,⇑(WUj i),⇑(WUj j),⇑(WUj k),⇑(WUrr i j),⇑(WUrr i k),⇑(WUrr j k),⇑(WU3 i j k),⇑(WUj l),⇑(WUrr i l),⇑(WUrr j l),⇑(WUrr k l),⇑(WU3 i j l),⇑(WU3 i k l),⇑(WU3 j k l),⇑(WU4 i j k l)] p) 2 volume) (𝓝[>] 0) (𝓝 0) := by
      intro p
      fin_cases p
      · exact hv
      · exact hvj i
      · exact hvj j
      · exact hvj k
      · exact hvrr i j
      · exact hvrr i k
      · exact hvrr j k
      · exact hv3 i j k
      · exact hvj l
      · exact hvrr i l
      · exact hvrr j l
      · exact hvrr k l
      · exact hv3 i j l
      · exact hv3 i k l
      · exact hv3 j k l
      · exact hv4 i j k l
    exact hh hl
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

  · intro i j
    have hh := tendsto_inverseExtension_secondJet volume hL hΩ hLΩ hw hpos (dirs i) (dirs j)
      F (Fj i) (Fj j) (Frr i j) WF (WFj i) (WFj j) (WFrr i j)
      hFK' (hFjK i) (hFjK j) (hFrrK i j) hWFeq (hWFjeq i) (hWFjeq j) (hWFrreq i j)
      (hfjet2 i j) hf (hfj i) (hfj j) (hfrr i j)
    apply hh.congr'
    filter_upwards [hPv] with ε he
    rw [he]

  · intro i j k
    have hh := ThirdJetScalarMultiplier.tendsto_inverseExtension_thirdJet
      F WF Fj WFj Frr WFrr F3 WF3 hF hF2 hF3 hWF hWF2 hWF3
      hL hΩ hLΩ hFK' hw hpos hWFeq i j k (hfjet3 i j k)
    have hl : ∀ p : Fin 8, Tendsto (fun ε : ℝ => eLpNorm
        (orderedJets (dirs i) (dirs j) (dirs k)
          (firstOrder aT bT dirs (mollify volume ρ ε WU)) p -
            ![⇑WF,⇑(WFj i),⇑(WFj j),⇑(WFj k),⇑(WFrr i j),⇑(WFrr i k),
              ⇑(WFrr j k),⇑(WF3 i j k)] p) 2 volume) (𝓝[>] 0) (𝓝 0) := by
      intro p
      fin_cases p
      · exact hf
      · exact hfj i
      · exact hfj j
      · exact hfj k
      · exact hfrr i j
      · exact hfrr i k
      · exact hfrr j k
      · exact hf3 i j k
    apply (hh hl).congr'
    filter_upwards [hPv] with ε he
    rw [he]
  · intro i j k l
    have hh := FourthJetReciprocal.tendsto_inverseExtension_fourthJet
      F WF Fj WFj Frr WFrr F3 WF3 F4 WF4 hF hF2 hF3 hF4 hWF hWF2 hWF3 hWF4
      hL hΩ hLΩ hFK' hw hpos hWFeq i j k l (hfjet4 i j k l)
    have hl : ∀ p : Fin 16, Tendsto (fun ε : ℝ => eLpNorm
        (FourthMatrixProduct.orderedJets (dirs i) (dirs j) (dirs k) (dirs l)
          (firstOrder aT bT dirs (mollify volume ρ ε WU)) p - ![⇑WF,⇑(WFj i),⇑(WFj j),⇑(WFj k),⇑(WFrr i j),⇑(WFrr i k),⇑(WFrr j k),⇑(WF3 i j k),⇑(WFj l),⇑(WFrr i l),⇑(WFrr j l),⇑(WFrr k l),⇑(WF3 i j l),⇑(WF3 i k l),⇑(WF3 j k l),⇑(WF4 i j k l)] p) 2 volume) (𝓝[>] 0) (𝓝 0) := by
      intro p
      fin_cases p
      · exact hf
      · exact hfj i
      · exact hfj j
      · exact hfj k
      · exact hfrr i j
      · exact hfrr i k
      · exact hfrr j k
      · exact hf3 i j k
      · exact hfj l
      · exact hfrr i l
      · exact hfrr j l
      · exact hfrr k l
      · exact hf3 i j l
      · exact hf3 i k l
      · exact hf3 j k l
      · exact hf4 i j k l
    apply (hh hl).congr'
    filter_upwards [hPv] with ε he
    rw [he]

end IndexTheory.Index.UnweightedH4GraphAdapter
