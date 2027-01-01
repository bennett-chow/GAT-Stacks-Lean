import IndexTheory.Index.H3GraphSupport
import IndexTheory.Index.H4GraphMollifier

/-! A common compact buffer for every jet through order four of the same
mollified input and actual first-order output, with genuine local coefficients. -/
noncomputable section
namespace IndexTheory.Index.H4GraphSupport
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open FirstOrderGraphMollification L2ApproximateIdentity H3GraphMollifier
open CoefficientExtension SupportedMollification H4GraphMollifier
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The SAME derived compact buffer contains both graph entries and every
actual classical ordered jet through order four, all genuinely in L2. -/
theorem exists_mollified_graph_fourth_jet_support_buffer
    (U : Lp V 2 (volume : Measure E))
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b)
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hUs : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ L : Set E, IsCompact L ∧ L ⊆ Ω ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        let s := mollify volume ρ ε U
        let f := firstOrder a b dirs s
        ContDiff ℝ ∞ s ∧ ContDiff ℝ ∞ f ∧
        (MemLp s 2 volume ∧ tsupport s ⊆ L) ∧
        (MemLp f 2 volume ∧ tsupport f ⊆ L) ∧
        (∀ i,
          (MemLp (fun y => fderiv ℝ s y (dirs i)) 2 volume ∧ tsupport (fun y => fderiv ℝ s y (dirs i)) ⊆ L) ∧
          (MemLp (fun y => fderiv ℝ f y (dirs i)) 2 volume ∧ tsupport (fun y => fderiv ℝ f y (dirs i)) ⊆ L)) ∧
        (∀ i j,
          (MemLp (fun z => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) z (dirs j)) 2 volume ∧ tsupport (fun z => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) z (dirs j)) ⊆ L) ∧
          (MemLp (fun z => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) z (dirs j)) 2 volume ∧ tsupport (fun z => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) z (dirs j)) ⊆ L)) ∧
        (∀ i j k,
          (MemLp (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) z (dirs j)) t (dirs k)) 2 volume ∧ tsupport (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) z (dirs j)) t (dirs k)) ⊆ L) ∧
          (MemLp (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) z (dirs j)) t (dirs k)) 2 volume ∧ tsupport (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) z (dirs j)) t (dirs k)) ⊆ L)) ∧
        (∀ i j k l,
          (MemLp (fun p => fderiv ℝ (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) z (dirs j)) t (dirs k)) p (dirs l)) 2 volume ∧ tsupport (fun p => fderiv ℝ (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) z (dirs j)) t (dirs k)) p (dirs l)) ⊆ L) ∧
          (MemLp (fun p => fderiv ℝ (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) z (dirs j)) t (dirs k)) p (dirs l)) 2 volume ∧ tsupport (fun p => fderiv ℝ (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) z (dirs j)) t (dirs k)) p (dirs l)) ⊆ L)) := by
  obtain ⟨ε₀, hε₀, L, hL, hLΩ, hbuf⟩ :=
    H3GraphSupport.exists_mollified_graph_third_jet_support_buffer U ha hb hK hΩ hKΩ hUs hρ hc
  refine ⟨ε₀, hε₀, L, hL, hLΩ, ?_⟩
  intro ε hε hεlt
  have h := hbuf ε hε hεlt
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2, ?_⟩
  intro i j k l
  have hs : ContDiff ℝ ∞ (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i)) z (dirs j)) t (dirs k)) :=
    ((((((h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hsc : HasCompactSupport (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i)) z (dirs j)) t (dirs k)) :=
    hL.of_isClosed_subset (isClosed_tsupport _) (h.2.2.2.2.2.2 i j k).1.2
  have hf : ContDiff ℝ ∞ (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) z (dirs j)) t (dirs k)) :=
    ((((((h.2.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hfc : HasCompactSupport (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) z (dirs j)) t (dirs k)) :=
    hL.of_isClosed_subset (isClosed_tsupport _) (h.2.2.2.2.2.2 i j k).2.2
  exact ⟨⟨((hs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hsc.fderiv_apply ℝ (dirs l)),
      (tsupport_fderiv_apply_subset ℝ (dirs l)).trans (h.2.2.2.2.2.2 i j k).1.2⟩,
    ⟨((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hfc.fderiv_apply ℝ (dirs l)),
      (tsupport_fderiv_apply_subset ℝ (dirs l)).trans (h.2.2.2.2.2.2 i j k).2.2⟩⟩

/-- Genuine local coefficients and compactly supported actual weak entries
produce one common buffer with L2 jets through four and all ten limits of the
SAME canonical mollification and original first-order output. -/
theorem exists_supported_local_h4_graph_mollification
    (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U4 : Fin d → Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (F : Lp W 2 (volume : Measure E))
    (F1 : Fin d → Lp W 2 (volume : Measure E))
    (F2 : Fin d → Fin d → Lp W 2 (volume : Measure E))
    (F3 : Fin d → Fin d → Fin d → Lp W 2 (volume : Measure E))
    (F4 : Fin d → Fin d → Fin d → Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (U1 r x)) (fun x => L (U x)) Set.univ)
    (hU1 : ∀ r s (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (U2 r s x)) (fun x => L (U1 r x)) Set.univ)
    (hU2 : ∀ r s t (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv t
      (fun x => L (U3 r s t x)) (fun x => L (U2 r s x)) Set.univ)
    (hU3 : ∀ r s t v (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv v
      (fun x => L (U4 r s t v x)) (fun x => L (U3 r s t x)) Set.univ)
    (hF : ∀ r (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (F1 r x)) (fun x => L (F x)) Set.univ)
    (hF1 : ∀ r s (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (F2 r s x)) (fun x => L (F1 r x)) Set.univ)
    (hF2 : ∀ r s t (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv t
      (fun x => L (F3 r s t x)) (fun x => L (F2 r s x)) Set.univ)
    (hF3 : ∀ r s t v (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv v
      (fun x => L (F4 r s t v x)) (fun x => L (F3 r s t x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} {b : E → V →L[ℝ] W}
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (ha : ∀ r, ContDiffOn ℝ ∞ (a r) Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hUs : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    (hFs : ∀ᵐ x ∂volume, x ∉ K → F x = 0)
    (hw : WeightedFirstOrderDistribution.WeakEquationOn volume Ω a b dirs U F)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ L : Set E, IsCompact L ∧ L ⊆ Ω ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        let s := mollify volume ρ ε U
        let f := firstOrder a b dirs s
        ContDiff ℝ ∞ s ∧ ContDiff ℝ ∞ f ∧
        (MemLp s 2 volume ∧ tsupport s ⊆ L) ∧
        (MemLp f 2 volume ∧ tsupport f ⊆ L) ∧
        (∀ i,
          (MemLp (fun y => fderiv ℝ s y (dirs i)) 2 volume ∧ tsupport (fun y => fderiv ℝ s y (dirs i)) ⊆ L) ∧
          (MemLp (fun y => fderiv ℝ f y (dirs i)) 2 volume ∧ tsupport (fun y => fderiv ℝ f y (dirs i)) ⊆ L)) ∧
        (∀ i j,
          (MemLp (fun z => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) z (dirs j)) 2 volume ∧ tsupport (fun z => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) z (dirs j)) ⊆ L) ∧
          (MemLp (fun z => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) z (dirs j)) 2 volume ∧ tsupport (fun z => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) z (dirs j)) ⊆ L)) ∧
        (∀ i j k,
          (MemLp (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) z (dirs j)) t (dirs k)) 2 volume ∧ tsupport (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) z (dirs j)) t (dirs k)) ⊆ L) ∧
          (MemLp (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) z (dirs j)) t (dirs k)) 2 volume ∧ tsupport (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) z (dirs j)) t (dirs k)) ⊆ L)) ∧
        (∀ i j k l,
          (MemLp (fun p => fderiv ℝ (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) z (dirs j)) t (dirs k)) p (dirs l)) 2 volume ∧ tsupport (fun p => fderiv ℝ (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) z (dirs j)) t (dirs k)) p (dirs l)) ⊆ L) ∧
          (MemLp (fun p => fderiv ℝ (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) z (dirs j)) t (dirs k)) p (dirs l)) 2 volume ∧ tsupport (fun p => fderiv ℝ (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) z (dirs j)) t (dirs k)) p (dirs l)) ⊆ L))) ∧
    Tendsto (fun ε : ℝ => eLpNorm (mollify volume ρ ε U - ⇑U) 2 volume) (𝓝[>] 0) (𝓝 0) ∧
    (∀ i, Tendsto (fun ε : ℝ => eLpNorm ((fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i)) - ⇑(U1 i)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j, Tendsto (fun ε : ℝ => eLpNorm ((fun z => fderiv ℝ ((fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i))) z (dirs j)) - ⇑(U2 i j)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j k, Tendsto (fun ε : ℝ => eLpNorm ((fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i))) z (dirs j))) q (dirs k)) - ⇑(U3 i j k)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j k l, Tendsto (fun ε : ℝ => eLpNorm ((fun t => fderiv ℝ ((fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i))) z (dirs j))) q (dirs k))) t (dirs l)) - ⇑(U4 i j k l)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε : ℝ => eLpNorm (firstOrder a b dirs (mollify volume ρ ε U) - ⇑F) 2 volume) (𝓝[>] 0) (𝓝 0) ∧
    (∀ i, Tendsto (fun ε : ℝ => eLpNorm ((fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) - ⇑(F1 i)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j, Tendsto (fun ε : ℝ => eLpNorm ((fun z => fderiv ℝ ((fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i))) z (dirs j)) - ⇑(F2 i j)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j k, Tendsto (fun ε : ℝ => eLpNorm ((fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i))) z (dirs j))) q (dirs k)) - ⇑(F3 i j k)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j k l, Tendsto (fun ε : ℝ => eLpNorm ((fun t => fderiv ℝ ((fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i))) z (dirs j))) q (dirs k))) t (dirs l)) - ⇑(F4 i j k l)) 2 volume) (𝓝[>] 0) (𝓝 0)) := by
  let ae : Fin d → E → V →L[ℝ] W := fun r => compactExtension hK hΩ hKΩ (a r)
  let be : E → V →L[ℝ] W := compactExtension hK hΩ hKΩ b
  have hae : ∀ r, ContDiff ℝ ∞ (ae r) := fun r => contDiff_compactExtension hK hΩ hKΩ (ha r)
  have haec : ∀ r, HasCompactSupport (ae r) := fun r => hasCompactSupport_compactExtension hK hΩ hKΩ (a r)
  have hbe : ContDiff ℝ ∞ be := contDiff_compactExtension hK hΩ hKΩ hb
  have hbec : HasCompactSupport be := hasCompactSupport_compactExtension hK hΩ hKΩ b
  have hwe : WeakEquation volume ae be dirs U F :=
    LocalGlobalWeakEquation.weakEquation_compactExtension_of_local_tests volume a b dirs U F
      hK hΩ hKΩ hUs hFs hw
  obtain ⟨O,hO,hKO,hηO⟩ := eventually_nhdsSet_iff_exists.mp
    (compactCutoff_spec hK hΩ hKΩ).2.2.2.1
  obtain ⟨ε₀,hε₀,L,hL,hLO,hbuf⟩ := exists_mollified_graph_fourth_jet_support_buffer
    U hae hbe hK (hO.inter hΩ) (fun x hx => ⟨hKO hx,hKΩ hx⟩) hUs hρ hc
  have he (ε : ℝ) (hε : 0 < ε) (hεlt : ε < ε₀) :
      firstOrder ae be dirs (mollify volume ρ ε U) = firstOrder a b dirs (mollify volume ρ ε U) := by
    have hs := (hbuf ε hε hεlt).2.2.1.2
    apply firstOrder_eq_of_coefficients_eq_on_tsupport
    · intro x hx r
      have hxO := (hLO (hs hx)).1
      simp only [ae, compactExtension, hηO x hxO, one_smul]
    · intro x hx
      have hxO := (hLO (hs hx)).1
      simp only [be, compactExtension, hηO x hxO, one_smul]
  have hg := tendsto_h4_graph_mollify U U1 U2 U3 U4 F F1 F2 F3 F4
    hU hU1 hU2 hU3 hF hF1 hF2 hF3 hae haec hbe hbec hwe hρ hc hn hm
  refine ⟨⟨ε₀,hε₀,L,hL,fun x hx => (hLO hx).2,?_⟩,
    hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2.1,?_,?_,?_,?_,?_⟩
  · intro ε hε hεlt
    simpa only [he ε hε hεlt] using hbuf ε hε hεlt
  · apply hg.2.2.2.2.2.1.congr'
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    rw [he ε hε hεlt]
  · intro i
    apply (hg.2.2.2.2.2.2.1 i).congr'
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    rw [he ε hε hεlt]
  · intro i j
    apply (hg.2.2.2.2.2.2.2.1 i j).congr'
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    rw [he ε hε hεlt]
  · intro i j k
    apply (hg.2.2.2.2.2.2.2.2.1 i j k).congr'
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    rw [he ε hε hεlt]
  · intro i j k l
    apply (hg.2.2.2.2.2.2.2.2.2 i j k l).congr'
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    rw [he ε hε hεlt]

end IndexTheory.Index.H4GraphSupport
