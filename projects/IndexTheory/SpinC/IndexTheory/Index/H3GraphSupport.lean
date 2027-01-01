import IndexTheory.Index.H3GraphMollifier

/-! A common compact buffer for every jet through order three of the same
mollified input and actual first-order output, with genuine local coefficients. -/
noncomputable section
namespace IndexTheory.Index.H3GraphSupport
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open FirstOrderGraphMollification L2ApproximateIdentity H3GraphMollifier
open CoefficientExtension SupportedMollification
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The SAME derived compact buffer contains both graph entries and every
actual classical ordered jet through order three, all genuinely in L2. -/
theorem exists_mollified_graph_third_jet_support_buffer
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
          (MemLp (fun x => fderiv ℝ s x (dirs i)) 2 volume ∧
            tsupport (fun x => fderiv ℝ s x (dirs i)) ⊆ L) ∧
          (MemLp (fun x => fderiv ℝ f x (dirs i)) 2 volume ∧
            tsupport (fun x => fderiv ℝ f x (dirs i)) ⊆ L)) ∧
        (∀ i j,
          (MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) x (dirs j)) 2 volume ∧
            tsupport (fun x => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) x (dirs j)) ⊆ L) ∧
          (MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) x (dirs j)) 2 volume ∧
            tsupport (fun x => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) x (dirs j)) ⊆ L) ) ∧
        ∀ i j k,
          (MemLp (fun x => fderiv ℝ (fun z => fderiv ℝ
              (fun y => fderiv ℝ s y (dirs i)) z (dirs j)) x (dirs k)) 2 volume ∧
            tsupport (fun x => fderiv ℝ (fun z => fderiv ℝ
              (fun y => fderiv ℝ s y (dirs i)) z (dirs j)) x (dirs k)) ⊆ L) ∧
          (MemLp (fun x => fderiv ℝ (fun z => fderiv ℝ
              (fun y => fderiv ℝ f y (dirs i)) z (dirs j)) x (dirs k)) 2 volume ∧
            tsupport (fun x => fderiv ℝ (fun z => fderiv ℝ
              (fun y => fderiv ℝ f y (dirs i)) z (dirs j)) x (dirs k)) ⊆ L) := by
  obtain ⟨ε₀, hε₀, L, hL, hLΩ, hbuf⟩ :=
    H2GraphMollifier.exists_mollified_graph_second_jet_support_buffer U ha hb hK hΩ hKΩ hUs hρ hc
  refine ⟨ε₀, hε₀, L, hL, hLΩ, ?_⟩
  intro ε hε hεlt
  have h := hbuf ε hε hεlt
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, ?_⟩
  intro i j k
  have hs : ContDiff ℝ ∞ (fun z => fderiv ℝ
      (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i)) z (dirs j)) :=
    (((h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞)
      (by simp)).clm_apply contDiff_const
  have hf : ContDiff ℝ ∞ (fun z => fderiv ℝ
      (fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) z (dirs j)) :=
    (((h.2.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞)
      (by simp)).clm_apply contDiff_const
  have hsc : HasCompactSupport (fun z => fderiv ℝ
      (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i)) z (dirs j)) :=
    hL.of_isClosed_subset (isClosed_tsupport _) (h.2.2.2.2.2 i j).1.2
  have hfc : HasCompactSupport (fun z => fderiv ℝ
      (fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) z (dirs j)) :=
    hL.of_isClosed_subset (isClosed_tsupport _) (h.2.2.2.2.2 i j).2.2
  exact ⟨⟨((hs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hsc.fderiv_apply ℝ (dirs k)),
      (tsupport_fderiv_apply_subset ℝ (dirs k)).trans (h.2.2.2.2.2 i j).1.2⟩,
    ⟨((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hfc.fderiv_apply ℝ (dirs k)),
      (tsupport_fderiv_apply_subset ℝ (dirs k)).trans (h.2.2.2.2.2 i j).2.2⟩⟩


/-- Local smooth coefficients and actual compactly supported weak entries
produce a single common buffer and all eight genuine ordered graph limits.
The compact extension agrees on a neighborhood of the entire buffer. -/
theorem exists_supported_local_h3_graph_mollification
    (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (F : Lp W 2 (volume : Measure E))
    (F1 : Fin d → Lp W 2 (volume : Measure E))
    (F2 : Fin d → Fin d → Lp W 2 (volume : Measure E))
    (F3 : Fin d → Fin d → Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (U1 r x)) (fun x => L (U x)) Set.univ)
    (hU1 : ∀ r s (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (U2 r s x)) (fun x => L (U1 r x)) Set.univ)
    (hU2 : ∀ r s t (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv t
      (fun x => L (U3 r s t x)) (fun x => L (U2 r s x)) Set.univ)
    (hF : ∀ r (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (F1 r x)) (fun x => L (F x)) Set.univ)
    (hF1 : ∀ r s (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (F2 r s x)) (fun x => L (F1 r x)) Set.univ)
    (hF2 : ∀ r s t (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv t
      (fun x => L (F3 r s t x)) (fun x => L (F2 r s x)) Set.univ)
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
          (MemLp (fun x => fderiv ℝ s x (dirs i)) 2 volume ∧
            tsupport (fun x => fderiv ℝ s x (dirs i)) ⊆ L) ∧
          (MemLp (fun x => fderiv ℝ f x (dirs i)) 2 volume ∧
            tsupport (fun x => fderiv ℝ f x (dirs i)) ⊆ L)) ∧
        (∀ i j,
          (MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) x (dirs j)) 2 volume ∧
            tsupport (fun x => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) x (dirs j)) ⊆ L) ∧
          (MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) x (dirs j)) 2 volume ∧
            tsupport (fun x => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) x (dirs j)) ⊆ L) ) ∧
        ∀ i j k,
          (MemLp (fun x => fderiv ℝ (fun z => fderiv ℝ
              (fun y => fderiv ℝ s y (dirs i)) z (dirs j)) x (dirs k)) 2 volume ∧
            tsupport (fun x => fderiv ℝ (fun z => fderiv ℝ
              (fun y => fderiv ℝ s y (dirs i)) z (dirs j)) x (dirs k)) ⊆ L) ∧
          (MemLp (fun x => fderiv ℝ (fun z => fderiv ℝ
              (fun y => fderiv ℝ f y (dirs i)) z (dirs j)) x (dirs k)) 2 volume ∧
            tsupport (fun x => fderiv ℝ (fun z => fderiv ℝ
              (fun y => fderiv ℝ f y (dirs i)) z (dirs j)) x (dirs k)) ⊆ L)) ∧
    Tendsto (fun ε : ℝ => eLpNorm (mollify volume ρ ε U - ⇑U) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ i, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (mollify volume ρ ε U) x (dirs i)) - ⇑(U1 i)) 2 volume)
      (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i))
        x (dirs j)) - ⇑(U2 i j)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j k, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (fun z => fderiv ℝ
        (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i)) z (dirs j)) x (dirs k)) -
        ⇑(U3 i j k)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε : ℝ => eLpNorm (firstOrder a b dirs (mollify volume ρ ε U) - ⇑F) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ i, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) x (dirs i)) - ⇑(F1 i))
        2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ
        (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) x (dirs j)) - ⇑(F2 i j))
      2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j k, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ
        (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) z (dirs j)) x (dirs k)) -
        ⇑(F3 i j k)) 2 volume) (𝓝[>] 0) (𝓝 0)) := by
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
  obtain ⟨ε₀,hε₀,L,hL,hLO,hbuf⟩ := exists_mollified_graph_third_jet_support_buffer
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
  have hg := tendsto_h3_graph_mollify U U1 U2 U3 F F1 F2 F3 hU hU1 hU2 hF hF1 hF2
    hae haec hbe hbec hwe hρ hc hn hm
  refine ⟨⟨ε₀,hε₀,L,hL,fun x hx => (hLO hx).2,?_⟩,
    hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,?_,?_,?_,?_⟩
  · intro ε hε hεlt
    simpa only [he ε hε hεlt] using hbuf ε hε hεlt
  · apply hg.2.2.2.2.1.congr'
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    rw [he ε hε hεlt]
  · intro i
    apply (hg.2.2.2.2.2.1 i).congr'
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    rw [he ε hε hεlt]
  · intro i j
    apply (hg.2.2.2.2.2.2.1 i j).congr'
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    rw [he ε hε hεlt]
  · intro i j k
    apply (hg.2.2.2.2.2.2.2 i j k).congr'
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    rw [he ε hε hεlt]

end IndexTheory.Index.H3GraphSupport
