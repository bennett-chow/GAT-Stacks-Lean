import IndexTheory.Geometry.CollarNeckWeightSmooth
import IndexTheory.Geometry.NeckCutoffSupport

/-! # The interior members of the nested product-neck partition -/
noncomputable section
open Classical Set Function Filter Manifold DifferentialGeometry
open scoped Topology ContDiff Manifold
namespace IndexTheory.Collar
variable {Y M : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [CompactSpace Y]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [T2Space M]
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)

omit [CompactSpace Y] [T2Space M] in
private theorem complement_eventually_zero {K : Set M} {ψ : ℝ → ℝ} {x : M}
    (he : neckWeight c ψ =ᶠ[𝓝 x] fun _ => 1) :
    K.indicator (fun z => 1 - neckWeight c ψ z) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [he] with z hz
  by_cases hzk : z ∈ K
  · simp only [Set.indicator_of_mem hzk, hz, sub_self]
  · exact Set.indicator_of_notMem hzk _

omit [CompactSpace Y] [T2Space M] in
private theorem complement_eventually_eq {K : Set M} {ψ : ℝ → ℝ} {x : M}
    (hx : x ∈ _root_.interior K) {a : ℝ}
    (he : neckWeight c ψ =ᶠ[𝓝 x] fun _ => a) :
    K.indicator (fun z => 1 - neckWeight c ψ z) =ᶠ[𝓝 x] fun _ => 1 - a := by
  filter_upwards [isOpen_interior.mem_nhds hx, he] with z hz hez
  simp only [Set.indicator_of_mem (interior_subset hz), hez]

omit [CompactSpace Y] [T2Space M] in
/-- A collar complement equal to zero near the boundary has topological support entirely
inside the actual domain interior. -/
theorem tsupport_indicator_one_sub_neckWeight_subset_interior
    {K : Set M} (hK : IsClosed K) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    {ψ : ℝ → ℝ} (hψ1 : ψ =ᶠ[𝓝 0] fun _ => 1) :
    tsupport (K.indicator (fun z => 1 - neckWeight c ψ z)) ⊆ _root_.interior K := by
  have hs : tsupport (K.indicator (fun z => 1 - neckWeight c ψ z)) ⊆ K := by
    apply closure_minimal _ hK
    intro x hx
    by_contra hn
    exact hx (Set.indicator_of_notMem hn _)
  intro x hx
  apply (mem_interior_iff_notMem_frontier (hs hx)).mpr
  intro hf
  rw [frontier_productNeckDomain c hε hsrc hK hside hfr] at hf
  obtain ⟨y,rfl⟩ := hf
  have hp : (y, (0 : ℝ)) ∈ c.source := hsrc ⟨mem_univ _,by constructor <;> linarith⟩
  have he := neckWeight_eventually_eq_const c hp (by simpa only [neg_zero] using hψ1)
  exact (notMem_tsupport_iff_eventuallyEq.mpr (complement_eventually_zero c he)) hx

omit [CompactSpace Y] [T2Space M] in
/-- The smaller neck cutoff gives an interior output weight equal to one on the entire
closed support of the interior source weight. -/
theorem indicator_complement_neckChi_eq_one_on_tsupport
    {K : Set M} (hK : IsClosed K) {s : ℝ} (hs : 0 < s) {x : M}
    (hx : x ∈ tsupport (K.indicator (fun z => 1 - neckWeight c (neckChi (s / 4)) z))) :
    K.indicator (fun z => 1 - neckWeight c (neckChi (s / 16)) z) x = 1 := by
  have hxK : x ∈ K := by
    have hsub : tsupport (K.indicator (fun z => 1 - neckWeight c (neckChi (s / 4)) z)) ⊆ K := by
      apply closure_minimal _ hK
      intro z hz
      by_contra hn
      exact hz (Set.indicator_of_notMem hn _)
    exact hsub hx
  rw [Set.indicator_of_mem hxK]
  suffices hz : neckWeight c (neckChi (s / 16)) x = 0 by rw [hz, sub_zero]
  by_cases ht : x ∈ c.target
  · by_contra hn
    have hval : neckChi (s / 16) (-(c.symm x).2) ≠ 0 := by
      simpa only [neckWeight,ht,↓reduceIte] using hn
    have hh := tsupport_neckChi_subset (show 0 < s / 16 by positivity) (subset_closure hval)
    have he : neckChi (s / 4) =ᶠ[𝓝 (-(c.symm x).2)] fun _ => 1 :=
      neckChi_eventually_eq_one (by positivity) ⟨by linarith [hh.1],by linarith [hh.2]⟩
    have hweight := neckWeight_eventually_eq_const c (c.toPartialEquiv.map_target ht) he
    rw [c.toPartialEquiv.right_inv ht] at hweight
    exact (notMem_tsupport_iff_eventuallyEq.mpr (complement_eventually_zero c hweight)) hx
  · simp only [neckWeight,ht,↓reduceIte]

omit [CompactSpace Y] [T2Space M] in
private theorem locally_constant_neckChi_off_transition {s u : ℝ} (hs : 0 < s)
    (hu : u ∉ Icc (-(s / 4)) (-(s / 8)) ∪ Icc (s / 8) (s / 4)) :
    ∃ a : ℝ, neckChi s =ᶠ[𝓝 u] fun _ => a := by
  by_cases hl : u < -(s / 4)
  · exact ⟨0,neckChi_eventually_eq_zero hs (Or.inl hl)⟩
  by_cases hr : s / 4 < u
  · exact ⟨0,neckChi_eventually_eq_zero hs (Or.inr hr)⟩
  refine ⟨1,neckChi_eventually_eq_one hs ⟨?_,?_⟩⟩
  · by_contra hn
    exact hu (Or.inl ⟨by linarith,by linarith⟩)
  · by_contra hn
    exact hu (Or.inr ⟨by linarith,by linarith⟩)

/-- The interior complement is locally constant away from the two closed scalar transition
bands transported by the neck. The outside band is harmless and keeps the statement symmetric. -/
theorem indicator_complement_neckChi_locally_constant_off_transition
    {K : Set M} (hK : IsClosed K) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    {s : ℝ} (hs : 0 < s) (hsε : s / 2 < ε) {x : M}
    (hx : x ∉ c '' (univ ×ˢ (Icc (-(s / 4)) (-(s / 8)) ∪ Icc (s / 8) (s / 4)))) :
    ∃ a : ℝ, K.indicator (fun z => 1 - neckWeight c (neckChi s) z) =ᶠ[𝓝 x] fun _ => a := by
  by_cases hxK : x ∈ K
  · by_cases hxf : x ∈ frontier K
    · rw [frontier_productNeckDomain c hε hsrc hK hside hfr] at hxf
      obtain ⟨y,rfl⟩ := hxf
      have hp : (y, (0 : ℝ)) ∈ c.source := hsrc ⟨mem_univ _,by constructor <;> linarith⟩
      have he := neckWeight_eventually_eq_const c hp
        (neckChi_eventually_eq_one hs (show -(s / 8) < -(0 : ℝ) ∧ -(0 : ℝ) < s / 8 by constructor <;> linarith))
      exact ⟨0,complement_eventually_zero c he⟩
    have hxi := (mem_interior_iff_notMem_frontier hxK).mpr hxf
    by_cases ht : x ∈ c.target
    · have hu : -(c.symm x).2 ∉ Icc (-(s / 4)) (-(s / 8)) ∪ Icc (s / 8) (s / 4) := by
        intro hu
        apply hx
        refine ⟨c.symm x,⟨mem_univ _,?_⟩,c.toPartialEquiv.right_inv ht⟩
        rcases hu with hu | hu
        · exact Or.inr ⟨by linarith [hu.2],by linarith [hu.1]⟩
        · exact Or.inl ⟨by linarith [hu.2],by linarith [hu.1]⟩
      obtain ⟨a,ha⟩ := locally_constant_neckChi_off_transition hs hu
      have he := neckWeight_eventually_eq_const c (c.toPartialEquiv.map_target ht) ha
      rw [c.toPartialEquiv.right_inv ht] at he
      exact ⟨1-a,complement_eventually_eq c hxi he⟩
    · have hwS : (univ : Set Y) ×ˢ Icc (-s / 2) (s / 2) ⊆ c.source := by
        intro p hp
        apply hsrc
        exact ⟨mem_univ _,by linarith [hp.2.1],by linarith [hp.2.2]⟩
      have hz : x ∉ c '' ((univ : Set Y) ×ˢ Icc (-s / 2) (s / 2)) :=
        fun ⟨p,hp,hpx⟩ => ht (hpx ▸ c.toPartialEquiv.map_source (hwS hp))
      have he := neckWeight_eventually_zero c
        (ψ := neckChi s) (R := s) (ε := s / 2)
        (fun u hu => neckChi_eq_zero_of_ge hs (by linarith))
        (fun u hu => neckChi_eq_zero_of_le hs (by linarith)) hwS hz
      exact ⟨1,by simpa only [sub_zero] using complement_eventually_eq c hxi he⟩
  · refine ⟨0,?_⟩
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with z hz
    exact Set.indicator_of_notMem hz _

omit [CompactSpace Y] [T2Space M] in
/-- The transported transition band of the interior output cutoff is disjoint from the
closed support of the interior source cutoff. -/
theorem disjoint_neckChi_inner_transition_source
    {K : Set M} {ε s : ℝ} (hs : 0 < s) (hsε : s / 2 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) :
    Disjoint (c '' (univ ×ˢ (Icc (-(s / 64)) (-(s / 128)) ∪ Icc (s / 128) (s / 64))))
      (tsupport (K.indicator (fun z => 1 - neckWeight c (neckChi (s / 4)) z))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p,hp,rfl⟩ hx
  have hb : -(s / 64) ≤ p.2 ∧ p.2 ≤ s / 64 := by
    rcases hp.2 with hp | hp
    · exact ⟨hp.1,by linarith [hp.2]⟩
    · exact ⟨by linarith [hp.1],hp.2⟩
  have hpS : p ∈ c.source := hsrc ⟨mem_univ _,by linarith [hb.1],by linarith [hb.2]⟩
  have he : neckChi (s / 4) =ᶠ[𝓝 (-p.2)] fun _ => 1 :=
    neckChi_eventually_eq_one (by positivity) ⟨by linarith [hb.2],by linarith [hb.1]⟩
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    (complement_eventually_zero c (neckWeight_eventually_eq_const c hpS he))) hx

omit [CompactSpace Y] [T2Space M] in
/-- On the common source transition band inside the domain, the interior output cutoff
is identically one on a neighbourhood. -/
theorem indicator_complement_neckChi_eventually_one_on_source_transition
    {K : Set M} (hK : IsClosed K) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    {s : ℝ} (hs : 0 < s) (hsε : s / 2 < ε) {x : M} (hxK : x ∈ K)
    (hx : x ∈ c '' (univ ×ˢ (Icc (-(s / 16)) (-(s / 32)) ∪ Icc (s / 32) (s / 16)))) :
    K.indicator (fun z => 1 - neckWeight c (neckChi (s / 16)) z) =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨p,hp,rfl⟩ := hx
  have hb : -(s / 16) ≤ p.2 ∧ p.2 ≤ s / 16 := by
    rcases hp.2 with hp | hp
    · exact ⟨hp.1,by linarith [hp.2]⟩
    · exact ⟨by linarith [hp.1],hp.2⟩
  have hpS : p ∈ c.source := hsrc ⟨mem_univ _,by linarith [hb.1],by linarith [hb.2]⟩
  have hpn : p.2 ≠ 0 := by
    rcases hp.2 with hp | hp <;> intro hn <;> linarith [hp.1,hp.2]
  have hxi : c p ∈ _root_.interior K := by
    apply (mem_interior_iff_notMem_frontier hxK).mpr
    intro hf
    rw [frontier_productNeckDomain c hε hsrc hK hside hfr] at hf
    obtain ⟨y,hy⟩ := hf
    have hyS : (y,(0 : ℝ)) ∈ c.source := hsrc ⟨mem_univ _,by constructor <;> linarith⟩
    have he := c.toPartialEquiv.injOn hpS hyS hy.symm
    exact hpn (congrArg Prod.snd he)
  have he : neckChi (s / 16) =ᶠ[𝓝 (-p.2)] fun _ => 0 := by
    apply neckChi_eventually_eq_zero (by positivity)
    rcases hp.2 with hp | hp
    · exact Or.inr (by linarith [hp.2])
    · exact Or.inl (by linarith [hp.1])
  simpa only [sub_zero] using complement_eventually_eq c hxi
    (neckWeight_eventually_eq_const c hpS he)

end IndexTheory.Collar
