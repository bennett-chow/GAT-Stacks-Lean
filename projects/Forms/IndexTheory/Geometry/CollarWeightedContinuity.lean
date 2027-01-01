import IndexTheory.Geometry.CollarNeckWeight

/-!
# Continuity of weighted collar kernels

The neck weights are continuous on the manifold, and weighting a kernel that is jointly continuous
on collar points gives a jointly continuous kernel on the domain.
-/
noncomputable section
open Set Manifold DifferentialGeometry Filter
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace Collar

section WeightedContinuity

/-- **Continuity of a weighted family.** If at every point of `D` either the weight vanishes
near the point (within `D`) or `N` is a neighbourhood of it within `D`, and `G` is continuous on
`D ∩ N`, then `f • G` is continuous on `D`. -/
theorem continuousOn_smul_of_local {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : X → ℝ} {G : X → E} {D N : Set X} (hf : ContinuousOn f D)
    (hG : ContinuousOn G (D ∩ N))
    (hloc : ∀ x ∈ D, (f =ᶠ[𝓝[D] x] fun _ => 0) ∨ N ∈ 𝓝[D] x) :
    ContinuousOn (fun x => f x • G x) D := by
  intro x hx
  rcases hloc x hx with h0 | hN
  · have hfx : f x = 0 := h0.eq_of_nhdsWithin hx
    have hev : (fun x => f x • G x) =ᶠ[𝓝[D] x] fun _ => (0 : E) := by
      filter_upwards [h0] with y hy
      rw [hy, zero_smul]
    refine (continuousWithinAt_const (b := (0 : E))).congr_of_eventuallyEq hev ?_
    simp only [hfx, zero_smul]
  · have hGx : ContinuousWithinAt G D x := by
      have h1 := hG x ⟨hx, mem_of_mem_nhdsWithin hx hN⟩
      rwa [continuousWithinAt_inter' hN] at h1
    exact (hf x hx).smul hGx

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M]
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

/-- A neck weight supported in `[-ε, R/2]` vanishes off the image of the window. -/
theorem neckWeight_eq_zero_of_not_mem {ψ : ℝ → ℝ} {R ε : ℝ} (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {x : M}
    (hx : x ∉ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε)) : neckWeight c ψ x = 0 := by
  refine neckWeight_eq_zero c hψ0 hψε ?_
  by_cases ht : x ∈ c.target
  · right
    by_contra hn
    push Not at hn
    exact hx ⟨c.symm x, ⟨mem_univ _, hn.1, hn.2⟩, c.toPartialEquiv.right_inv ht⟩
  · exact Or.inl ht

/-- The image of the window is compact. -/
theorem isCompact_image_window [CompactSpace Y] {R ε : ℝ}
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) :
    IsCompact (c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε)) :=
  (isCompact_univ.prod isCompact_Icc).image_of_continuousOn (c.contMDiffOn.continuousOn.mono hwS)

/-- **The neck weight is continuous** when the cut-off is continuous and supported in the
window. -/
theorem continuous_neckWeight [CompactSpace Y] [T2Space M] {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {R ε : ℝ} (hψ0 : ∀ u, R / 2 < u → ψ u = 0) (hψε : ∀ u, u < -ε → ψ u = 0)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) : Continuous (neckWeight c ψ) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases ht : x ∈ c.target
  · have hev : neckWeight c ψ =ᶠ[𝓝 x] fun x => ψ (-(c.symm x).2) := by
      filter_upwards [c.open_target.mem_nhds ht] with y hy
      simp only [neckWeight, hy, ↓reduceIte]
    refine ContinuousAt.congr ?_ hev.symm
    exact hψ.continuousAt.comp ((c.symm.contMDiffOn.continuousOn.continuousAt
      (c.open_target.mem_nhds ht)).snd.neg)
  · have hx : x ∉ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε) := fun ⟨p, hp, hpx⟩ =>
      ht (hpx ▸ c.toPartialEquiv.map_source (hwS hp))
    have hO : (c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε))ᶜ ∈ 𝓝 x :=
      (isCompact_image_window c hwS).isClosed.isOpen_compl.mem_nhds hx
    have hev : neckWeight c ψ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hO] with y hy
      exact neckWeight_eq_zero_of_not_mem c hψ0 hψε hy
    exact continuousAt_const.congr hev.symm

/-- Off the image of the window the weight vanishes on a neighbourhood. -/
theorem neckWeight_eventually_zero [CompactSpace Y] [T2Space M] {ψ : ℝ → ℝ} {R ε : ℝ}
    (hψ0 : ∀ u, R / 2 < u → ψ u = 0) (hψε : ∀ u, u < -ε → ψ u = 0)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {x : M}
    (hx : x ∉ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε)) :
    neckWeight c ψ =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isCompact_image_window c hwS).isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact neckWeight_eq_zero_of_not_mem c hψ0 hψε hy

/-- **Near a window point of `K`, the points of `K` are collar points with `s ≤ 0`.** -/
theorem collar_nhdsWithin_of_mem_window {R ε : ℝ} (hε : 0 < ε) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0) {x : M} (hxK : x ∈ K)
    (hx : x ∈ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε))
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) :
    {x' : M | x' ∈ c.target ∧ (c.symm x').2 ≤ 0} ∈ 𝓝[K] x := by
  obtain ⟨p, hp, rfl⟩ := hx
  have hpS := hwS hp
  have hp0 : p.2 ≤ 0 := hKs p hpS hxK hp.2.1 hp.2.2
  have hO : IsOpen (c.target ∩ c.symm ⁻¹' {q : Y × ℝ | q.2 < ε}) :=
    c.symm.contMDiffOn.continuousOn.isOpen_inter_preimage c.open_target (isOpen_lt continuous_snd continuous_const)
  have hmem : c p ∈ c.target ∩ c.symm ⁻¹' {q : Y × ℝ | q.2 < ε} := by
    have hσ : c.symm (c p) = p := c.toPartialEquiv.left_inv hpS
    have h2 : (c.symm (c p)).2 < ε := by
      rw [hσ]
      linarith
    exact ⟨c.toPartialEquiv.map_source hpS, h2⟩
  filter_upwards [inter_mem_nhdsWithin K (hO.mem_nhds hmem), self_mem_nhdsWithin] with x' hx' hx'K
  refine ⟨hx'.2.1, ?_⟩
  have hlt : (c.symm x').2 < ε := hx'.2.2
  by_cases hR : (c.symm x').2 < -R / 2
  · linarith [hp.2.1, hp0]
  · push Not at hR
    have hS : c.symm x' ∈ c.source := c.toPartialEquiv.map_target hx'.2.1
    refine hKs (c.symm x') hS ?_ hR hlt.le
    convert hx'K using 1
    exact c.toPartialEquiv.right_inv hx'.2.1


/-- **Joint continuity of a weighted collar kernel on `J × K × K`.** If `G` is jointly continuous
on collar points with `s ≤ 0` (both variables) and times in `J`, then `(Ψ(x) Φ(z)) • G_t(x, z)`
is continuous on `J × K × K`, for weights supported in the window. -/
theorem continuousOn_weighted_collarKernel [CompactSpace Y] [T2Space M] {R ε : ℝ} (hε : 0 < ε)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : Continuous ϕ) (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0)
    (hϕε : ∀ u, u < -ε → ϕ u = 0) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {G : ℝ → M → M → E'} {J : Set ℝ}
    (hG : ContinuousOn (fun w : ℝ × M × M => G w.1 w.2.1 w.2.2)
      {w | w.1 ∈ J ∧ (w.2.1 ∈ c.target ∧ w.2.2 ∈ c.target) ∧ (c.symm w.2.1).2 ≤ 0 ∧
        (c.symm w.2.2).2 ≤ 0}) :
    ContinuousOn (fun w : ℝ × M × M =>
        (neckWeight c ψ w.2.1 * neckWeight c ϕ w.2.2) • G w.1 w.2.1 w.2.2) (J ×ˢ (K ×ˢ K)) := by
  set D : Set (ℝ × M × M) := J ×ˢ (K ×ˢ K)
  set N : Set (ℝ × M × M) := {w | (w.2.1 ∈ c.target ∧ w.2.2 ∈ c.target) ∧
    (c.symm w.2.1).2 ≤ 0 ∧ (c.symm w.2.2).2 ≤ 0}
  have hp1 : Continuous fun w : ℝ × M × M => w.2.1 := continuous_fst.comp continuous_snd
  have hp2 : Continuous fun w : ℝ × M × M => w.2.2 := continuous_snd.comp continuous_snd
  have hf : ContinuousOn (fun w : ℝ × M × M => neckWeight c ψ w.2.1 * neckWeight c ϕ w.2.2) D :=
    (((continuous_neckWeight c hψ hψ0 hψε hwS).comp hp1).mul
      ((continuous_neckWeight c hϕ hϕ0 hϕε hwS).comp hp2)).continuousOn
  refine continuousOn_smul_of_local hf (hG.mono fun w hw => ⟨hw.1.1, hw.2⟩) fun w hw => ?_
  have t1 : Tendsto (fun w : ℝ × M × M => w.2.1) (𝓝[D] w) (𝓝[K] w.2.1) :=
    hp1.continuousWithinAt.tendsto_nhdsWithin fun w hw => hw.2.1
  have t2 : Tendsto (fun w : ℝ × M × M => w.2.2) (𝓝[D] w) (𝓝[K] w.2.2) :=
    hp2.continuousWithinAt.tendsto_nhdsWithin fun w hw => hw.2.2
  by_cases hx : w.2.1 ∈ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε)
  · by_cases hz : w.2.2 ∈ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε)
    · right
      filter_upwards [t1 (collar_nhdsWithin_of_mem_window c hε hKs hw.2.1 hx hwS),
        t2 (collar_nhdsWithin_of_mem_window c hε hKs hw.2.2 hz hwS)] with w' h1 h2
      exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩
    · left
      filter_upwards [(hp2.tendsto w).mono_left nhdsWithin_le_nhds
        (neckWeight_eventually_zero c hϕ0 hϕε hwS hz)] with w' hw'
      rw [hw', mul_zero]
  · left
    filter_upwards [(hp1.tendsto w).mono_left nhdsWithin_le_nhds
      (neckWeight_eventually_zero c hψ0 hψε hwS hx)] with w' hw'
    rw [hw', zero_mul]

end WeightedContinuity

end Collar

end IndexTheory
