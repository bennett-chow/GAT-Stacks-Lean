import IndexTheory.Geometry.CollarWeightedContinuity

/-! # Joint continuity from compact collar support
A kernel continuous on the collar extends continuously across its edge when it
vanishes outside a compact collar window in both spatial variables.
-/
noncomputable section
open Set Manifold DifferentialGeometry Filter
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M]
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

/-- Joint continuity on the domain follows from collar continuity and uniform compact
support in both spatial variables. The parameter set need not be open. -/
theorem continuousOn_collarKernel_of_support [CompactSpace Y] [T2Space M] {R ε : ℝ}
    (hε : 0 < ε) (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {P E' : Type*} [TopologicalSpace P] [TopologicalSpace E'] [Zero E']
    {G : P → M → M → E'} {J : Set P}
    (hG : ContinuousOn (fun w : P × M × M => G w.1 w.2.1 w.2.2)
      {w | w.1 ∈ J ∧ (w.2.1 ∈ c.target ∧ w.2.2 ∈ c.target) ∧ (c.symm w.2.1).2 ≤ 0 ∧
        (c.symm w.2.2).2 ≤ 0})
    (hGx : ∀ t ∈ J, ∀ x y, x ∉ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε) → G t x y = 0)
    (hGy : ∀ t ∈ J, ∀ x y, y ∉ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε) → G t x y = 0) :
    ContinuousOn (fun w : P × M × M => G w.1 w.2.1 w.2.2) (J ×ˢ (K ×ˢ K)) := by
  set D : Set (P × M × M) := J ×ˢ (K ×ˢ K)
  set N : Set (P × M × M) := {w | (w.2.1 ∈ c.target ∧ w.2.2 ∈ c.target) ∧
    (c.symm w.2.1).2 ≤ 0 ∧ (c.symm w.2.2).2 ≤ 0}
  have hp1 : Continuous fun w : P × M × M => w.2.1 := continuous_fst.comp continuous_snd
  have hp2 : Continuous fun w : P × M × M => w.2.2 := continuous_snd.comp continuous_snd
  intro w hw
  have t1 : Tendsto (fun w : P × M × M => w.2.1) (𝓝[D] w) (𝓝[K] w.2.1) :=
    hp1.continuousWithinAt.tendsto_nhdsWithin fun w hw => hw.2.1
  have t2 : Tendsto (fun w : P × M × M => w.2.2) (𝓝[D] w) (𝓝[K] w.2.2) :=
    hp2.continuousWithinAt.tendsto_nhdsWithin fun w hw => hw.2.2
  by_cases hx : w.2.1 ∈ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε)
  · by_cases hy : w.2.2 ∈ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε)
    · have hN : N ∈ 𝓝[D] w := by
        filter_upwards [t1 (collar_nhdsWithin_of_mem_window c hε hKs hw.2.1 hx hwS),
          t2 (collar_nhdsWithin_of_mem_window c hε hKs hw.2.2 hy hwS)] with w' h1 h2
        exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩
      have hGc := hG.mono (t := D ∩ N) fun w hw => ⟨hw.1.1, hw.2⟩
      have h1 := hGc w ⟨hw, mem_of_mem_nhdsWithin hw hN⟩
      rwa [continuousWithinAt_inter' hN] at h1
    · have hO := (isCompact_image_window c hwS).isClosed.isOpen_compl.mem_nhds hy
      have hz : (fun w : P × M × M => G w.1 w.2.1 w.2.2) =ᶠ[𝓝[D] w] fun _ => 0 := by
        filter_upwards [(hp2.tendsto w).mono_left nhdsWithin_le_nhds hO, self_mem_nhdsWithin]
          with w' hy' hw'
        exact hGy _ hw'.1 _ _ hy'
      exact continuousWithinAt_const.congr_of_eventuallyEq hz (hGy _ hw.1 _ _ hy)
  · have hO := (isCompact_image_window c hwS).isClosed.isOpen_compl.mem_nhds hx
    have hz : (fun w : P × M × M => G w.1 w.2.1 w.2.2) =ᶠ[𝓝[D] w] fun _ => 0 := by
      filter_upwards [(hp1.tendsto w).mono_left nhdsWithin_le_nhds hO, self_mem_nhdsWithin]
        with w' hx' hw'
      exact hGx _ hw'.1 _ _ hx'
    exact continuousWithinAt_const.congr_of_eventuallyEq hz (hGx _ hw.1 _ _ hx)

end IndexTheory.Collar
