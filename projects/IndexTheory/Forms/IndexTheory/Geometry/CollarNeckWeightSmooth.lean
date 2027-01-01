import IndexTheory.Geometry.CollarWeightedContinuity
import IndexTheory.Geometry.ProductNeckDomain

/-! # Smooth neck weights and smooth interior complements -/
noncomputable section
open Classical Set Function Filter Manifold DifferentialGeometry
open scoped Topology ContDiff Manifold
namespace IndexTheory.Collar

section NeckWeight
variable {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M]
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ,EM) (Y × ℝ) M ∞)

/-- A smooth scalar cutoff supported in a compact neck window extends smoothly by zero. -/
theorem contMDiff_neckWeight [CompactSpace Y] [T2Space M]
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {R ε : ℝ}
    (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) :
    ContMDiff 𝓘(ℝ,EM) 𝓘(ℝ) ∞ (neckWeight c ψ) := by
  intro x
  by_cases ht : x ∈ c.target
  · have hev : neckWeight c ψ =ᶠ[𝓝 x] fun z => ψ (-(c.symm z).2) := by
      filter_upwards [c.open_target.mem_nhds ht] with y hy
      simp only [neckWeight, hy, ↓reduceIte]
    have hi := (c.symm.contMDiffOn x ht).contMDiffAt (c.open_target.mem_nhds ht)
    exact (hψ.contMDiff.contMDiffAt.comp x (contMDiffAt_snd.comp x hi).neg).congr_of_eventuallyEq hev
  · have hx : x ∉ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε) := fun ⟨p,hp,hpx⟩ =>
      ht (hpx ▸ c.toPartialEquiv.map_source (hwS hp))
    exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (neckWeight_eventually_zero c hψ0 hψε hwS hx)

/-- Local constancy of the scalar cutoff transfers to local constancy of its neck weight. -/
theorem neckWeight_eventually_eq_const {ψ : ℝ → ℝ} {p : Y × ℝ}
    (hp : p ∈ c.source) {a : ℝ} (hψ : ψ =ᶠ[𝓝 (-p.2)] fun _ => a) :
    neckWeight c ψ =ᶠ[𝓝 (c p)] fun _ => a := by
  have ht := c.toPartialEquiv.map_source hp
  have he : c.symm (c p) = p := c.toPartialEquiv.left_inv hp
  have hinv : Tendsto (fun x : M => c.symm x) (𝓝 (c p)) (𝓝 p) := by
    simpa only [he] using
      (c.symm.contMDiffOn.continuousOn.continuousAt (c.open_target.mem_nhds ht)).tendsto
  have hsnd : Tendsto (fun x : M => (c.symm x).2) (𝓝 (c p)) (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hinv
  have hlim : Tendsto (fun x => -(c.symm x).2) (𝓝 (c p)) (𝓝 (-p.2)) :=
    (continuous_neg.tendsto p.2).comp hsnd
  filter_upwards [c.open_target.mem_nhds ht, hlim hψ] with x hx hψx
  simp only [neckWeight, hx, ↓reduceIte]
  exact hψx

end NeckWeight

section InteriorWeight
variable {Y M : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [CompactSpace Y]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [T2Space M]
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)

/-- The complement of a neck cutoff equal to one near the boundary is a global smooth interior
weight when extended by zero outside the compact domain. -/
theorem contMDiff_indicator_one_sub_neckWeight
    {K : Set M} (hK : IsClosed K) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ1 : ψ =ᶠ[𝓝 0] fun _ => 1) {R η : ℝ}
    (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψη : ∀ u, u < -η → ψ u = 0)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) η ⊆ c.source) :
    ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (K.indicator (fun x => 1 - neckWeight c ψ x)) := by
  have hw := contMDiff_neckWeight c hψ hψ0 hψη hwS
  have hb : ∀ x ∈ frontier K, (fun z => 1 - neckWeight c ψ z) =ᶠ[𝓝 x]
      (fun _ => (0 : ℝ)) := by
    intro x hx
    rw [frontier_productNeckDomain c hε hsrc hK hside hfr] at hx
    obtain ⟨y,rfl⟩ := hx
    have hp : (y, (0 : ℝ)) ∈ c.source := hsrc ⟨mem_univ _,by constructor <;> linarith⟩
    have he := neckWeight_eventually_eq_const c hp (by simpa only [neg_zero] using hψ1)
    filter_upwards [he] with z hz
    simp only [hz, sub_self]
  have he : K.indicator (fun x => 1 - neckWeight c ψ x) =
      K.piecewise (fun x => 1 - neckWeight c ψ x) (fun _ => 0) := by
    funext x
    by_cases hx : x ∈ K <;> simp [Set.piecewise, hx]
  rw [he]
  exact (contMDiff_const.sub hw).piecewise (contMDiff_const (c := (0 : ℝ))) hb

omit [CompactSpace Y] [T2Space M] in
/-- The collar source weight and its interior complement form an exact partition on the domain. -/
theorem neckWeight_add_indicator_complement {K : Set M} (ψ : ℝ → ℝ) {x : M} (hx : x ∈ K) :
    neckWeight c ψ x + K.indicator (fun z => 1 - neckWeight c ψ z) x = 1 := by
  rw [Set.indicator_of_mem hx]
  ring

end InteriorWeight
end IndexTheory.Collar
