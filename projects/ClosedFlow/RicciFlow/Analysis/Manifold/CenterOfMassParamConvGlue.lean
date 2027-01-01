/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamConv
import RicciFlow.Analysis.Calculus.Compactness.SmoothConvergenceLocality

/-! # (G2) from its local finite form

`paramCenterOfMassConvergence_of_local` proves the frozen statement
`ParamCenterOfMassConvergenceStatement` (G2) from `ParamCenterOfMassConvLocalStatement`; see
the module docstring of `CenterOfMassParamConv.lean` for the outline.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

/-- **Localisation.** Near a point `q₀ ∈ S`, the local statement applied to the finitely many
weights that do not vanish identically near `q₀` gives local centres of mass for the energy
over all of `ι`. -/
theorem exists_local_package (hloc : ParamCenterOfMassConvLocalStatement)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (ℝ × E)) (hΩ : IsOpen Ω)
    (G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (hGinf : IsCoordMetricOn Ω Ginf)
    (hGs : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q)
    (hconv : MapCInfConvergenceOnCompacts Ω G Ginf)
    (ι : Type) (W : ι → Set (ℝ × E)) (τ : ι → ℕ → ℝ × E → E) (lam : ι → ℝ × E → ℝ)
    (hW : ∀ β, IsOpen (W β) ∧ W β ⊆ Ω)
    (hτs : ∀ β, ∀ K ⊆ W β, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (τ β k) q)
    (hτc : ∀ β, MapCInfConvergenceOnCompacts (W β) (τ β) Prod.snd)
    (hlam : ∀ β, ContDiffOn ℝ ∞ (lam β) Ω) (hlam0 : ∀ β, ∀ q ∈ Ω, 0 ≤ lam β q)
    (hsupp : ∀ β, Ω ∩ closure (Ω ∩ Function.support (lam β)) ⊆ W β)
    (hlf : ∀ q ∈ Ω, ∃ N ∈ 𝓝 q, {β | (N ∩ Function.support (lam β)).Nonempty}.Finite)
    (S : Set (ℝ × E)) (hSΩ : S ⊆ Ω) (hS : IsOpen S) (hsum : ∀ q ∈ S, ∑ᶠ β, lam β q = 1)
    (q₀ : ℝ × E) (hq₀ : q₀ ∈ S) :
    ∃ U : Set (ℝ × E), IsOpen U ∧ q₀ ∈ U ∧ U ⊆ S ∧ ∃ cm : ℕ → ℝ × E → E,
      (∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (cm k) q) ∧
      MapCInfConvergenceOnCompacts U cm Prod.snd ∧
      ∀ K ⊆ U, IsCompact K → ∀ L ⊆ Ω, IsCompact L → ∀ a : ℝ, 0 < a →
        ∀ᶠ k in atTop, ∀ q ∈ K, ∀ r : ℝ, a ≤ r → {q.1} ×ˢ Metric.closedBall q.2 r ⊆ L →
          IsBallCentre (g2Energy Ω G lam τ k q) q.2 r (cm k q) := by
  classical
  obtain ⟨N, hN, hfin⟩ := hlf q₀ (hSΩ hq₀)
  set F₀ : Finset ι := hfin.toFinset with hF₀
  set F : Finset ι := F₀.filter fun β => q₀ ∈ closure (Ω ∩ Function.support (lam β)) with hF
  -- a neighbourhood of `q₀` for each `β ∈ F₀`
  let Nb : ι → Set (ℝ × E) := fun β =>
    if q₀ ∈ closure (Ω ∩ Function.support (lam β)) then W β
    else (closure (Ω ∩ Function.support (lam β)))ᶜ
  have hNb : ∀ β, Nb β ∈ 𝓝 q₀ := by
    intro β
    by_cases h : q₀ ∈ closure (Ω ∩ Function.support (lam β))
    · simp only [Nb, h, ↓reduceIte]
      exact (hW β).1.mem_nhds (hsupp β ⟨hSΩ hq₀, h⟩)
    · simp only [Nb, h, ↓reduceIte]
      exact isClosed_closure.isOpen_compl.mem_nhds h
  set M : Set (ℝ × E) := N ∩ S ∩ ⋂ β ∈ F₀, Nb β with hM
  have hMn : M ∈ 𝓝 q₀ :=
    inter_mem (inter_mem hN (hS.mem_nhds hq₀)) ((biInter_finset_mem F₀).2 fun β _ => hNb β)
  set V : Set (ℝ × E) := interior M with hV
  have hVo : IsOpen V := isOpen_interior
  have hq₀V : q₀ ∈ V := mem_interior_iff_mem_nhds.2 hMn
  have hVM : V ⊆ M := interior_subset
  have hVS : V ⊆ S := fun q hq => (hVM hq).1.2
  have hVΩ : V ⊆ Ω := hVS.trans hSΩ
  have hzero : ∀ β, β ∉ F → ∀ q ∈ V, lam β q = 0 := by
    intro β hβ q hq
    by_contra hne
    have hβ₀ : β ∈ F₀ := by
      rw [hF₀, Set.Finite.mem_toFinset]
      exact ⟨q, (hVM hq).1.1, hne⟩
    have hcl : q₀ ∉ closure (Ω ∩ Function.support (lam β)) := fun h =>
      hβ (Finset.mem_filter.2 ⟨hβ₀, h⟩)
    have hqN : q ∈ Nb β := mem_iInter₂.1 (hVM hq).2 β hβ₀
    simp only [Nb, hcl, ↓reduceIte] at hqN
    exact hqN (subset_closure ⟨hVΩ hq, hne⟩)
  have hVW : ∀ β ∈ F, V ⊆ W β := by
    intro β hβ q hq
    obtain ⟨hβ₀, hcl⟩ := Finset.mem_filter.1 hβ
    have hqN : q ∈ Nb β := mem_iInter₂.1 (hVM hq).2 β hβ₀
    simpa only [Nb, hcl, ↓reduceIte] using hqN
  have hsumF : ∀ q ∈ V, ∑ i : F, lam i q = 1 := by
    intro q hq
    rw [← hsum q (hVS hq), finsum_eq_finsetSum_of_support_subset _ (s := F) ?_]
    · exact Finset.sum_coe_sort F (fun β => lam β q)
    · intro β hβ
      by_contra hβF
      exact hβ (hzero β hβF q hq)
  obtain ⟨U, hUo, hq₀U, hUV, cm, h1, h2, h3⟩ := hloc E Ω hΩ G Ginf hGinf hGs hconv F V
    (fun i k => τ i k) (fun i => lam i) hVo hVΩ
    (fun i K hKV hK => hτs i K (hKV.trans (hVW i i.2)) hK)
    (fun i K hK hKV => hτc i K hK (hKV.trans (hVW i i.2)))
    (fun i => (hlam i).mono hVΩ) (fun i q hq => hlam0 i q (hVΩ hq)) hsumF q₀ hq₀V
  refine ⟨U, hUo, hq₀U, hUV.trans hVS, cm, h1, h2, fun K hKU hK L hLΩ hL a ha => ?_⟩
  filter_upwards [h3 K hKU hK L hLΩ hL a ha] with k hk q hq r har hr
  have hE : coordCenterEnergy {x | (q.1, x) ∈ Ω} (fun x => G k (q.1, x))
      (fun i : F => lam i q) (fun i : F => τ i k q) = g2Energy Ω G lam τ k q :=
    coordCenterEnergy_finset _ _ (fun β => lam β q) (fun β => τ β k q) F fun β hβ => by
      by_contra hβF
      exact hβ (hzero β hβF q (hUV (hKU hq)))
  have h := hk q hq r har hr
  rw [hE] at h
  exact h

section Choice

variable {E : Type*} [NormedAddCommGroup E]

open Classical in
/-- The unique minimiser of `f` on `B(x, r)` if there is one, and `x` otherwise. -/
def ballCentreChoice (f : E → ℝ) (x : E) (r : ℝ) : E :=
  if h : ∃ y, IsBallCentre f x r y then h.choose else x

theorem ballCentreChoice_eq {f : E → ℝ} {x : E} {r : ℝ} {y : E} (h : IsBallCentre f x r y) :
    ballCentreChoice f x r = y := by
  have hex : ∃ y, IsBallCentre f x r y := ⟨y, h⟩
  unfold ballCentreChoice
  split_ifs
  exact hex.choose_spec.unique h

end Choice

/-- The global centre of mass of G2: the unique minimiser of the energy on `B(q.2, comRadius Ω q)`
(defined without any local data). -/
def g2Theta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (Ω : Set (ℝ × E)) (G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (lam : ι → ℝ × E → ℝ)
    (τ : ι → ℕ → ℝ × E → E) (k : ℕ) (q : ℝ × E) : E :=
  ballCentreChoice (g2Energy Ω G lam τ k q) q.2 (comRadius Ω q)

/-- If two sequences eventually agree on an open set `O`, `C^∞` convergence on compacta of `O`
transfers. -/
theorem mapCInfConvergenceOnCompacts_of_eventually_eqOn {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set X} (hO : IsOpen O)
    {Φ Ψ : ℕ → X → F} {g : X → F} (heq : ∀ᶠ k in atTop, EqOn (Φ k) (Ψ k) O)
    (h : MapCInfConvergenceOnCompacts O Ψ g) : MapCInfConvergenceOnCompacts O Φ g := by
  intro K hK hKO p ε hε
  obtain ⟨k0, hk0⟩ := h K hK hKO p ε hε
  obtain ⟨k1, hk1⟩ := eventually_atTop.1 heq
  refine ⟨max k0 k1, fun k hk r hr x hx => ?_⟩
  have hev : (fun y => Φ k y - g y) =ᶠ[𝓝 x] fun y => Ψ k y - g y :=
    Filter.eventuallyEq_of_mem (hO.mem_nhds (hKO hx)) fun y hy => by
      simp only [hk1 k (le_of_max_le_right hk) hy]
  simp only [mapDerivNorm]
  rw [(hev.iteratedFDeriv ℝ r).eq_of_nhds]
  exact hk0 k (le_of_max_le_left hk) r hr x hx

/-- **Local agreement.** Near each point of `S`, the global `g2Theta` eventually agrees with a
local centre of mass, which is eventually smooth, converges, and is a ball centre for all radii
`r ≥ a` with slice balls in a compact `L ⊆ Ω`. -/
theorem exists_local_agree (hloc : ParamCenterOfMassConvLocalStatement)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (ℝ × E)) (hΩ : IsOpen Ω)
    (G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (hGinf : IsCoordMetricOn Ω Ginf)
    (hGs : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q)
    (hconv : MapCInfConvergenceOnCompacts Ω G Ginf)
    (ι : Type) (W : ι → Set (ℝ × E)) (τ : ι → ℕ → ℝ × E → E) (lam : ι → ℝ × E → ℝ)
    (hW : ∀ β, IsOpen (W β) ∧ W β ⊆ Ω)
    (hτs : ∀ β, ∀ K ⊆ W β, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (τ β k) q)
    (hτc : ∀ β, MapCInfConvergenceOnCompacts (W β) (τ β) Prod.snd)
    (hlam : ∀ β, ContDiffOn ℝ ∞ (lam β) Ω) (hlam0 : ∀ β, ∀ q ∈ Ω, 0 ≤ lam β q)
    (hsupp : ∀ β, Ω ∩ closure (Ω ∩ Function.support (lam β)) ⊆ W β)
    (hlf : ∀ q ∈ Ω, ∃ N ∈ 𝓝 q, {β | (N ∩ Function.support (lam β)).Nonempty}.Finite)
    (S : Set (ℝ × E)) (hSΩ : S ⊆ Ω) (hS : IsOpen S) (hsum : ∀ q ∈ S, ∑ᶠ β, lam β q = 1)
    (q₀ : ℝ × E) (hq₀ : q₀ ∈ S) :
    ∃ O : Set (ℝ × E), IsOpen O ∧ q₀ ∈ O ∧ O ⊆ S ∧ ∃ cm : ℕ → ℝ × E → E,
      MapCInfConvergenceOnCompacts O cm Prod.snd ∧
      (∀ᶠ k in atTop, ∀ q ∈ O, ContDiffAt ℝ ∞ (cm k) q) ∧
      (∀ᶠ k in atTop, EqOn (g2Theta Ω G lam τ k) (cm k) O) ∧
      ∀ L ⊆ Ω, IsCompact L → ∀ a : ℝ, 0 < a →
        ∀ᶠ k in atTop, ∀ q ∈ O, ∀ r : ℝ, a ≤ r → {q.1} ×ˢ Metric.closedBall q.2 r ⊆ L →
          IsBallCentre (g2Energy Ω G lam τ k q) q.2 r (cm k q) := by
  obtain ⟨U, hUo, hq₀U, hUS, cm, h1, h2, h3⟩ := exists_local_package hloc E Ω hΩ G Ginf hGinf
    hGs hconv ι W τ lam hW hτs hτc hlam hlam0 hsupp hlf S hSΩ hS hsum q₀ hq₀
  obtain ⟨C, hCc, hq₀C, hCU⟩ := exists_compact_subset hUo hq₀U
  have hCΩ : C ⊆ Ω := hCU.trans (hUS.trans hSΩ)
  have hOC : interior C ⊆ C := interior_subset
  refine ⟨interior C, isOpen_interior, hq₀C, hOC.trans (hCU.trans hUS), cm,
    fun K hK hKO => h2 K hK (hKO.trans (hOC.trans hCU)), ?_, ?_, ?_⟩
  · exact (h1 C hCU hCc).mono fun k hk q hq => hk q (hOC hq)
  · obtain ⟨a, ha, L, hLΩ, hLc, hb⟩ := exists_comRadius_bounds hΩ hCc hCΩ
    filter_upwards [h3 C hCU hCc L hLΩ hLc a ha] with k hk q hq
    refine ballCentreChoice_eq (hk q (hOC hq) _ (hb q (hOC hq)).1 ?_)
    exact (singleton_prod_closedBall_subset q _).trans (hb q (hOC hq)).2
  · intro L hLΩ hLc a ha
    filter_upwards [h3 C hCU hCc L hLΩ hLc a ha] with k hk q hq
    exact hk q (hOC hq)

/-- **(G2) from its local finite form.** -/
theorem paramCenterOfMassConvergence_of_local (hloc : ParamCenterOfMassConvLocalStatement) :
    ParamCenterOfMassConvergenceStatement := by
  intro E _ _ _ Ω hΩ G Ginf hGinf hGs hconv ι _ W τ lam hW hτs hτc hlam hlam0 hsupp hlf S hSΩ
    hS hsum
  have hpkg := exists_local_agree hloc E Ω hΩ G Ginf hGinf hGs hconv ι W τ lam hW hτs hτc hlam
    hlam0 hsupp hlf S hSΩ hS hsum
  choose O hOo hqO hOS cm hcm hcmd hcmeq hcmb using hpkg
  -- finitely many local packages cover a compact `K ⊆ S`
  have hfin : ∀ K ⊆ S, IsCompact K → ∃ s : Finset S, K ⊆ ⋃ i ∈ s, O i.1 i.2 := by
    intro K hKS hK
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun i : S => O i.1 i.2) (fun i => hOo i.1 i.2)
      fun q hq => mem_iUnion.2 ⟨⟨q, hKS hq⟩, hqO q (hKS hq)⟩
    exact ⟨s, hs⟩
  refine ⟨g2Theta Ω G lam τ, fun K hKS hK => ?_, fun K hKS hK => ?_, ?_⟩
  · obtain ⟨a, ha, L, hLΩ, hLc, hb⟩ := exists_comRadius_bounds hΩ hK (hKS.trans hSΩ)
    obtain ⟨s, hs⟩ := hfin K hKS hK
    refine ⟨a, ha, ?_⟩
    have hev : ∀ᶠ k in atTop, ∀ i ∈ s, EqOn (g2Theta Ω G lam τ k) (cm i.1 i.2 k) (O i.1 i.2) ∧
        ∀ q ∈ O i.1 i.2, ∀ r : ℝ, a ≤ r → {q.1} ×ˢ Metric.closedBall q.2 r ⊆ L →
          IsBallCentre (g2Energy Ω G lam τ k q) q.2 r (cm i.1 i.2 k q) :=
      s.eventually_all.2 fun i _ => (hcmeq i.1 i.2).and (hcmb i.1 i.2 L hLΩ hLc a ha)
    filter_upwards [hev] with k hk q hq
    obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (hs hq)
    have hB := (hk i hi).2 q hqi a le_rfl ((singleton_prod_closedBall_subset q a).trans
      ((Metric.closedBall_subset_closedBall (hb q hq).1).trans (hb q hq).2))
    rw [(hk i hi).1 hqi]
    exact hB
  · obtain ⟨s, hs⟩ := hfin K hKS hK
    have hev : ∀ᶠ k in atTop, ∀ i ∈ s, EqOn (g2Theta Ω G lam τ k) (cm i.1 i.2 k) (O i.1 i.2) ∧
        ∀ q ∈ O i.1 i.2, ContDiffAt ℝ ∞ (cm i.1 i.2 k) q :=
      s.eventually_all.2 fun i _ => (hcmeq i.1 i.2).and (hcmd i.1 i.2)
    filter_upwards [hev] with k hk q hq
    obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (hs hq)
    refine ((hk i hi).2 q hqi).congr_of_eventuallyEq ?_
    filter_upwards [(hOo i.1 i.2).mem_nhds hqi] with y hy
    exact (hk i hi).1 hy
  · refine RicciFlow.Analysis.Calculus.Compactness.mapCInfConvergenceOnCompacts_of_open_cover
      S (fun i : S => O i.1 i.2) (fun i => hOo i.1 i.2)
      (fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, hqO q hq⟩) _ _ fun i => ?_
    exact mapCInfConvergenceOnCompacts_of_eventually_eqOn (hOo i.1 i.2) (hcmeq i.1 i.2)
      (hcm i.1 i.2)

end RicciFlow.Analysis.Manifold
