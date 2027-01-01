/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.UniformCompositionJets
import RicciFlow.Analysis.Calculus.SpatialJetContinuity
import RicciFlow.Geometry.Manifold.CompactTargetJets

/-!
# Uniform product jets with actual manifold inputs

Actual jointly finite-smooth geometry supplies all coordinate jets. A compact
image in one actual chart is covered by the chosen finite input cores. The
resulting composition constant is selected before the manifold input and
uses precisely its derivatives through the stated finite order.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Analysis
namespace ChartedSpace
variable {P X V E H M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Actual jointly Cm geometry and finite preferred-chart cores give one
constant before every Cm manifold input. The product retains joint Cm regularity
and all actual spatial jets through m are bounded by the same finite input norm. -/
theorem exists_uniform_manifold_mul_comp_jet_bound
    (m : ℕ) {A : Set P} {U : Set X} {W : Set V}
    (hA : IsOpen A) (hU : IsOpen U) (hW : IsOpen W)
    {C : Set P} (hC : IsCompact C) (hCA : C ⊆ A)
    {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U)
    {L : Set V} (hL : IsCompact L) (hLW : L ⊆ W)
    (a : P × (X × V) → ℝ) (Y : P × (X × V) → M)
    (ha : ContDiffOn ℝ m a (A ×ˢ (U ×ˢ W)))
    (hY : ContMDiffOn 𝓘(ℝ, P × (X × V)) I m Y (A ×ˢ (U ×ˢ W)))
    (b : M) (hYb : MapsTo Y (A ×ˢ (U ×ˢ W)) (extChartAt I b).source)
    {ι : Type*} [Finite ι] (centers : ι → M) (cores : ι → Set E)
    (hcores : ∀ i, IsCompact (cores i))
    (hcoreTargets : ∀ i, cores i ⊆ (extChartAt I (centers i)).target)
    (hcover : ∀ p ∈ C, ∀ x ∈ K, ∀ v ∈ L,
      ∃ i, Y (p, x, v) ∈ (extChartAt I (centers i)).symm '' cores i) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) m φ →
      ContDiffOn ℝ m (fun z => a z * φ (Y z)) (A ×ˢ (U ×ˢ W)) ∧
      ∀ B : ℝ, 0 ≤ B →
        (∀ i, ∀ y ∈ cores i, ∀ q : ℕ, q ≤ m →
          ‖iteratedFDeriv ℝ q (φ ∘ (extChartAt I (centers i)).symm) y‖ ≤ B) →
        ∀ p ∈ C, ∀ x ∈ K, ∀ v ∈ L, ∀ q : ℕ, q ≤ m →
          ‖iteratedFDeriv ℝ q (fun x => a (p, x, v) * φ (Y (p, x, v))) x‖ ≤ D * B := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let y : P × (X × V) → E := fun z => extChartAt I b (Y z)
  have hy : ContDiffOn ℝ m y (A ×ˢ (U ×ˢ W)) :=
    ((contMDiffOn_extChartAt (I := I) (n := m) (x := b)).comp hY
      (fun z hz => by
        change Y z ∈ (chartAt H b).source
        rw [← extChartAt_source (I := I) b]
        exact hYb hz)).contDiffOn
  let T := Y '' (C ×ˢ (K ×ˢ L))
  have hT : IsCompact T := (hC.prod (hK.prod hL)).image_of_continuousOn
    (hY.continuousOn.mono (Set.prod_mono hCA (Set.prod_mono hKU hLW)))
  have hTb : T ⊆ (extChartAt I b).source := by
    rintro z ⟨w, hw, rfl⟩
    exact hYb ⟨hCA hw.1, hKU hw.2.1, hLW hw.2.2⟩
  have hTc : ∀ z ∈ T, ∃ i, z ∈ (extChartAt I (centers i)).symm '' cores i := by
    rintro z ⟨w, hw, rfl⟩
    exact hcover w.1 hw.1 w.2.1 hw.2.1 w.2.2 hw.2.2
  obtain ⟨D₁, hD₁, htarget⟩ := exists_compact_target_chart_jet_bound
    (I := I) m centers b cores hcores hcoreTargets hT hTb hTc
  let a' (p : C × L) (x : X) := a (p.1, x, p.2)
  let y' (p : C × L) (x : X) := y (p.1, x, p.2)
  have ha' (p : C × L) : ContDiffOn ℝ m (a' p) U :=
    contDiffOn_middle_slice ha (hCA p.1.property) (hLW p.2.property)
  have hy' (p : C × L) : ContDiffOn ℝ m (y' p) U :=
    contDiffOn_middle_slice hy (hCA p.1.property) (hLW p.2.property)
  have hymap (p : C × L) : MapsTo (y' p) U (extChartAt I b).target :=
    fun x hx => (extChartAt I b).map_source
      (hYb ⟨hCA p.1.property, hx, hLW p.2.property⟩)
  have hmap : Continuous (fun z : (C × L) × X =>
      (((z.1.1 : P), (z.1.2 : V)), z.2)) := by fun_prop
  have haj (q : ℕ) (hq : q ≤ m) : ContinuousOn
      (fun z : (C × L) × X => iteratedFDeriv ℝ q (a' z.1) z.2) (univ ×ˢ U) :=
    (continuousOn_iteratedFDeriv_middle hA hU hW ha hq).comp hmap.continuousOn
      (fun z hz => ⟨⟨hCA z.1.1.property, hLW z.1.2.property⟩, hz.2⟩)
  have hyj (q : ℕ) (hq : q ≤ m) : ContinuousOn
      (fun z : (C × L) × X => iteratedFDeriv ℝ q (y' z.1) z.2) (univ ×ˢ U) :=
    (continuousOn_iteratedFDeriv_middle hA hU hW hy hq).comp hmap.continuousOn
      (fun z hz => ⟨⟨hCA z.1.1.property, hLW z.1.2.property⟩, hz.2⟩)
  obtain ⟨D₂, hD₂, hcomp⟩ := exists_uniform_mul_comp_jet_bound
    m hU (isOpen_extChartAt_target b) a' y' ha' hy' hymap haj hyj hK hKU
  refine ⟨D₂ * D₁, mul_nonneg hD₂ (by linarith), ?_⟩
  intro φ hφ
  refine ⟨ha.mul (hφ.comp_contMDiffOn hY).contDiffOn, ?_⟩
  let φ' : E → ℝ := φ ∘ (extChartAt I b).symm
  have hφ' : ContDiffOn ℝ m φ' (extChartAt I b).target :=
    (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm b)).contDiffOn
  intro B hB hinput p hp x hx v hv q hq
  have hBj : ∀ z ∈ (fun w : (C × L) × X => y' w.1 w.2) '' (univ ×ˢ K),
      ∀ k : ℕ, k ≤ m → ‖iteratedFDeriv ℝ k φ' z‖ ≤ D₁ * B := by
    rintro z ⟨w, hw, rfl⟩ k hk
    exact htarget φ hφ B hB hinput (Y (w.1.1, w.2, w.1.2))
      ⟨((w.1.1 : P), w.2, (w.1.2 : V)),
        ⟨w.1.1.property, hw.2, w.1.2.property⟩, rfl⟩ k hk
  have hbound := hcomp φ' hφ' (D₁ * B) (mul_nonneg (by linarith) hB) hBj
    (⟨p, hp⟩, ⟨v, hv⟩) x hx q hq
  have heq : EqOn (fun x => a (p, x, v) * φ (Y (p, x, v)))
      (fun x => a' (⟨p, hp⟩, ⟨v, hv⟩) x * φ' (y' (⟨p, hp⟩, ⟨v, hv⟩) x)) U := by
    intro z hz
    have hzY : Y (p, z, v) ∈ (extChartAt I b).source := hYb ⟨hCA hp, hz, hLW hv⟩
    simp only [a', y', y, φ', Function.comp_apply, (extChartAt I b).left_inv hzY]
  rw [((heq.eventuallyEq_of_mem (hU.mem_nhds (hKU hx))).iteratedFDeriv ℝ q).eq_of_nhds]
  simpa only [mul_assoc] using hbound

end ChartedSpace
