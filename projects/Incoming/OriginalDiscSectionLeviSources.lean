/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSectionLevi
import OriginalDiscAvoidCancellationSources

/-! # A full-measure logarithm for the lifted projective open -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Filter
open scoped _root_.Topology ContDiff

open _root_.MeasureTheory

/-- On the preimage of a specified scheme open, produce a full-measure
auxiliary open by a single section. Its logarithm realizes the original
projective Levi form without a multiplicative loss. -/
def nativeDiscFullLogContract : Prop :=
  ∀ {M X : Scheme.{u}} (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (O : X.Opens),
    IsCompact (O : Set X) →
    ∀ {β : Type*} [Fintype β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
      Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)],
      nativeDiscLocalValues m ε →
    ∀ (Ω : TopologicalSpace.Opens Y) [MeasurableSpace Ω] [BorelSpace Ω]
      (μ : Measure Ω) [SFinite μ], (∀ y, y ∈ Ω ↔ p (m y) ∈ O) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E],
      ∃ (W : TopologicalSpace.Opens Y) (H : Y → ℝ), W ≤ Ω ∧
        (∀ ν : Measure Ω, ν ≪ μ → ∀ᵐ x ∂ν, x.val ∈ W) ∧
        (∀ x ∈ W, 1 ≤ H x) ∧ (∀ z : ℝ, IsCompact {x : Y | x ∈ W ∧ H x ≤ z}) ∧
        ∀ (γ : E → Y) (x : E) (b : β), γ x ∈ W →
          nativeDiscRegularPatch 𝒜 (p ≫ i) v hv (m ∘ γ) (fun z => ε (γ z)) x b →
          let Z := nativeDiscPatchEval 𝒜 (p ≫ i) (m ∘ γ) (fun z => ε (γ z)) (v b)
          let t := fun y => ∑ k, ‖Z (Away.isLocalizationElem (hv b) (hv k)) y‖ ^ 2
          ContDiffAt ℝ ∞ (H ∘ γ) x ∧ ∀ w, 0 ≤ nativeDiscLevi (H ∘ γ) x w ∧
            nativeDiscLevi (H ∘ γ) x w = nativeDiscLevi (Real.log ∘ t) x w

/-- Work on the positive locus of the selected section.
Its logarithmic curvature there is exactly the projective one. -/
theorem native_disc_full_log : nativeDiscFullLogContract 𝒜 := by
  intro M X p i _ O hO β _ v hv ha Y _ _ m ε _ hm Ω _ _ μ _ ho E _ _
  obtain ⟨L, hl, a, d, hd⟩ := native_disc_open_rows 𝒜 i O hO v hv ha
  obtain ⟨N, hn, g, hg, he⟩ := native_disc_homogeneous_rows 𝒜 i
    (fun r => v (a r)) (fun r => hv (a r)) (fun r (_ : Unit) => d r)
  let G := fun r => g r ()
  have hG (r) : G r ∈ 𝒜 N := hg r ()
  have hopen (y) : y ∈ Ω ↔ ∃ r, (p ≫ i) (m y) ∈ Proj.basicOpen 𝒜 (G r) := by
    rw [ho, hd]
    apply exists_congr
    intro r
    change p (m y) ∈ X.basicOpen (d r) ↔ p (m y) ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (g r ())
    rw [(he r ()).2.2]
  obtain ⟨u, q, C, hC, hc, hμ, hq⟩ := native_disc_full_section 𝒜 (p ≫ i) v hv ha hn G hG
    m ε hm Ω μ hopen
  let W : TopologicalSpace.Opens Y := ⟨{y | 0 < q y}, isOpen_lt continuous_const hc⟩
  let κ := 1 / (N : ℝ)
  have hκ : 0 < κ := one_div_pos.mpr (by exact_mod_cast hn)
  let H := fun y => 1 - κ * Real.log (q y)
  refine ⟨W, H, fun y hy => (hq y).2.1 hy, hμ, ?_, ?_, ?_⟩
  · intro y hy
    have hp : 0 < q y := hy
    have ht := mul_nonpos_of_nonneg_of_nonpos hκ.le (Real.log_nonpos hp.le (hq y).1.2)
    change 1 ≤ 1 - κ * Real.log (q y)
    linarith only [ht]
  · intro z
    have hset : {y : Y | y ∈ W ∧ H y ≤ z} =
        {y : Y | 0 < q y ∧ 1 - z ≤ κ * Real.log (q y)} := by
      ext y
      exact and_congr_right' sub_le_comm
    rw [hset]
    exact (native_disc_log_levels q κ hc hκ).1 _
  intro γ x b hx hr Z t
  let f := fun r => Z (Away.isLocalizationElem (hv b) (hG r))
  let z := fun k => Z (Away.isLocalizationElem (hv b) (hv k))
  let F := fun y => ∑ r, (u r : ℂ) * f r y
  have hf : ContDiffAt ℂ ∞ F x := by
    refine ContDiffAt.sum fun r _ => contDiffAt_const.mul ?_
    exact native_disc_pole_charts 𝒜 (p ≫ i) v hv ha (m ∘ γ) (fun z => ε (γ z)) x b hr _
  have ht : 0 < t x := (native_disc_log_denominator 𝒜 (p ≫ i) v hv (m ∘ γ)
    (fun z => ε (γ z)) x b hr).1
  apply native_disc_section_levi F z x (q ∘ γ) C N hC hn hf hr.2.2 ht hx
  filter_upwards [hr.1] with y hy
  simp only [F, f, z, Z, nativeDiscPatchEval, dite_eq_left hy]
  exact ((hq (γ y)).2.2 b hy).2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_full_log))

end DifferentialGeometry.PDE.RicciFlow
end
