/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGermFaithful
import OriginalDiscClassBoundsSources

/-! # Meeting the birational open in every regular chart -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Set Filter DifferentialGeometry.ComplexDifferential
open scoped _root_.Topology ContDiff
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Use the original resolution evaluations on a source projective
patch. The points meeting a nonempty Zariski open can be chosen
arbitrarily near the given center in the complex coordinates. -/
def nativeDiscChartDenseContract : Prop :=
  ∀ {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X] (p : M ⟶ X)
    (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] {β : Type*} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ l, v l ∈ 𝒜 1), Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (m : E → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (b : ℂ →+* Γ(X, ⊤)),
      (∀ y a, ε y (M.presheaf.germ (p ⁻¹ᵁ ⊤) (m y) (by simp) (p.app ⊤ (b a))) = a) →
      ∀ (x : E) (k : β), ContinuousAt m x →
        (∃ O : X.Opens, p (m x) ∈ O ∧ IsIso (p ∣_ O)) →
        nativeDiscRegularPatch 𝒜 (p ≫ i) v hv m ε x k →
        let V := i ⁻¹ᵁ Proj.basicOpen 𝒜 (v k)
        ∀ [Algebra ℂ Γ(X, V)],
        (∀ a, algebraMap ℂ Γ(X, V) a =
          X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (b a)) →
        Algebra.trdeg ℂ Γ(X, V) ≤ ↑(Module.finrank ℂ E) →
        ∀ (O : M.Opens) (h : m x ∈ O) (d : ℕ) (t : Fin d → Γ(M, O))
          (F : (Fin d → ℂ) → E),
          let Z := fun y (hy : m y ∈ O) l => ε y (M.presheaf.germ O (m y) hy (t l))
          DifferentiableAt ℂ F (Z x h) → (∀ᶠ y in 𝓝 x, ∀ hy : m y ∈ O, F (Z y hy) = y) →
          ∀ W : X.Opens, Nonempty W → ∃ᶠ y in 𝓝 x, p (m y) ∈ W

/-- Pull a principal open inside the requested open back along
the given germ evaluations. Full rank follows from the local inverse. -/
theorem native_disc_chart_dense : nativeDiscChartDenseContract 𝒜 := by
  intro M X _ _ p i _ β _ _ v hv had E _ _ _ m ε _ b hb x k hm hiso hpatch V _
    hconst hdim O h d t F Z hF hZ W hW
  let U := Proj.basicOpen 𝒜 (v k)
  have hV : IsAffineOpen V := (Proj.isAffineOpen_basicOpen 𝒜 (v k) (hv k) Nat.one_pos).preimage i
  have hx : p (m x) ∈ V := hpatch.1.self_of_nhds
  let : Nonempty V := ⟨⟨_, hx⟩⟩
  have hnear : ∀ᶠ y in 𝓝 x, p (m y) ∈ V :=
    (p.continuous.continuousAt.comp hm).eventually (V.isOpen.eventually_mem hx)
  obtain ⟨e, he⟩ := native_disc_projected_values p m ε b hb V hV hconst x hx
  let z := fun l : {l : β // l ≠ k} => i.app U
    (Proj.awayToSection 𝒜 (v k) (Away.isLocalizationElem (hv k) (hv l)))
  let ψ := fun y (l : {l : β // l ≠ k}) => nativeDiscPatchEval 𝒜 (p ≫ i) m ε (v k)
    (Away.isLocalizationElem (hv k) (hv l)) y
  have hf : ContDiffAt ℂ ∞ ψ x := contDiffAt_pi.mpr fun l => hpatch.2.2 l
  have hi := (native_disc_source_inverse 𝒜 p i v hv had m ε x k hm hiso hpatch
    O h d t F hF hZ).2
  have heq : ∀ᶠ y in 𝓝 x, ∀ l, ψ y l = e y (z l) := by
    filter_upwards [hnear] with y hy
    intro l
    have h' : (p ≫ i) (m y) ∈ Proj.basicOpen 𝒜 (v k) := hy
    dsimp only [ψ]
    rw [nativeDiscPatchEval, dite_eq_left h', (he y hy).1]
    rfl
  have h₁ : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using hW)
  have h₂ : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by
      simpa using (inferInstance : Nonempty V))
  obtain ⟨a, ha, hmem⟩ := hV.exists_basicOpen_le ⟨_, h₁⟩ h₂
  have ha' : a ≠ 0 := by
    intro hzero
    have hn := ((native_disc_scheme_graph p).1 V hV ⟨_, h₂⟩ a).mp hmem
    rw [hzero] at hn
    exact hn (Ideal.zero_mem _)
  have hd := native_disc_germ_faithful e z x ψ hdim hf hi heq a ha'
  intro hbad
  obtain ⟨y, hy, hv', hw⟩ := (hd.and_eventually (hnear.and hbad)).exists
  apply hw
  apply ha
  change m y ∈ p ⁻¹ᵁ X.basicOpen a
  rw [Scheme.preimage_basicOpen, M.mem_basicOpen _ (m y) (show m y ∈ p ⁻¹ᵁ V from hv')]
  rw [(he y hv').1, ← isUnit_iff_ne_zero, isUnit_map_iff] at hy
  exact hy

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_chart_dense))

end DifferentialGeometry.PDE.RicciFlow
end
