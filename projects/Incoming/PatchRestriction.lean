/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu initial-current restriction.
-/
import CompactTestInduction

/-! # From single-patch currents to regular tests -/

noncomputable section
open Set Filter MeasureTheory Bundle IsManifold Manifold
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.DifferentialForm (chartPullback contDiffOn_chartPullback)
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E V Y β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace V] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, E) ∞ V] [TopologicalSpace Y] [Fintype β] [DecidableEq β]
    {m n : ℕ}
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)


variable [T2Space Y] [T2Space V] [SecondCountableTopology V]

/-- Weak convergence on the variety need only be used on the extensions
of single affine tests away from its singularities. Pass to the current
of the given metric after decomposing the test, at positive times only. -/
theorem patch_restriction (w : Y → β → ℂ) (p : V → Y) : PatchRestriction (E := E) w p := by
  intro hw hn hp hg n m b hm T hT g A χ φ u hu hb hA met weak
  have hmet := fun s hs => (met s hs).1
  refine (ambient_current_iff hw hn hg b hm hT hA hmet).mpr
    ((regular_current_iff_invariant b hm hT hA hmet).mpr ?_)
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let k := g (T / 2)
  have h₀ : IsPhysicalL1Loc k (u ∘ p) := by
    obtain ⟨C, hC⟩ := hb
    exact initial_physical_integrable k (hu.comp hp.continuous) ⟨C, fun x => hC (p x)⟩
  have hφ (s : ℝ) := isPhysicalL1Loc_of_continuous k (φ s).contMDiff.continuous
  let F := fun (s : ℝ) (σ : Form E V m) => currentValue jPullbackSmooth b hm (A + s • χ) (φ s) σ
  let L := fun (σ : Form E V m) => currentValue jPullbackSmooth b hm A (u ∘ p) σ
  let P := fun (σ : Form E V m) => Tendsto (fun s => F s σ) (𝓝[>] 0) (𝓝 (L σ))
  have hzero : P 0 := by
    have hz : IsTestForm (0 : Form E V m) := ⟨∅, isCompact_empty, fun _ _ => rfl⟩
    have fz (s : ℝ) : F s 0 = 0 := by
      simpa only [zero_smul, zero_mul] using
        currentValue_smul jPullbackSmooth b hm k (A + s • χ) (hφ s) 0 hz
    have lz : L 0 = 0 := by
      simpa only [zero_smul, zero_mul] using currentValue_smul jPullbackSmooth b hm k A h₀ 0 hz
    unfold P
    simp only [fz, lz]
    exact tendsto_const_nhds
  have hadd : ∀ σ τ : Form E V m, IsTestForm σ → IsTestForm τ → P σ → P τ → P (σ + τ) := by
    intro σ τ hσ hτ hs ht
    have e (s) : F s (σ + τ) = F s σ + F s τ :=
      currentValue_add jPullbackSmooth b hm k _ (hφ s) hσ hτ
    have l : L (σ + τ) = L σ + L τ := currentValue_add jPullbackSmooth b hm k _ h₀ hσ hτ
    unfold P at *
    simp only [e, l]
    exact hs.add ht
  intro σ hj
  have hpσ : P σ.val := by
    refine compact_test_induction P hzero hadd ?_ σ hj
    intro x
    obtain ⟨U, ho, hx, H⟩ := patch_local (m := m) hw hn hp hg x
    exact ⟨U, ho, hx, fun K hK i τ hτ h => weak ⟨τ, K, hK, hτ⟩ (H K hK i τ hτ h)⟩
  apply Tendsto.congr' _ hpσ
  filter_upwards [Ioo_mem_nhdsGT hT] with s hs
  dsimp only [F]
  rw [(met s hs).2]
  exact output2c_clause jPullbackSmooth b hm (A + s • χ) (φ s) (φ s).contMDiff σ.val σ.property

end MMPCheck.Projective
end
