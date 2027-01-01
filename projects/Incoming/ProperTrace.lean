/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted weak initial trace at a positive restart time.
-/
import RegularCurrent

/-! # Weak initial trace after a restart at an interior time

A fixed smooth volume expresses the potential pairing as an integral
of a jointly continuous function with support in a fixed compact set.
The affine background contributes a continuous affine function of time.
-/

noncomputable section
open Set Filter MeasureTheory Bundle IsManifold Manifold
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [FiniteDimensional ℂ E] [T2Space V] [SecondCountableTopology V] {m n : ℕ}

attribute [local instance] ComplexManifold.realIsManifold
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := V)

private theorem continuous_weighted_test (b : Module.Basis (Fin n) ℝ E)
    (g : SmoothRiemannianMetric II V) {L : ℝ} {φ : ℝ → C^∞⟮II, V; ℝ⟯}
    (hφ : ContinuousOn (fun p : ℝ × V => φ p.1 p.2) (Ioo 0 L ×ˢ univ))
    {τ : Form E V n} (hτ : IsTestForm τ) :
    ContinuousOn (fun s => weightedTopIntegral b (φ s) τ) (Ioo 0 L) := by
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let : IsFiniteMeasureOnCompacts (μ g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := II) (M := V) g
  obtain ⟨K, hK, hs⟩ := hτ
  let f := fun s x => φ s x * formDensity g b τ x
  have hc : ContinuousOn (Function.uncurry f) (Ioo 0 L ×ˢ univ) :=
    hφ.mul ((continuous_formDensity g b τ).comp continuous_snd).continuousOn
  have hi := continuousOn_integral_of_compact_support (μ := μ g) (f := f) hK hc
    (fun _ x _ hx => by
      unfold f
      rw [formDensity_eq_zero_of_vanish g b (hs x hx), mul_zero])
  exact hi.congr fun s _ => weightedTopIntegral_eq_integral g
    (isPhysicalL1Loc_of_continuous g (φ s).contMDiff.continuous) b τ ⟨K, hK, hs⟩

/-- On shifting an affine family by an interior time a, the new background
is A + a • χ and the new initial potential is exactly the value at a.
Only joint continuity in time and space is needed for the limit. -/
theorem proper_trace (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (g : SmoothRiemannianMetric II V) {a L : ℝ} (ha : a ∈ Ioo 0 L)
    {ωₜ : ℝ → Form E V 2} {A χ : Form E V 2} {φ : ℝ → C^∞⟮II, V; ℝ⟯}
    (hφ : ContinuousOn (fun p : ℝ × V => φ p.1 p.2) (Ioo 0 L ×ˢ univ))
    (hωₜ : ∀ s ∈ Ioo 0 L, ωₜ s = A + s • χ + manifoldDdc J (φ s) (φ s).contMDiff) :
    RegularCurrentTests b hm (fun s => ωₜ (a + s)) (A + a • χ) (φ a) := by
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  intro σ
  obtain ⟨K, hK, hσ⟩ := σ.property
  have hdeg : 2 + m = n * 2 := by omega
  let F := fun C : Form E V 2 => topIntegral b (castForm hdeg (wedge C σ.val))
  have hf : Continuous (fun s : ℝ => F (A + s • χ)) := by
    have he (s : ℝ) : F (A + s • χ) = F A + s * F χ := by
      unfold F
      rw [add_wedge, castForm_add, topIntegral_add b _ _ hK hK
        (vanishesOff_castForm hdeg (vanishesOff_wedge_right A hσ))
        (vanishesOff_castForm hdeg (vanishesOff_wedge_right (s • χ) hσ)),
        smul_wedge, castForm_smul, topIntegral_smul]
    simp only [he]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have ht : IsTestForm (castForm hm (formDdc jPullbackSmooth σ.val)) :=
    ⟨K, hK, vanishesOff_castForm_formDdc jPullbackSmooth hm hK hσ⟩
  have hc : ContinuousOn
      (fun s => currentValue jPullbackSmooth b hm (A + s • χ) (φ s) σ.val) (Ioo 0 L) :=
    hf.continuousOn.add (continuous_weighted_test b g hφ ht)
  have hs : Tendsto (fun s : ℝ => a + s) (𝓝[>] 0) (𝓝 a) := by
    have h₀ : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using (tendsto_const_nhds (x := a)).add h₀
  apply ((hc.continuousAt (isOpen_Ioo.mem_nhds ha)).tendsto.comp hs).congr'
  filter_upwards [hs.eventually (isOpen_Ioo.eventually_mem ha)] with s hs'
  dsimp only [Function.comp_apply]
  rw [hωₜ _ hs']
  exact output2c_clause jPullbackSmooth b hm (A + (a + s) • χ) (φ (a + s))
    (φ (a + s)).contMDiff σ.val σ.property

end MMPCheck
end
