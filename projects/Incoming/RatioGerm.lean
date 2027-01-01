/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the prescribed adapted volume.
-/
import AdaptedChart

/-! # A single regular function for the local unit near a center

An algebraic coordinate tuple extends to nearby points using the same
sections. Its rational determinant stays fixed. Thus the stalk unit from
the frame calculation at the center can be represented by one regular
function and then used at every nearby point.
-/

noncomputable section
open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

variable {r : V → (Sℂ ⟶ X)}
    {Q : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
      (KaehlerDifferential ℂ X.functionField)}
    {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F} {ℓ : ℕ}
    {U : X → X.Opens} {d : X → X.functionField}
    {S : X → (Sℂ ⟶ X) → ℝ} {C : ℝ} {h : SmoothRiemannianMetric 𝓘(ℝ, F) V} {R : V → ℝ}


/-- Continue the frame coefficient through the same algebraic chart.
The nonsingularity test is left as a condition on nearby points so that
one can use the fixed-chart Jacobian to check it. -/
theorem ratio_germ
    (hs : nativeDiscPointSections F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (hr : IsKltRatio r Q E ℓ U d S C h R) (v : V) (c : KltChart r E v)
    (j : X) (hj : r v (IsLocalRing.closedPoint ℂ) ∈ U j) :
    let x := r v (IsLocalRing.closedPoint ℂ)
    let A := X.presheaf.stalk x
    let t := fun l => algebraMap A X.functionField
      (X.presheaf.germ c.patch x c.mem (c.sections l))
    let Δ := Q.det fun l => KaehlerDifferential.D ℂ X.functionField (t l)
    let J := fun w => ((Pi.basisFun ℂ Iₙ).det.compLinearMap
      (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) c.ψ w : F →L[ℂ] (Iₙ → ℂ)).toLinearMap) E
    ∃ (u : A) (f : V → ℂ), IsUnit u ∧ algebraMap A X.functionField u = Δ⁻¹ ^ ℓ / d j ∧
      f v = nativeDiscPointEvaluation (r v) u ∧ ContMDiffAt IC 𝓘(ℂ) ∞ f v ∧
      ∀ᶠ w in 𝓝 v, J w ≠ 0 →
        C * (‖f w * J w ^ ℓ‖ ^ 2 / S j (r w)) ^ (1 / (ℓ : ℝ)) =
          R w * kltCoefficient E h w := by
  intro x A t Δ J
  let m := fun w => r w (IsLocalRing.closedPoint ℂ)
  obtain ⟨u, hu, he⟩ := ((hr v).2.2 c j hj).1
  obtain ⟨O, ho, a, ha⟩ := X.presheaf.exists_germ_eq u
  have : Nonempty O := ⟨⟨x, ho⟩⟩
  have : Nonempty c.patch := ⟨⟨x, c.mem⟩⟩
  obtain ⟨g, _, hg⟩ := hs.1.2 O v ho
  let f := fun w => g w a
  have hf : ContMDiffAt IC 𝓘(ℂ) ∞ f v :=
    hs.2 O v ho a f (Eventually.of_forall fun w hw => hg w hw a)
  refine ⟨u, f, hu, he, ?_, hf, ?_⟩
  · unfold f
    rw [hg v ho, ha]
  have hrat : X.germToFunctionField O a = Δ⁻¹ ^ ℓ / d j := by
    rw [← X.algebraMap_germ_eq_germToFunctionField ho, ha]
    exact he
  filter_upwards [hs.1.1.continuousAt.eventually (O.isOpen.eventually_mem ho),
    hs.1.1.continuousAt.eventually ((U j).isOpen.eventually_mem hj),
    eventually_eventually_nhds.mpr c.germ] with w hw hjw hwg
  intro hn
  let y := m w
  obtain ⟨hy, _⟩ := hwg.self_of_nhds
  let c' : KltChart r E w := ⟨c.patch, hy, c.sections, c.ψ, hwg, hn⟩
  let u' := X.presheaf.germ O y hw a
  have ht (l) : algebraMap (X.presheaf.stalk y) X.functionField
      (X.presheaf.germ c.patch y hy (c.sections l)) = t l := by
    unfold t
    rw [X.algebraMap_germ_eq_germToFunctionField hy,
      X.algebraMap_germ_eq_germToFunctionField c.mem]
  have eq : algebraMap (X.presheaf.stalk y) X.functionField u' =
      (Q.det fun l => KaehlerDifferential.D ℂ X.functionField
        (algebraMap (X.presheaf.stalk y) X.functionField
          (X.presheaf.germ c.patch y hy (c.sections l))))⁻¹ ^ ℓ / d j := by
    unfold u'
    rw [X.algebraMap_germ_eq_germToFunctionField hw, hrat]
    simp only [ht]
    rfl
  unfold f
  rw [hg w hw]
  exact ((hr w).2.2 c' j hjw).2 u' eq

end MMPCheck
end
