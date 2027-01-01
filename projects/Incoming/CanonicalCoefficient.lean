/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the prescribed adapted volume.
-/
import VolumeDensity

/-! # The canonical coefficient on a genuine neighborhood

A representative agrees near the center with the values of the
specified rational function in the local rings. Its value just at
the center would not determine the underlying measure.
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



/-- The coefficient of η^ℓ/d₀ in the ℓth power of the differential tuple. -/
def rationalCoefficient {v : V} (c : KltChart r E v)
    (Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (ℓ : ℕ) (d₀ : X.functionField) : X.functionField :=
  let x := r v (IsLocalRing.closedPoint ℂ)
  let A := X.presheaf.stalk x
  let t := fun l => algebraMap A X.functionField
    (X.presheaf.germ c.patch x c.mem (c.sections l))
  (Q.det fun l => KaehlerDifferential.D ℂ X.functionField (t l))⁻¹ ^ ℓ / d₀

/-- Evaluation in the local rings throughout an ordinary neighborhood. -/
def RepresentsNear (r : V → (Sℂ ⟶ X)) (v : V) (a : X.functionField) (f : V → ℂ) : Prop :=
  ∀ᶠ w in 𝓝 v, ∃ u : X.presheaf.stalk (r w (IsLocalRing.closedPoint ℂ)),
    algebraMap _ X.functionField u = a ∧ f w = nativeDiscPointEvaluation (r w) u

/-- A local representative can be chosen on any of the covering patches. -/
theorem coefficient_representative
    (hs : nativeDiscPointSections F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (hr : IsKltRatio r Q E ℓ U d S C h R) (v : V) (c : KltChart r E v)
    (j : X) (hj : r v (IsLocalRing.closedPoint ℂ) ∈ U j) :
    ∃ f, RepresentsNear r v (rationalCoefficient c Q ℓ (d j)) f := by
  obtain ⟨u, _, he⟩ := ((hr v).2.2 c j hj).1
  obtain ⟨O, ho, a, ha⟩ := X.presheaf.exists_germ_eq u
  have : Nonempty O := ⟨⟨_, ho⟩⟩
  obtain ⟨g, _, hg⟩ := hs.1.2 O v ho
  refine ⟨fun w => g w a, ?_⟩
  unfold RepresentsNear
  filter_upwards [hs.1.1.continuousAt.eventually (O.isOpen.eventually_mem ho)] with w hw
  refine ⟨X.presheaf.germ O _ hw a, ?_, hg w hw a⟩
  rw [X.algebraMap_germ_eq_germToFunctionField hw,
    ← X.algebraMap_germ_eq_germToFunctionField ho, ha]
  exact he

variable [FiniteDimensional ℂ F]

/-- Evaluate the volume in the fixed chart using the determinant of the
tuple composed with the inverse chart, factored by the chain rule. -/
def canonicalDensity {v : V} (c : KltChart r E v)
    (ℓ : ℕ) (S₀ : (Sℂ ⟶ X) → ℝ) (C : ℝ) (f : V → ℂ) (z : F) : ℝ :=
  let b := chartAt F v
  let w := b.symm z
  let J := ((Pi.basisFun ℂ Iₙ).det.compLinearMap
    (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) c.ψ w : F →L[ℂ] (Iₙ → ℂ)).toLinearMap) E
  let A := LinearMap.det (mfderiv IC IC b.symm z : F →L[ℂ] F).toLinearMap
  C * (‖f w * (J * A) ^ ℓ‖ ^ 2 / S₀ (r w)) ^ (1 / (ℓ : ℝ))

/-- Any actual representative of the rational coefficient on any
allowed patch gives the same density near the center. -/
theorem coefficient_density
    (hs : nativeDiscPointSections F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (hr : IsKltRatio r Q E ℓ U d S C h R) (hℓ : 0 < ℓ)
    (hp : ∀ j w, r w (IsLocalRing.closedPoint ℂ) ∈ U j → 0 < S j (r w))
    (v : V) (c : KltChart r E v) (j : X) (hj : r v (IsLocalRing.closedPoint ℂ) ∈ U j)
    {f : V → ℂ} (hf : RepresentsNear r v (rationalCoefficient c Q ℓ (d j)) f) :
    adaptedDensity E h R v =ᶠ[𝓝 (chartAt F v v)] canonicalDensity c ℓ (S j) C f := by
  let b := chartAt F v
  let z := b v
  let J := fun w => ((Pi.basisFun ℂ Iₙ).det.compLinearMap
    (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) c.ψ w : F →L[ℂ] (Iₙ → ℂ)).toLinearMap) E
  obtain ⟨Jb, _, _, hfactor⟩ := moving_jacobian hs c
  have hv := mem_chart_source F v
  have ht : Tendsto b.symm (𝓝 z) (𝓝 v) := by
    simpa only [b.left_inv hv] using (b.continuousAt_symm (b.map_source hv)).tendsto
  have : Nonempty c.patch := ⟨⟨_, c.mem⟩⟩
  filter_upwards [ht.eventually hf, ht.eventually c.germ.eventually_nhds, hfactor,
    moving_gram E h v, ht.eventually (hs.1.1.continuousAt.eventually
      ((U j).isOpen.eventually_mem hj))] with y hfy hcy hfac hgram hjw
  let w := b.symm y
  let a := LinearMap.det (mfderiv IC IC b.symm y : F →L[ℂ] F).toLinearMap
  have hy : Jb y = J w * a := hfac.2
  have hn : J w ≠ 0 := fun hh => hfac.1 (hy.trans (by rw [hh, zero_mul]))
  obtain ⟨hw, _⟩ := hcy.self_of_nhds
  change r w (IsLocalRing.closedPoint ℂ) ∈ c.patch at hw
  let c' : KltChart r E w := ⟨c.patch, hw, c.sections, c.ψ, hcy, hn⟩
  obtain ⟨u, hu, he⟩ := hfy
  have hu' : algebraMap _ X.functionField u = rationalCoefficient c' Q ℓ (d j) := by
    rw [hu]
    unfold rationalCoefficient
    dsimp only [c']
    simp only [X.algebraMap_germ_eq_germToFunctionField c.mem,
      X.algebraMap_germ_eq_germToFunctionField hw]
  have hm : C * (‖f w * J w ^ ℓ‖ ^ 2 / S j (r w)) ^ (1 / (ℓ : ℝ)) =
      R w * kltCoefficient E h w := by
    rw [show f w = _ from he]
    exact ((hr w).2.2 c' j hjw).2 u hu'
  dsimp only [adaptedDensity, canonicalDensity]
  rw [hgram, ← mul_assoc]
  exact (congrArg (fun t => t * ‖a‖ ^ 2) hm.symm).trans
    (root_jacobian _ _ a hℓ (hp j w hjw) C)

end MMPCheck
end
