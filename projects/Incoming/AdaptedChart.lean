/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted transfer of the prescribed density across a Cartier cover.
-/
import AdaptedCover
import KltFrameCurvature

/-! # One fixed chart near each regular point

At v we use the whole germ of D v in the chart centered at v. Taking
its central value gives the prescribed scalar speed. Differentiating its
logarithm with the chart held fixed gives the background curvature.
-/

noncomputable section
open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open ComplexManifold.PotentialCurrent
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

variable {κ : Type*}

/-- Measure the adapted volume in one local pluricanonical frame at each
point. The coefficient σ is holomorphic, with the indicated central value. -/
def HasAdaptedChartDensity (r : V → (Sℂ ⟶ X))
    (Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (E : Module.Basis Iₙ ℂ F) (ℓ : ℕ) (U : κ → X.Opens) (d : κ → X.functionField)
    (S : κ → (Sℂ ⟶ X) → ℝ) (C : ℝ) (D : V → F → ℝ) : Prop :=
  ∀ v, ∃ (c : KltChart r E v) (j : κ), r v (IsLocalRing.closedPoint ℂ) ∈ U j ∧
    let x := r v (IsLocalRing.closedPoint ℂ)
    let A := X.presheaf.stalk x
    let t := fun l => algebraMap A X.functionField
      (X.presheaf.germ c.patch x c.mem (c.sections l))
    let Δ := Q.det fun l => KaehlerDifferential.D ℂ X.functionField (t l)
    let Jd := ((Pi.basisFun ℂ Iₙ).det.compLinearMap
      (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) c.ψ v : F →L[ℂ] (Iₙ → ℂ)).toLinearMap) E
    let b := chartAt F v
    let z := b v
    ∃ (u : A) (σ : F → ℂ), IsUnit u ∧ algebraMap A X.functionField u = Δ⁻¹ ^ ℓ / d j ∧
      σ z = nativeDiscPointEvaluation (r v) u * Jd ^ ℓ ∧ ContDiffAt ℂ ∞ σ z ∧
      ∀ᶠ y in 𝓝 z, D v y = C * (‖σ y‖ ^ 2 / S j (r (b.symm y))) ^ (1 / (ℓ : ℝ))

variable {r : V → (Sℂ ⟶ X)} {U : κ → X.Opens} {d : κ → X.functionField}
    {S : κ → (Sℂ ⟶ X) → ℝ}
    {Q : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
      (KaehlerDifferential ℂ X.functionField)}
    {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F} {ℓ : ℕ} {C : ℝ} {D : V → F → ℝ}

/-- The central values obey the required pointwise density law. -/
theorem adapted_chart_center (h : HasAdaptedChartDensity r Q E ℓ U d S C D) :
    HasCoverCoefficient r Q E ℓ U d S C (fun v => D v (chartAt F v v)) := by
  intro v
  obtain ⟨c, j, hj, u, σ, hu, he, hz, _, hD⟩ := h v
  refine ⟨c, j, hj, u, hu, he, ?_⟩
  have hm := hD.self_of_nhds
  rw [hz, (chartAt F v).left_inv (mem_chart_source F v)] at hm
  exact hm

omit [Algebra ℂ X.functionField] in
/-- Pass from an equality between stalk units at the center to a
holomorphic change of frame on a neighborhood in the manifold. -/
theorem weight_transition_germ
    (hs : nativeDiscPointSections F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (ht : WeightTransitions r U d S) (hd : ∀ j, d j ≠ 0)
    (j k : κ) (v : V) (hj : r v (IsLocalRing.closedPoint ℂ) ∈ U j)
    (hk : r v (IsLocalRing.closedPoint ℂ) ∈ U k) :
    ∃ f : V → ℂ, ContMDiffAt IC 𝓘(ℂ) ∞ f v ∧ f v ≠ 0 ∧
      ∀ᶠ y in 𝓝 v, S k (r y) = ‖f y‖ ^ 2 * S j (r y) := by
  let m := fun y => r y (IsLocalRing.closedPoint ℂ)
  obtain ⟨a, ha, he, _⟩ := ht j k v hj hk
  obtain ⟨O, ho, b, hb⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty O := ⟨⟨m v, ho⟩⟩
  obtain ⟨g, _, hg⟩ := hs.1.2 O v ho
  let f := fun y => g y b
  have hf : ContMDiffAt IC 𝓘(ℂ) ∞ f v :=
    hs.2 O v ho b f (Eventually.of_forall fun y hy => hg y hy b)
  have he' : d j = X.germToFunctionField O b * d k := by
    rw [← X.algebraMap_germ_eq_germToFunctionField ho, hb, he]
  refine ⟨f, hf, ?_, ?_⟩
  · change g v b ≠ 0
    rw [hg v ho, hb]
    exact (ha.map (nativeDiscPointEvaluation (r v))).ne_zero
  filter_upwards [hs.1.1.continuousAt.eventually (O.isOpen.eventually_mem ho),
    hs.1.1.continuousAt.eventually ((U j).isOpen.eventually_mem hj),
    hs.1.1.continuousAt.eventually ((U k).isOpen.eventually_mem hk)] with y hy hyj hyk
  rw [← X.algebraMap_germ_eq_germToFunctionField hy] at he'
  unfold f
  rw [hg y hy]
  exact weight_transition_value ht hd j k y hyj hyk _ he'

variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ V]

/-- Compute the curvature using any Cartier patch through the center.
The change of frame acts on σ and on the weight before taking roots. -/
theorem adapted_chart_curvature
    (hs : nativeDiscPointSections F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (ht : WeightTransitions r U d S) (hd : ∀ j, d j ≠ 0)
    (h : HasAdaptedChartDensity r Q E ℓ U d S C D) (hC : 0 < C)
    (v : V) (k : κ) (hk : r v (IsLocalRing.closedPoint ℂ) ∈ U k)
    (hS : ContDiffAt ℝ ∞ ((fun y => S k (r y)) ∘ (chartAt F v).symm) (chartAt F v v))
    (hp : 0 < S k (r v)) (u w : TangentSpace II v) :
    2 * modelDdc (Real.log ∘ D v) (chartAt F v v) u w =
      (-2 / (ℓ : ℝ)) * localDdc (fun y => Real.log (S k (r y))) v u w := by
  obtain ⟨c, j, hj, a, σ, ha, _, hz, hσ, hD⟩ := h v
  obtain ⟨f, hf, hn, he⟩ := weight_transition_germ hs ht hd j k v hj hk
  let b := chartAt F v
  let z := b v
  have hv := mem_chart_source F v
  have hb : b.symm z = v := b.left_inv hv
  have ht' : Tendsto b.symm (𝓝 z) (𝓝 v) := by
    simpa only [b.left_inv hv] using (b.continuousAt_symm (b.map_source hv)).tendsto
  have h₁ := IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) v
  have h₂ := contMDiffAt_symm_of_mem_maximalAtlas h₁ (b.map_source hv)
  have hfc : ContMDiffAt IC 𝓘(ℂ) ∞ f (b.symm z) := hb.symm ▸ hf
  have hfn : (f ∘ b.symm) z ≠ 0 := by rw [Function.comp_apply, hb]; exact hn
  have hσn : σ z ≠ 0 := by
    rw [hz]
    exact mul_ne_zero (ha.map (nativeDiscPointEvaluation (r v))).ne_zero
      (pow_ne_zero ℓ c.nonsingular)
  refine klt_chart_curvature v (fun y => S k (r y)) (D v)
    (fun y => (f ∘ b.symm) y * σ y) hC ℓ hS hp
      ((hfc.comp z h₂).contDiffAt.mul hσ) (mul_ne_zero hfn hσn) ?_ u w
  filter_upwards [hD, ht'.eventually he,
    ht'.eventually (hf.continuousAt.eventually_ne hn)] with y hy he' hn'
  dsimp only [Function.comp_apply]
  rw [hy, he', norm_mul, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn'))]

end MMPCheck
end
