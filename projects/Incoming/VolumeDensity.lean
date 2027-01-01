/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the prescribed adapted volume.
-/
import RatioGerm
import MovingJacobian
import MovingGram
import RootJacobian

/-! # The adapted density in a fixed chart

The ratio obtained from the canonical form first gives the density at
each point in its own basis. Moving the basis to a single fixed chart
produces the same real Jacobian on both sides of the equation.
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



variable [FiniteDimensional ℂ F]

/-- Density in a fixed chart for the volume R times n! times the
reference Riemannian volume, with the Haar normalization of E. -/
def adaptedDensity (E : Module.Basis Iₙ ℂ F) (h : SmoothRiemannianMetric II V)
    (R : V → ℝ) (v : V) (y : F) : ℝ :=
  let b := chartAt F v
  R (b.symm y) * (((Module.finrank ℂ F).factorial : ℝ) *
    MixedTrace.chartGramDensity h b (complexRealBasis (E := F) E) y)

omit [FiniteDimensional ℂ F] in
/-- Evaluation at the chart center. -/
theorem adapted_density_center (E : Module.Basis Iₙ ℂ F) (h : SmoothRiemannianMetric II V)
    (R : V → ℝ) (v : V) :
    adaptedDensity E h R v (chartAt F v v) = R v * kltCoefficient E h v := by
  change R ((chartAt F v).symm (chartAt F v v)) * _ = _
  rw [chart_gram_center E h v, (chartAt F v).left_inv (mem_chart_source F v)]

/-- A pointwise volume law on the selected subcover implies the density
germ on the original cover. The comparison uses the same fixed chart
on a neighborhood, including its full Jacobian. -/
theorem density_from_ratio {κ : Type*} {U₀ : κ → X.Opens} {d₀ : κ → X.functionField}
    {S₀ : κ → (Sℂ ⟶ X) → ℝ} (k : X → κ) (W : X → X.Opens)
    (hk : ∀ x, x ∈ W x ∧ W x ≤ U₀ (k x))
    (hs : nativeDiscPointSections F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (hℓ : 0 < ℓ) (hp : ∀ j w, r w (IsLocalRing.closedPoint ℂ) ∈ U₀ j → 0 < S₀ j (r w))
    (hr : IsKltRatio r Q E ℓ W (d₀ ∘ k) (S₀ ∘ k) C h R) :
    HasAdaptedChartDensity r Q E ℓ U₀ d₀ S₀ C (adaptedDensity E h R) := by
  intro v
  let x := r v (IsLocalRing.closedPoint ℂ)
  let b := chartAt F v
  let z := b v
  obtain ⟨c⟩ := (hr v).2.1
  let J := fun w => ((Pi.basisFun ℂ Iₙ).det.compLinearMap
    (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) c.ψ w : F →L[ℂ] (Iₙ → ℂ)).toLinearMap) E
  obtain ⟨u, f, hu, hunit, hfv, hf, hnear⟩ := ratio_germ hs hr v c x (hk x).1
  obtain ⟨Jb, hJ, hJv, hfactor⟩ := moving_jacobian hs c
  let σ := fun y => f (b.symm y) * Jb y ^ ℓ
  have hv := mem_chart_source F v
  have hb : b.symm z = v := b.left_inv hv
  have ht : Tendsto b.symm (𝓝 z) (𝓝 v) := by
    simpa only [b.left_inv hv] using (b.continuousAt_symm (b.map_source hv)).tendsto
  have hf' : ContMDiffAt IC 𝓘(ℂ) ∞ f (b.symm z) := hb.symm ▸ hf
  have hc := contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) v) (b.map_source hv)
  have hσ : ContDiffAt ℂ ∞ σ z := (hf'.comp z hc).contDiffAt.mul (hJ.pow ℓ)
  have hx : x ∈ U₀ (k x) := (hk x).2 (hk x).1
  refine ⟨c, k x, hx, u, σ, hu, hunit, ?_, hσ, ?_⟩
  · change f (b.symm z) * Jb z ^ ℓ = _
    rw [hb, hfv, hJv]
  filter_upwards [ht.eventually hnear, hfactor, moving_gram E h v,
    ht.eventually (hs.1.1.continuousAt.eventually ((U₀ (k x)).isOpen.eventually_mem hx))]
    with y hval hfac hgram hym
  let a := LinearMap.det (mfderiv IC IC b.symm y : F →L[ℂ] F).toLinearMap
  have hy : Jb y = J (b.symm y) * a := hfac.2
  have hn : J (b.symm y) ≠ 0 := by
    intro he
    exact hfac.1 (hy.trans (by rw [he, zero_mul]))
  have hv' : C * (‖f (b.symm y) * J (b.symm y) ^ ℓ‖ ^ 2 /
      S₀ (k x) (r (b.symm y))) ^ (1 / (ℓ : ℝ)) = R (b.symm y) * kltCoefficient E h (b.symm y) :=
    hval hn
  change R (b.symm y) * (((Module.finrank ℂ F).factorial : ℝ) *
      MixedTrace.chartGramDensity h b (complexRealBasis (E := F) E) y) =
    C * (‖f (b.symm y) * Jb y ^ ℓ‖ ^ 2 / S₀ (k x) (r (b.symm y))) ^ (1 / (ℓ : ℝ))
  rw [hgram, ← mul_assoc, ← hv', hy]
  exact root_jacobian _ _ a hℓ (hp _ _ hym) C

end MMPCheck
end
