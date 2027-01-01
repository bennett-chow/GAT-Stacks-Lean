/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenSelector

/-! # Sard for the split coordinates in dimension `n`

Bamler III, arXiv:2009.03243v2, proof of `Prop_Slicing`, `eq_properties_Sigma` (line 6950):
for almost every `(t, a)` the fiber `y(t, ·)⁻¹(a)` is regular. This proves the child
`SplitFiberSardStatementGen` with Sard (`ContMDiff.sard_of_isCompact`) for
`Φ(t, x) = (t, y(θ t, x))` on `ℝ × M`, where `θ` is a smooth time reparametrization into the
splitting band which is the identity on `[-2, -1]`. At `(t, x)` with `t ∈ [-2, -1]`, onto
`dΦ` gives onto `d(y(t, ·))`: `fst ∘ Φ = fst` forces the time component of a preimage of
`(0, v)` to vanish.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **Sard for the split coordinates.** -/
theorem splitFiberSardGen {n : ℕ} : SplitFiberSardStatementGen.{u} E n := by
  intro _ _ A X δ y hrows i
  set M := (X i).data.M
  let ψ : ContDiffBump (-3 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let θ : ℝ → ℝ := fun t => -3 / 2 + (t - -3 / 2) * ψ t
  have hθs : ContDiff ℝ ∞ θ :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul ψ.contDiff)
  have hθid : ∀ t ∈ Icc (-2 : ℝ) (-1), θ t = t := by
    intro t ht
    have h1 : ψ t = 1 := by
      apply ψ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -(1 / 2 : ℝ) ≤ t - -3 / 2 ∧ t - -3 / 2 ≤ 1 / 2
      constructor <;> linarith only [ht.1, ht.2]
    simp only [θ, h1, mul_one]
    ring
  have hθmem : ∀ t, θ t ∈ Icc (splittingStart 0 (δ i) 1) (splittingEnd 0 (δ i) 1) := by
    intro t
    have hδ := hrows.tolerance_pos i
    have hδ4 := hrows.tolerance_le i
    have hinv : 4 ≤ (δ i)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hδ]
      linarith only [hδ4]
    have hclose : |θ t - -3 / 2| ≤ 1 := by
      have hψ0 := ψ.nonneg' t
      have hψ1 : ψ t ≤ 1 := ψ.le_one
      simp only [θ, add_sub_cancel_left, abs_mul, abs_of_nonneg hψ0]
      by_cases htc : |t - -3 / 2| < 1
      · nlinarith only [htc, hψ0, hψ1, abs_nonneg (t - -3 / 2)]
      · have h0 : ψ t = 0 := ψ.zero_of_le_dist (by
          rw [Real.dist_eq]
          exact le_of_not_gt htc)
        rw [h0, mul_zero]
        norm_num
    rw [abs_le] at hclose
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor
    · change -(δ i)⁻¹ ≤ θ t
      linarith only [hclose.1, hinv]
    · change θ t ≤ -δ i
      linarith only [hclose.2, hδ4]
  let Φ : ℝ × M → ℝ × (Fin (n - 2) → ℝ) := fun z => (z.1, fun j => y i j (θ z.1) z.2)
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × (Fin (n - 2) → ℝ)) ∞ Φ := by
    refine ContMDiff.prodMk_space contMDiff_fst ?_
    refine contMDiff_pi_space.mpr fun j => ?_
    have hm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun z : ℝ × M => (θ z.1, z.2)) :=
      (hθs.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact ((hrows.split i).smooth j).comp_contMDiff hm (fun z => ⟨hθmem z.1, mem_univ _⟩)
  have hK : IsCompact (Icc (-2 : ℝ) (-1) ×ˢ (univ : Set M)) :=
    isCompact_Icc.prod isCompact_univ
  have hnull := hΦ.sard_of_isCompact hK (volume.prod volume)
  rw [Measure.volume_eq_prod]
  refine measure_mono_null ?_ hnull
  rintro ⟨t, a⟩ ⟨ht, hreg⟩
  have htI : t ∈ Icc (-2 : ℝ) (-1) := Ioo_subset_Icc_self ht
  simp only [RegularSplitFiber, not_forall] at hreg
  obtain ⟨x, hx, hns⟩ := hreg
  have hxa : ∀ j, y i j t x = a j := hx
  refine ⟨(t, x), ⟨⟨htI, mem_univ _⟩, fun hsurj => hns ?_⟩, ?_⟩
  · have hfun : (fun x' j => y i j t x') =
        Prod.snd ∘ Φ ∘ (fun x' : M => (t, x')) := by
      funext x' j
      simp only [Φ, Function.comp_apply, hθid t htI]
    have hΦd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × (Fin (n - 2) → ℝ)) Φ
        (t, x) :=
      hΦ.mdifferentiableAt (by simp)
    have hι : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
        (fun x' : M => (t, x')) x :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have hsnd : MDifferentiableAt 𝓘(ℝ, ℝ × (Fin (n - 2) → ℝ)) 𝓘(ℝ, Fin (n - 2) → ℝ)
        Prod.snd (Φ (t, x)) :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
    have hfst : MDifferentiableAt 𝓘(ℝ, ℝ × (Fin (n - 2) → ℝ)) 𝓘(ℝ, ℝ) Prod.fst (Φ (t, x)) :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
    have h1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (Prod.fst ∘ Φ) (t, x) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) Prod.fst (t, x) := rfl
    rw [mfderiv_comp (t, x) hfst hΦd, mfderiv_fst, mfderiv_eq_fderiv, fderiv_fst] at h1
    rw [hfun, mfderiv_comp x hsnd (hΦd.comp x hι), mfderiv_comp x hΦd hι,
      mfderiv_prod_right, mfderiv_eq_fderiv, fderiv_snd]
    intro v
    obtain ⟨w, hw⟩ := hsurj ((0 : ℝ), v)
    have hw1 : w.1 = 0 := by
      have h2 : (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × (Fin (n - 2) → ℝ)) Φ (t, x)
          w).1 = w.1 := congrArg (fun L => L w) h1
      rw [hw] at h2
      exact h2.symm
    refine ⟨w.2, ?_⟩
    have hw' : ((0 : ℝ), w.2) = w := Prod.ext hw1.symm rfl
    change (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × (Fin (n - 2) → ℝ)) Φ (t, x)
      ((0 : ℝ), w.2)).2 = v
    rw [hw', hw]
  · simp only [Φ, hθid t htI, Prod.mk.injEq, true_and]
    funext j
    exact hxa j

/-- **The eventual selector over the energy Markov child alone.** -/
theorem splitFiberSelectorEventualGen_of_energyMarkov {n : ℕ}
    (hmk : SplitFiberEnergyMarkovStatementGen.{u} E n) :
    SplitFiberSelectorEventualStatementGen.{u} E n :=
  splitFiberSelectorEventualGen_of_children splitFiberSardGen hmk

end RicciFlow.Bamler.Structure
